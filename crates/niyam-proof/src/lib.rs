//! Universal numeric helper and closed-main proof bridge. Lean checks a generated theorem against the embedded model.
//! Source-to-model lowering, checker selection, OS and native codegen remain trusted.
use niyam_eval::Value;
use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Op, Span, Type};
mod binary_size;
pub use binary_size::check_binary_size;
mod compiler_dag;
mod custom_loop;
pub use compiler_dag::{check_compiler_dag, execute_compiler_dag};
mod frame_machine;
mod heap_machine;
pub use heap_machine::{CheckedHeap, check_heap};
mod input;
mod input_loop;
mod pair_loop;
mod stack_machine;
pub use frame_machine::{CheckedFrame, FrameOp, check_frame};
mod while_loop;
pub use custom_loop::{CheckedCustomLoop, LoopStep, LoopTree, check_custom_loop};
pub use input_loop::{CheckedLoop, LoopPlan, check_loop};
pub use pair_loop::{CheckedPairLoop, PairAction, PairSide, PairStep, check_pair_loop};
pub use stack_machine::{CheckedStack, StackPlan, StackSlot, check_stack};
pub use while_loop::{CheckedWhile, check_while};
mod memory;
pub use input::{
    CheckedCompactInput, CheckedInput, CheckedOptimizedInput, CheckedRewrittenInput, CompactPlan,
    check_compact_input, check_input, check_optimized_input, check_rewritten_input,
};
mod native_bytes;
mod native_io;
mod native_stream;
pub use native_bytes::check_native_bytes;
pub use native_io::check_compact_io;
pub use native_stream::{CheckedNativeStream, check_native_stream};
pub mod runtime;
mod ternary;
mod universal;
pub use memory::check_memory_source;
use std::{
    env, fs, io,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};
pub use ternary::check_ternary_shape;

const MODEL: &str = include_str!("../../../proofs/Core.lean");
const LEAN_VERSION: &str = "version 4.19.0,";
const LEAN_COMMIT: &str = "6caaee842e94";
const AXIOM_REPORT: &str = "'NiyamGenerated.program_ok' does not depend on any axioms";
const TOOL_TIMEOUT: &str = "30s";
static NEXT: AtomicU64 = AtomicU64::new(0);

fn err(code: &'static str, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, Span { start: 0, end: 0 }, message)
}

pub struct Scratch(PathBuf);
impl Scratch {
    pub fn create(parent: &Path, prefix: &str) -> io::Result<Self> {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(io::Error::other)?
            .as_nanos();
        for _ in 0..32 {
            let path = parent.join(format!(
                "{prefix}-{}-{stamp}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "scratch name collision",
        ))
    }
    pub fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn op_name(op: Op) -> &'static str {
    match op {
        Op::Add => "add",
        Op::Sub => "sub",
        Op::Mul => "mul",
        Op::Div => "div",
        Op::Rem => "rem",
        Op::Eq => "eq",
        Op::Ne => "ne",
        Op::Lt => "lt",
        Op::Le => "le",
        Op::Gt => "gt",
        Op::Ge => "ge",
        Op::And => "and",
        Op::Or => "or",
    }
}
fn lower_block(block: &Block, env: &[String]) -> Result<String, Diagnostic> {
    lower_block_with(block, env, &[])
}
fn lower_block_with(
    block: &Block,
    env: &[String],
    helpers: &[&Function],
) -> Result<String, Diagnostic> {
    let mut locals = env.to_vec();
    let mut initializers = Vec::new();
    for (name, _, value) in &block.bindings {
        initializers.push(lower_with(value, &locals, helpers)?);
        locals.insert(0, name.clone());
    }
    let mut body = lower_with(&block.result, &locals, helpers)?;
    for value in initializers.into_iter().rev() {
        body = format!("(Expr.letIn {value} {body})");
    }
    Ok(body)
}
fn lower(expr: &Expr, env: &[String]) -> Result<String, Diagnostic> {
    lower_with(expr, env, &[])
}
fn lower_with(expr: &Expr, env: &[String], helpers: &[&Function]) -> Result<String, Diagnostic> {
    Ok(match &expr.kind {
        ExprKind::Number(n) => format!("(Expr.number {n})"),
        ExprKind::Bool(b) => format!("(Expr.boolean {b})"),
        ExprKind::Name(n) => {
            let i = env
                .iter()
                .position(|name| name == n)
                .ok_or_else(|| err("E_PROOF_LOWER", "unknown local in formal lowering"))?;
            format!("(Expr.var {i})")
        }
        ExprKind::Not(a) => format!("(Expr.not {})", lower_with(a, env, helpers)?),
        ExprKind::Binary(op, a, b) => format!(
            "(Expr.binary Op.{} {} {})",
            op_name(*op),
            lower_with(a, env, helpers)?,
            lower_with(b, env, helpers)?
        ),
        ExprKind::If(c, a, b) => format!(
            "(Expr.choose {} {} {})",
            lower_with(c, env, helpers)?,
            lower_block_with(a, env, helpers)?,
            lower_block_with(b, env, helpers)?
        ),
        ExprKind::Call(name, args) => {
            let index = helpers
                .iter()
                .position(|f| &f.name == name)
                .ok_or_else(|| {
                    Diagnostic::new(
                        "E_PROOF_SCOPE",
                        expr.span,
                        "calls must target a universally verified numeric helper from main",
                    )
                })?;
            // Evaluate arguments left-to-right, retaining caller indices across synthetic bindings.
            // Helper parameters are in reverse declaration order, matching the de Bruijn env.
            let mut locals = env.to_vec();
            let mut initializers = Vec::new();
            for arg in args {
                initializers.push(lower_with(arg, &locals, helpers)?);
                locals.insert(0, "\0argument".into());
            }
            let mut body =
                format!("(Expr.guard helper{index}_pre helper{index}_body helper{index}_post)");
            for value in initializers.into_iter().rev() {
                body = format!("(Expr.letIn {value} {body})");
            }
            body
        }
    })
}
fn formal_value(value: Value) -> String {
    match value {
        Value::U64(n) => format!("(Value.num ⟨{n}, by decide⟩)"),
        Value::Bool(b) => format!("(Value.boolean {b})"),
    }
}

fn prepare(source: &str) -> Result<(String, Value), Diagnostic> {
    let program = niyam_core::check(niyam_syntax::parse(source)?, true)?;
    let main = program
        .functions()
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| err("E_PROOF_SCOPE", "strict mode requires main"))?;
    let helpers: Vec<_> = program
        .functions()
        .iter()
        .filter(|f| f.name != "main")
        .collect();
    let mut universal_definitions = String::new();
    let mut universal_props = String::new();
    let mut universal_terms = String::new();
    for (index, helper) in helpers.iter().enumerate() {
        universal_definitions.push_str(&universal::generate(helper, index)?);
        universal_props.push_str(&format!(" ∧ helper{index}_spec"));
        universal_terms.push_str(&format!(", helper{index}_ok"));
    }
    let body = lower_block_with(&main.body, &[], &helpers)?;
    let default = "(Expr.boolean true)".to_owned();
    let pre = main
        .requires
        .as_ref()
        .map(|e| lower(e, &[]))
        .transpose()?
        .unwrap_or_else(|| default.clone());
    let post = main
        .ensures
        .as_ref()
        .map(|e| lower(e, &["result".to_owned()]))
        .transpose()?
        .unwrap_or(default);
    // The Rust interpreter proposes a concrete witness; it is not a proof authority.
    let result = niyam_eval::evaluate_main_body(&program)?;
    let witness = formal_value(result);
    let ty = match main.result {
        Type::U64 => "Ty.num",
        Type::Bool => "Ty.boolean",
    };
    let proof = format!(
        r#"{MODEL}

namespace NiyamGenerated
open Niyam
set_option maxHeartbeats 200000
set_option maxRecDepth 1024
{universal_definitions}
def body : Expr := {body}
def pre : Expr := {pre}
def post : Expr := {post}
def witness : Value := {witness}
theorem program_ok :
    typeOf [] body = some {ty} ∧
    typeOf [] pre = some Ty.boolean ∧
    typeOf [{ty}] post = some Ty.boolean ∧
    specEval [] pre = .ok (.boolean true) ∧
    eval body = .ok witness ∧
    specEval [toSpec witness] post = .ok (.boolean true){universal_props} := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl{universal_terms}⟩
#print axioms program_ok
end NiyamGenerated
"#
    );
    if proof.len() > 262_144 {
        return Err(err("E_LIMIT", "generated proof size exceeds limit"));
    }
    Ok((proof, result))
}

fn clean_environment(cmd: &mut Command) {
    // These can change Lean's module resolution or toolchain. The executable and OS remain trusted.
    for name in [
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LEAN_SYSROOT",
        "LEAN_OPTS",
        "ELAN_TOOLCHAIN",
    ] {
        cmd.env_remove(name);
    }
    cmd.stdin(Stdio::null());
}
fn tool_output(path: &std::ffi::OsStr, args: &[&std::ffi::OsStr]) -> Result<Output, Diagnostic> {
    let mut cmd = Command::new("timeout");
    cmd.args(["--kill-after=2s", TOOL_TIMEOUT])
        .arg(path)
        .args(args);
    clean_environment(&mut cmd);
    cmd.output().map_err(|e| {
        err(
            "E_PROOF_TOOL",
            format!("cannot launch pinned Lean via timeout: {e}"),
        )
    })
}
fn check_text(text: &str, lean: &std::ffi::OsStr) -> Result<(), Diagnostic> {
    check_reports(text, lean, &[AXIOM_REPORT])
}
fn check_reports(text: &str, lean: &std::ffi::OsStr, reports: &[&str]) -> Result<(), Diagnostic> {
    let dir = Scratch::create(&env::temp_dir(), "niyam-proof")
        .map_err(|e| err("E_PROOF_IO", e.to_string()))?;
    let version = tool_output(lean, &[std::ffi::OsStr::new("--version")])?;
    let version_text = String::from_utf8_lossy(&version.stdout);
    if !version.status.success()
        || !version_text.contains(LEAN_VERSION)
        || !version_text.contains(LEAN_COMMIT)
    {
        return Err(err(
            "E_PROOF_TOOL",
            "Lean 4.19.0 (6caaee842e94) required; checker missing or version mismatch",
        ));
    }
    let file = dir.path().join("Generated.lean");
    fs::write(&file, text).map_err(|e| err("E_PROOF_IO", e.to_string()))?;
    let out = tool_output(lean, &[file.as_os_str()])?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    if !out.status.success()
        || !reports
            .iter()
            .all(|report| stdout.lines().any(|line| line.trim() == *report))
    {
        let summary: String = format!("{stdout}\n{}", String::from_utf8_lossy(&out.stderr))
            .chars()
            .take(1200)
            .collect();
        return Err(err(
            "E_PROOF_REJECTED",
            format!("Lean rejected proof or axiom policy: {summary}"),
        ));
    }
    Ok(())
}

/// Constructed only after the independent Lean process accepts the exact generated theorem.
pub struct CheckedProof {
    source: String,
    text: String,
    value: Value,
}
impl CheckedProof {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn text(&self) -> &str {
        &self.text
    }
    pub fn value(&self) -> Value {
        self.value
    }
}

pub fn check_source(source: &str) -> Result<CheckedProof, Diagnostic> {
    let (text, value) = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&text, &lean)?;
    Ok(CheckedProof {
        source: source.to_owned(),
        text,
        value,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn lowering_and_scope() {
        let (proof, val) = prepare("fn main() -> U64 { let x = 4; let y = x + 1; x * y }").unwrap();
        assert_eq!(val, Value::U64(20));
        assert!(proof.contains("Expr.letIn (Expr.number 4)"));
        assert!(proof.contains("Expr.var 1"));
        assert!(prepare("fn f(x: U64) -> U64 { x } fn main() -> U64 { f(1) }").is_ok());
        assert!(prepare("fn f(x: U64) -> U64 { x + 1 } fn main() -> U64 { 0 }").is_err());
        assert!(prepare("fn main() -> U64 { 1 / 0 }").is_err());
        assert!(prepare("fn main() -> U64 requires result == 2 { 2 }").is_err());
    }
    #[test]
    fn universal_scope_and_range_rejections() {
        for source in [
            "fn bad(x: U64) -> U64 { x + 1 } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 { x - 1 } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 { x * x } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 requires x < 1 && x > 1 { x } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 requires x <= 5 ensures result == 99 { x } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 { x / 1 } fn main() -> U64 { 0 }",
            "fn f(x: U64) -> U64 { x } fn g(x: U64) -> U64 { f(x) } fn main() -> U64 { 0 }",
            "fn bad(x: Bool) -> Bool { x } fn main() -> U64 { 0 }",
        ] {
            assert!(prepare(source).is_err(), "must reject: {source}");
        }
    }

    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn universal_kernel() {
        let add = include_str!("../../../examples/universal_add.nym");
        assert_eq!(check_source(add).unwrap().value(), Value::U64(42));
        let multiple = "fn add(a: U64, b: U64) -> U64 requires a <= 100 && b <= 200 ensures result == a + b && result <= 300 { a + b }
            fn square(x: U64) -> U64 requires x <= 4294967295 ensures result == x * x { x * x }
            fn dec(x: U64) -> U64 requires x > 0 ensures result == x - 1 { x - 1 }
            fn main() -> U64 { let n = 3; add(square(n), dec(n)) }";
        assert_eq!(check_source(multiple).unwrap().value(), Value::U64(11));
        let whole_domain = "fn id(x: U64) -> U64 ensures result == x { x } fn main() -> U64 { id(18446744073709551615) }";
        assert_eq!(
            check_source(whole_domain).unwrap().value(),
            Value::U64(u64::MAX)
        );
        assert!(check_source("fn f(x: U64) -> U64 requires x <= 10 ensures result == x + 1 { x + 1 } fn main() -> U64 { f(11) }").is_err());
        // An unused, universally unsafe function must prevent a strict build.
        assert!(check_source("fn bad(x: U64) -> U64 { x + 1 } fn main() -> U64 { 42 }").is_err());
        let (text, _) = prepare(add).unwrap();
        assert!(text.contains("∀ (a0 : Fin limit)"));
        assert!(text.contains("helper0_spec"));
        let changed = text
            .lines()
            .map(|line| {
                if line.starts_with("def helper0_post : Expr :=") {
                    "def helper0_post : Expr := Expr.boolean false"
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join(
                "
",
            );
        assert_ne!(text, changed);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&changed, &lean).is_err());
    }
    #[test]
    fn missing_checker_never_succeeds() {
        let (text, _) = prepare("fn main() -> U64 { 42 }").unwrap();
        assert!(check_text(&text, std::ffi::OsStr::new("/no/such/niyam-lean")).is_err());
    }
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn actual_kernel() {
        let good = "fn main() -> U64 requires true ensures result == 20 { let x = 4; let y = x + 1; x * y }";
        assert_eq!(check_source(good).unwrap().value(), Value::U64(20));
        assert!(check_source("fn main() -> U64 ensures result == 21 { 20 }").is_err());
        assert!(check_source("fn main() -> U64 requires false { 20 }").is_err());
        assert!(check_source("fn main() -> U64 ensures 1 / 0 == 1 { 20 }").is_err());
        assert!(check_source("fn main() -> Bool { false && (1 / 0 == 1) }").is_ok());
        // Contract arithmetic is unbounded despite the executable U64 type.
        assert!(check_source("fn main() -> U64 ensures 18446744073709551615 + 1 > result { 18446744073709551615 }").is_ok());
        let (text, _) = prepare(good).unwrap();
        let changed = text.replace("Value.num ⟨20, by decide⟩", "Value.num ⟨21, by decide⟩");
        assert_ne!(text, changed);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&changed, &lean).is_err());
    }
}
