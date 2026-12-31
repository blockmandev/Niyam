//! Universal source proof and bounded stack lowering for one runtime U64 input.
use super::{
    check_reports, core_expr_model, env, err, normalize_lf, runtime::Code, universal,
    validate_direct_elf64,
};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

/// Required axiom-free reports for the base input certificate.
///
/// Topic: input proof generation
const INPUT_REPORTS: &[&str] = &[
    "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
    "'NiyamInputGenerated.input_ok' does not depend on any axioms",
    "'NiyamInput.input_slot' does not depend on any axioms",
    "'NiyamInput.binary_eval' does not depend on any axioms",
    "'NiyamInput.compile_correct' does not depend on any axioms",
];

/// Required axiom-free reports for the optimized (guard-eliminated) input certificate.
///
/// Topic: input proof generation
const OPTIMIZED_REPORTS: &[&str] = &[
    "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
    "'NiyamInputGenerated.input_ok' does not depend on any axioms",
    "'NiyamInputOptimize.word_agrees' does not depend on any axioms",
    "'NiyamInputOptimize.nat_slot' does not depend on any axioms",
    "'NiyamInputOptimize.unchecked_binary' does not depend on any axioms",
    "'NiyamInputOptimize.unchecked_correct' does not depend on any axioms",
    "'NiyamInputOptimizationGenerated.optimized_ok' does not depend on any axioms",
];

/// Required axiom-free reports for the rewritten input certificate.
///
/// Topic: input proof generation
const REWRITTEN_REPORTS: &[&str] = &[
    "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
    "'NiyamInputGenerated.input_ok' does not depend on any axioms",
    "'NiyamInputRewrite.same' does not depend on any axioms",
    "'NiyamInputRewrite.next' does not depend on any axioms",
    "'NiyamInputRewrite.eval_pair' does not depend on any axioms",
    "'NiyamInputRewrite.congr' does not depend on any axioms",
    "'NiyamInputRewrite.checked_fin' does not depend on any axioms",
    "'NiyamInputRewrite.right_rule' does not depend on any axioms",
    "'NiyamInputRewrite.left_rule' does not depend on any axioms",
    "'NiyamInputRewrite.add_zero' does not depend on any axioms",
    "'NiyamInputRewrite.zero_add' does not depend on any axioms",
    "'NiyamInputRewrite.sub_zero' does not depend on any axioms",
    "'NiyamInputRewrite.mul_one' does not depend on any axioms",
    "'NiyamInputRewrite.one_mul' does not depend on any axioms",
    "'NiyamInputRewrite.mul_zero' does not depend on any axioms",
    "'NiyamInputRewrite.zero_mul' does not depend on any axioms",
    "'NiyamInputRewrite.fold' does not depend on any axioms",
    "'NiyamInputOptimize.unchecked_correct' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewrite_ok' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewrite_compile' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewritten_ok' does not depend on any axioms",
];

/// Required upstream and downstream axiom-free reports for the compact input certificate.
///
/// Topic: input proof generation
const COMPACT_REPORTS: &[&str] = &[
    "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
    "'NiyamInputGenerated.input_ok' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewrite_ok' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewrite_compile' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewritten_ok' does not depend on any axioms",
    "'NiyamInputCompact.literal_correct' does not depend on any axioms",
    "'NiyamInputCompact.input_correct' does not depend on any axioms",
    "'NiyamInputCompact.combine_correct' does not depend on any axioms",
    "'NiyamInputCompact.selection_correct' does not depend on any axioms",
    "'NiyamInputCompactGenerated.selected_expand' does not depend on any axioms",
    "'NiyamInputCompactGenerated.selected_ok' does not depend on any axioms",
];

/// Required axiom-free reports for the full compact direct-ELF certificate,
/// binding source, rewrite, register/immediate/spill selection, decoded guards
/// (passing and failing branches), decoded body bytes, and ELF64 header checks.
///
/// Topic: input proof generation
const COMPACT_BYTES_REPORTS: &[&str] = &[
    "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
    "'NiyamInputGenerated.input_ok' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewrite_ok' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewrite_compile' does not depend on any axioms",
    "'NiyamInputRewriteGenerated.rewritten_ok' does not depend on any axioms",
    "'NiyamInputCompact.literal_correct' does not depend on any axioms",
    "'NiyamInputCompact.input_correct' does not depend on any axioms",
    "'NiyamInputCompact.combine_correct' does not depend on any axioms",
    "'NiyamInputCompact.selection_correct' does not depend on any axioms",
    "'NiyamInputCompact.failCC_agrees' does not depend on any axioms",
    "'NiyamInputCompact.CompactSteps.trans' does not depend on any axioms",
    "'NiyamInputCompact.compact_plan_corresponds' does not depend on any axioms",
    "'NiyamInputCompact.compact_guard_both_paths' does not depend on any axioms",
    "'NiyamInputCompact.compact_guards_both_paths' does not depend on any axioms",
    "'NiyamInputCompact.compact_program_corresponds' does not depend on any axioms",
    "'NiyamInputCompactGenerated.selected_expand' does not depend on any axioms",
    "'NiyamInputCompactGenerated.selected_ok' does not depend on any axioms",
    "'NiyamInputCompactBytesGenerated.compact_bytes_exact' does not depend on any axioms",
    "'NiyamInputCompactBytesGenerated.compact_machine_ok' does not depend on any axioms",
];

/// Constructed only after the pinned kernel checks the universally quantified
/// source and stack-body theorems. Native lowering and adapters remain trusted
/// unless further certified by `CheckedCompactInput::certify_bytes` and `check_compact_io`.
pub struct CheckedInput {
    source: String,
    text: String,
    guards: Vec<Code>,
    guard_specs: Vec<(Op, u64)>,
    body: Code,
    tree: Tree,
}
impl CheckedInput {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn text(&self) -> &str {
        &self.text
    }
    pub fn guards(&self) -> &[Code] {
        &self.guards
    }
    /// Return the parsed `(comparison_op, bound)` pairs lowered to runtime
    /// admission guards; consumed by `CheckedCompactInput::certify_bytes`.
    ///
    /// Topic: input proof generation
    pub fn guard_specs(&self) -> &[(Op, u64)] {
        &self.guard_specs
    }
    pub fn body(&self) -> &Code {
        &self.body
    }
}
fn seq(a: Code, b: Code) -> Code {
    Code::Seq(Box::new(a), Box::new(b))
}
fn visit(fuel: &mut usize) -> Result<(), Diagnostic> {
    *fuel = fuel
        .checked_sub(1)
        .ok_or_else(|| err("E_INPUT_LIMIT", "input expression exceeds 128 AST visits"))?;
    Ok(())
}
#[derive(Clone)]
enum Tree {
    Input,
    Num(u64),
    Binary(Op, Box<Tree>, Box<Tree>),
}
impl Tree {
    fn lean(&self) -> String {
        match self {
            Self::Input => ".input".into(),
            Self::Num(n) => format!("(.num {n})"),
            Self::Binary(o, a, b) => format!(
                "(.binary .{} {} {})",
                super::op_name(*o),
                a.lean(),
                b.lean()
            ),
        }
    }
    fn compile(&self, depth: usize) -> Code {
        match self {
            Self::Input => Code::Load(depth),
            Self::Num(n) => Code::Num(*n),
            Self::Binary(o, a, b) => seq(
                seq(a.compile(depth), b.compile(depth + 1)),
                Code::Binary(*o),
            ),
        }
    }
    // The Rust candidate and its witness are untrusted. Lean checks the exact
    // original and rewritten trees and the exact emitted stack body.
    fn rewrite(&self) -> (Self, String) {
        let Self::Binary(o, left, right) = self else {
            return (self.clone(), format!("(same {})", self.lean()));
        };
        let (a, pa) = left.rewrite();
        let (b, pb) = right.rewrite();
        let op = super::op_name(*o);
        let congr = format!("(NiyamInputRewrite.congr .{op} {pa} {pb})");
        let rule = match (o, &a, &b) {
            (op, Self::Num(x), Self::Num(y)) => {
                let folded = match op {
                    Op::Add => x.checked_add(*y),
                    Op::Sub => x.checked_sub(*y),
                    Op::Mul => x.checked_mul(*y),
                    _ => None,
                };
                folded.map(|n| {
                    (
                        Self::Num(n),
                        format!("(fold .{} {x} {y} {n} rfl)", super::op_name(*op)),
                    )
                })
            }
            (Op::Add, _, Self::Num(0)) => Some((a.clone(), format!("(add_zero {})", a.lean()))),
            (Op::Add, Self::Num(0), _) => Some((b.clone(), format!("(zero_add {})", b.lean()))),
            (Op::Sub, _, Self::Num(0)) => Some((a.clone(), format!("(sub_zero {})", a.lean()))),
            (Op::Mul, _, Self::Num(1)) => Some((a.clone(), format!("(mul_one {})", a.lean()))),
            (Op::Mul, Self::Num(1), _) => Some((b.clone(), format!("(one_mul {})", b.lean()))),
            (Op::Mul, _, Self::Num(0)) => Some((Self::Num(0), format!("(mul_zero {})", a.lean()))),
            (Op::Mul, Self::Num(0), _) => Some((Self::Num(0), format!("(zero_mul {})", b.lean()))),
            _ => None,
        };
        match rule {
            Some((t, rule)) => (t, format!("(next {congr} {rule})")),
            None => (Self::Binary(*o, Box::new(a), Box::new(b)), congr),
        }
    }
}
fn body(e: &Expr, name: &str, fuel: &mut usize) -> Result<Tree, Diagnostic> {
    visit(fuel)?;
    match &e.kind {
        ExprKind::Number(n) => Ok(Tree::Num(*n)),
        ExprKind::Name(n) if n == name => Ok(Tree::Input),
        ExprKind::Binary(op @ (Op::Add | Op::Sub | Op::Mul), a, b) => Ok(Tree::Binary(
            *op,
            Box::new(body(a, name, fuel)?),
            Box::new(body(b, name, fuel)?),
        )),
        _ => Err(err(
            "E_INPUT_SCOPE",
            "only U64 parameter and +, -, * expressions are supported",
        )),
    }
}
/// Collect supported `x <op> <literal>` admission guards from a `requires`
/// clause into both stack `Code` and structured `(Op, u64)` descriptors.
///
/// Topic: input proof generation
fn guards(
    e: &Expr,
    name: &str,
    out: &mut Vec<Code>,
    specs: &mut Vec<(Op, u64)>,
    fuel: &mut usize,
) -> Result<(), Diagnostic> {
    visit(fuel)?;
    match &e.kind {
        ExprKind::Bool(true) => Ok(()),
        ExprKind::Binary(Op::And, a, b) => {
            guards(a, name, out, specs, fuel)?;
            guards(b, name, out, specs, fuel)
        }
        ExprKind::Binary(op @ (Op::Eq | Op::Lt | Op::Le | Op::Gt | Op::Ge), a, b) => {
            match (&a.kind, &b.kind) {
                (ExprKind::Name(n), ExprKind::Number(k)) if n == name => {
                    out.push(seq(seq(Code::Load(0), Code::Num(*k)), Code::Binary(*op)));
                    specs.push((*op, *k));
                    Ok(())
                }
                _ => Err(err("E_INPUT_SCOPE", "expected parameter/literal bound")),
            }
        }
        _ => Err(err("E_INPUT_SCOPE", "unsupported runtime precondition")),
    }
}

/// Format parsed compact admission guard specs as a Lean `List Guard` literal
/// for `CheckedCompactInput::certify_bytes`.
///
/// Topic: input proof generation
fn guards_lean(specs: &[(Op, u64)]) -> Result<String, Diagnostic> {
    let mut items = Vec::with_capacity(specs.len());
    for (op, bound) in specs {
        let ctor = match op {
            Op::Eq => ".eq",
            Op::Lt => ".lt",
            Op::Le => ".le",
            Op::Gt => ".gt",
            Op::Ge => ".ge",
            _ => return Err(err("E_INPUT_SCOPE", "unsupported compact guard operator")),
        };
        items.push(format!("{{ op := {ctor}, bound := {bound} }}"));
    }
    Ok(format!("[{}]", items.join(", ")))
}
/// Parse, lower, and assemble the canonical LF Lean certificate for an
/// input-parameterized numeric program without spawning Lean.
///
/// Topic: input proof generation
fn prepare_input(source: &str) -> Result<CheckedInput, Diagnostic> {
    // The existing closed-main profile is unchanged. This opt-in profile
    // type checks the single function as a library function.
    let program = niyam_core::check(niyam_syntax::parse(source)?, false)?;
    let [f] = program.functions() else {
        return Err(err(
            "E_INPUT_SCOPE",
            "expected exactly one function main(x: U64) -> U64",
        ));
    };
    let [(name, _, Type::U64)] = f.params.as_slice() else {
        return Err(err("E_INPUT_SCOPE", "expected exactly one U64 parameter"));
    };
    if f.name != "main" || f.result != Type::U64 || !f.body.bindings.is_empty() || name == "result"
    {
        return Err(err(
            "E_INPUT_SCOPE",
            "expected main(x: U64) -> U64 with an arithmetic expression body",
        ));
    }
    let mut fuel = 128;
    let mut pre = Vec::new();
    let mut pre_specs = Vec::new();
    if let Some(e) = &f.requires {
        guards(e, name, &mut pre, &mut pre_specs, &mut fuel)?;
    }
    let tree = body(&f.body.result, name, &mut fuel)?;
    let code = tree.compile(0);
    let ir = program.ir();
    let ir_main = ir
        .functions
        .first()
        .ok_or_else(|| err("E_INPUT_SCOPE", "missing IR function for input profile"))?;
    let universal = universal::generate(ir_main, 0, ir, &[], &[])?;
    let core_model = core_expr_model();
    let stack_model = include_str!("../../../proofs/Runtime.lean");
    let input_model = include_str!("../../../proofs/Input.lean");
    let text = normalize_lf(&format!(
        r#"{core_model}
{stack_model}
{input_model}
namespace NiyamInputGenerated
open Niyam
set_option maxRecDepth 1024
set_option maxHeartbeats 200000
{universal}
def inputTree : NiyamInput.Tree := {}
def inputCode : NiyamRuntime.Code := {}
theorem input_source : NiyamInput.source inputTree = helper0_body := rfl
theorem input_compile : NiyamInput.compile inputTree 0 = inputCode := rfl
theorem input_ok (a : Fin limit)
    (hp : specEval [.num a.val] helper0_pre = .ok (.boolean true)) :
    ∃ n : Fin limit, NiyamRuntime.run inputCode [.num a] = .ok [.num n, .num a] ∧
      specEval [.num n.val, .num a.val] helper0_post = .ok (.boolean true) := by
  obtain ⟨n, hn, post⟩ := (helper0_ok a).2.2.2.2 hp
  have h := NiyamInput.compile_correct inputTree [] (.num a) (.num n) (by rw [input_source]; exact hn)
  change NiyamRuntime.run (NiyamInput.compile inputTree 0) [.num a] = .ok [.num n, .num a] at h
  rw [input_compile] at h
  exact ⟨n, h, post⟩
#print axioms helper0_ok
#print axioms input_ok
end NiyamInputGenerated
"#,
        tree.lean(),
        code.lean()
    ));
    if text.len() > 262_144 {
        return Err(err("E_LIMIT", "generated input proof exceeds size limit"));
    }
    Ok(CheckedInput {
        source: source.to_owned(),
        text,
        guards: pre,
        guard_specs: pre_specs,
        body: code,
        tree,
    })
}

/// Verify an input-parameterized numeric program and emit a canonical LF Lean
/// certificate tying the parsed tree, stack compilation, and universal spec
/// in a single Lean checker pass.
///
/// Topic: input proof generation
pub fn check_input(source: &str) -> Result<CheckedInput, Diagnostic> {
    let input = prepare_input(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&input.text, &lean, INPUT_REPORTS)?;
    Ok(input)
}

// The private constructor ensures the unchecked emitter receives only a body
// with a replayed universal no-carry/no-borrow certificate.
pub struct CheckedOptimizedInput {
    input: CheckedInput,
    text: String,
}
impl CheckedOptimizedInput {
    pub fn input(&self) -> &CheckedInput {
        &self.input
    }
    pub fn text(&self) -> &str {
        &self.text
    }
}
/// Extend a prepared input certificate with the guard-elimination proof and
/// check all required theorems in a single Lean pass.
///
/// Topic: input proof generation
pub fn check_optimized_input(source: &str) -> Result<CheckedOptimizedInput, Diagnostic> {
    let input = prepare_input(source)?;
    let text = normalize_lf(&format!(
        r#"{}
{}
{}
namespace NiyamInputOptimizationGenerated
open Niyam NiyamRuntime NiyamInputGenerated
theorem optimized_ok (a : Fin limit)
    (hp : specEval [.num a.val] helper0_pre = .ok (.boolean true)) :
    ∃ n : Fin limit,
      NiyamRuntime.run inputCode [.num a] = .ok [.num n, .num a] ∧
      NiyamInputOptimize.unchecked inputCode [a.val] = some ([n.val, a.val], true) ∧
      specEval [.num n.val, .num a.val] helper0_post = .ok (.boolean true) := by
  obtain ⟨n, hn, post⟩ := (helper0_ok a).2.2.2.2 hp
  have hc := NiyamInput.compile_correct inputTree [] (.num a) (.num n) (by rw [input_source]; exact hn)
  change NiyamRuntime.run (NiyamInput.compile inputTree 0) [.num a] = .ok [.num n, .num a] at hc
  rw [input_compile] at hc
  have hu := NiyamInputOptimize.unchecked_correct inputTree [] a n (by rw [input_source]; exact hn)
  change NiyamInputOptimize.unchecked (NiyamInput.compile inputTree 0) [a.val] = some ([n.val, a.val], true) at hu
  rw [input_compile] at hu
  exact ⟨n, hc, hu, post⟩
#print axioms optimized_ok
end NiyamInputOptimizationGenerated
"#,
        input.text(),
        include_str!("../../../proofs/Native.lean"),
        include_str!("../../../proofs/InputOptimize.lean")
    ));
    if text.len() > 524_288 {
        return Err(err(
            "E_LIMIT",
            "generated optimization proof exceeds size limit",
        ));
    }
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&text, &lean, OPTIMIZED_REPORTS)?;
    Ok(CheckedOptimizedInput { input, text })
}

// A separate profile: original source is certified before proposing the
// rewrite. Neither the rewritten tree nor its stack body is publicly mutable.
pub struct CheckedRewrittenInput {
    input: CheckedInput,
    tree: Tree,
    body: Code,
    text: String,
}
impl CheckedRewrittenInput {
    pub fn input(&self) -> &CheckedInput {
        &self.input
    }
    pub fn body(&self) -> &Code {
        &self.body
    }
    pub fn text(&self) -> &str {
        &self.text
    }
}
/// Assemble the canonical LF rewrite certificate on top of `prepare_input`
/// without spawning an intermediate Lean process.
///
/// Topic: input proof generation
fn prepare_rewritten_input(source: &str) -> Result<CheckedRewrittenInput, Diagnostic> {
    let input = prepare_input(source)?;
    let (tree, witness) = input.tree.rewrite();
    let body = tree.compile(0);
    let tree_text = tree.lean();
    let code_text = body.lean();
    let text = normalize_lf(&format!(
        r#"{}
{}
{}
{}
namespace NiyamInputRewriteGenerated
open Niyam NiyamRuntime NiyamInputGenerated NiyamInputRewrite
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
def rewrittenTree : NiyamInput.Tree := {tree_text}
def rewrittenCode : NiyamRuntime.Code := {code_text}
theorem rewrite_ok : Preserves inputTree rewrittenTree := {witness}
theorem rewrite_compile : NiyamInput.compile rewrittenTree 0 = rewrittenCode := rfl
theorem rewritten_ok (a : Fin limit)
    (hp : specEval [.num a.val] helper0_pre = .ok (.boolean true)) :
    ∃ n : Fin limit,
      NiyamRuntime.run inputCode [.num a] = .ok [.num n, .num a] ∧
      NiyamRuntime.run rewrittenCode [.num a] = .ok [.num n, .num a] ∧
      NiyamInputOptimize.unchecked rewrittenCode [a.val] = some ([n.val, a.val], true) ∧
      specEval [.num n.val, .num a.val] helper0_post = .ok (.boolean true) := by
  obtain ⟨n, hn, post⟩ := (helper0_ok a).2.2.2.2 hp
  have original : evalIn [.num a] (NiyamInput.source inputTree) = .ok (.num n) := by rw [input_source]; exact hn
  have rewritten := rewrite_ok a n original
  have hc := NiyamInput.compile_correct inputTree [] (.num a) (.num n) original
  change NiyamRuntime.run (NiyamInput.compile inputTree 0) [.num a] = .ok [.num n, .num a] at hc
  rw [input_compile] at hc
  have hr := NiyamInput.compile_correct rewrittenTree [] (.num a) (.num n) rewritten
  change NiyamRuntime.run (NiyamInput.compile rewrittenTree 0) [.num a] = .ok [.num n, .num a] at hr
  rw [rewrite_compile] at hr
  have hu := NiyamInputOptimize.unchecked_correct rewrittenTree [] a n rewritten
  change NiyamInputOptimize.unchecked (NiyamInput.compile rewrittenTree 0) [a.val] = some ([n.val, a.val], true) at hu
  rw [rewrite_compile] at hu
  exact ⟨n, hc, hr, hu, post⟩
#print axioms rewrite_ok
#print axioms rewrite_compile
#print axioms rewritten_ok
end NiyamInputRewriteGenerated
"#,
        input.text(),
        include_str!("../../../proofs/Native.lean"),
        include_str!("../../../proofs/InputOptimize.lean"),
        include_str!("../../../proofs/InputRewrite.lean")
    ));
    if text.len() > 524_288 {
        return Err(err("E_LIMIT", "generated rewrite proof exceeds size limit"));
    }
    Ok(CheckedRewrittenInput {
        input,
        tree,
        body,
        text,
    })
}

/// Extend a prepared input certificate with the semantics-preserving rewrite
/// proof and verify all required theorems in a single Lean pass.
///
/// Topic: input proof generation
pub fn check_rewritten_input(source: &str) -> Result<CheckedRewrittenInput, Diagnostic> {
    let rewritten = prepare_rewritten_input(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&rewritten.text, &lean, REWRITTEN_REPORTS)?;
    Ok(rewritten)
}

// Register-selection plan proposed by Rust and bound to the exact rewritten
// tree by an axiom-free Lean theorem. The actual machine encoder is trusted.
pub enum CompactPlan {
    Input,
    Literal(u64),
    Immediate(Op, Box<CompactPlan>, u64),
    InputRight(Op, Box<CompactPlan>),
    Binary(Op, Box<CompactPlan>, Box<CompactPlan>),
}
impl CompactPlan {
    fn select(tree: &Tree) -> Self {
        match tree {
            Tree::Input => Self::Input,
            Tree::Num(n) => Self::Literal(*n),
            Tree::Binary(op, a, b) => match b.as_ref() {
                Tree::Num(n) => Self::Immediate(*op, Box::new(Self::select(a)), *n),
                Tree::Input => Self::InputRight(*op, Box::new(Self::select(a))),
                _ => Self::Binary(*op, Box::new(Self::select(a)), Box::new(Self::select(b))),
            },
        }
    }
    fn lean(&self) -> String {
        match self {
            Self::Input => ".input".into(),
            Self::Literal(n) => format!("(.literal {n})"),
            Self::Immediate(o, a, n) => {
                format!("(.immediate .{} {} {n})", super::op_name(*o), a.lean())
            }
            Self::InputRight(o, a) => format!("(.inputRight .{} {})", super::op_name(*o), a.lean()),
            Self::Binary(o, a, b) => format!(
                "(.binary .{} {} {})",
                super::op_name(*o),
                a.lean(),
                b.lean()
            ),
        }
    }
}
pub struct CheckedCompactInput {
    rewritten: CheckedRewrittenInput,
    plan: CompactPlan,
    text: String,
}
impl CheckedCompactInput {
    pub fn input(&self) -> &CheckedInput {
        self.rewritten.input()
    }
    pub fn plan(&self) -> &CompactPlan {
        &self.plan
    }
    pub fn text(&self) -> &str {
        &self.text
    }
    /// Independently validate ELF64 layout invariants (`validate_direct_elf64`)
    /// and check decoded compact admission guards (both passing and failing
    /// branch paths) and selected register/immediate/spill body bytes against
    /// `proofs/InputCompact.lean` under pinned Lean 4.19.0 in a single pass.
    ///
    /// Topic: input proof generation
    pub fn certify_bytes(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        validate_direct_elf64(bytes, 512)?;
        let list = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        let guards_text = guards_lean(self.input().guard_specs())?;
        let text = normalize_lf(&format!(
            r#"{}
namespace NiyamInputCompactBytesGenerated
open Niyam NiyamInputGenerated NiyamInputRewriteGenerated NiyamInputCompact NiyamInputCompactGenerated
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def compactImage : List Nat := [{list}]
def compactGuards : List Guard := {guards_text}
theorem compact_bytes_exact :
    compactBytesMatch compactImage compactGuards selectedPlan = true := by
  rfl
theorem compact_machine_ok :
    NiyamNative.validElfHeader compactImage = true ∧
    (∀ x st, allGuardsHold compactGuards x = true →
      ∃ s', CompactSteps compactImage {{ pc := 253, rax := some x, stack := st }} s' ∧
        s'.pc = compactImage.length - 64 ∧ s'.rax = some (evaluate selectedPlan x).1 ∧ s'.stack = st) ∧
    (∀ x st, allGuardsHold compactGuards x = false →
      ∃ s', CompactSteps compactImage {{ pc := 253, rax := some x, stack := st }} s' ∧
        s'.pc = 178 ∧ s'.stack = st) :=
  compact_program_corresponds compactImage compactGuards selectedPlan compact_bytes_exact
#print axioms compact_bytes_exact
#print axioms compact_machine_ok
end NiyamInputCompactBytesGenerated
"#,
            self.text
        ));
        if text.len() > 524_288 {
            return Err(err(
                "E_LIMIT",
                "generated compact byte proof exceeds size limit",
            ));
        }
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        check_reports(&text, &lean, COMPACT_BYTES_REPORTS)?;
        Ok(text)
    }
}
/// Assemble the canonical LF compact input certificate without spawning Lean
/// so CLI callers can emit bytes and certify source, plan, guards, and decoded
/// machine bytes in a single pinned Lean pass via `CheckedCompactInput::certify_bytes`.
///
/// Topic: input proof generation
pub fn prepare_compact_input(source: &str) -> Result<CheckedCompactInput, Diagnostic> {
    let rewritten = prepare_rewritten_input(source)?;
    let plan = CompactPlan::select(&rewritten.tree);
    let plan_text = plan.lean();
    let text = normalize_lf(&format!(
        r#"{}
{}
namespace NiyamInputCompactGenerated
open Niyam NiyamInputGenerated NiyamInputRewriteGenerated NiyamInputCompact
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
def selectedPlan : Plan := {plan_text}
theorem selected_expand : expand selectedPlan = rewrittenTree := rfl
theorem selected_ok (a : Fin limit)
    (hp : specEval [.num a.val] helper0_pre = .ok (.boolean true)) :
    ∃ n : Fin limit,
      NiyamRuntime.run inputCode [.num a] = .ok [.num n, .num a] ∧
      NiyamRuntime.run rewrittenCode [.num a] = .ok [.num n, .num a] ∧
      NiyamInputCompact.evaluate selectedPlan a.val = (n.val, true) ∧
      specEval [.num n.val, .num a.val] helper0_post = .ok (.boolean true) := by
  obtain ⟨n, hn, post⟩ := (helper0_ok a).2.2.2.2 hp
  have original : evalIn [.num a] (NiyamInput.source inputTree) = .ok (.num n) := by rw [input_source]; exact hn
  have rewritten := rewrite_ok a n original
  have hc := NiyamInput.compile_correct inputTree [] (.num a) (.num n) original
  change NiyamRuntime.run (NiyamInput.compile inputTree 0) [.num a] = .ok [.num n, .num a] at hc
  rw [input_compile] at hc
  have hr := NiyamInput.compile_correct rewrittenTree [] (.num a) (.num n) rewritten
  change NiyamRuntime.run (NiyamInput.compile rewrittenTree 0) [.num a] = .ok [.num n, .num a] at hr
  rw [rewrite_compile] at hr
  have selected : evalIn [.num a] (NiyamInput.source (expand selectedPlan)) = .ok (.num n) := by
    rw [selected_expand]
    exact rewritten
  exact ⟨n, hc, hr, selection_correct selectedPlan a n selected, post⟩
#print axioms selected_expand
#print axioms selected_ok
end NiyamInputCompactGenerated
"#,
        rewritten.text(),
        include_str!("../../../proofs/InputCompact.lean")
    ));
    if text.len() > 524_288 {
        return Err(err("E_LIMIT", "generated compact proof exceeds size limit"));
    }
    Ok(CheckedCompactInput {
        rewritten,
        plan,
        text,
    })
}

/// Extend a prepared rewrite certificate with the selected compact plan proof
/// and verify all eleven upstream and downstream axiom reports in one Lean pass.
///
/// Topic: input proof generation
pub fn check_compact_input(source: &str) -> Result<CheckedCompactInput, Diagnostic> {
    let compact = prepare_compact_input(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&compact.text, &lean, COMPACT_REPORTS)?;
    Ok(compact)
}

#[cfg(test)]
mod rewrite_tests {
    use super::*;

    /// Verify `prepare_input` and `prepare_rewritten_input` succeed purely
    /// without invoking Lean, use `core_expr_model`, and `COMPACT_REPORTS`
    /// pins all eleven upstream and downstream axiom reports.
    ///
    /// Topic: tests
    #[test]
    fn pure_input_preparation_and_compact_reports_pin_all_obligations() {
        let src = "fn main(x: U64) -> U64 requires x <= 10 { (x + 0) * 1 + 2 }";
        let input = prepare_input(src).unwrap();
        assert!(!input.text().contains("-- Structural list helpers"));
        assert!(input.text().contains("theorem input_ok"));
        let rewritten = prepare_rewritten_input(src).unwrap();
        assert!(rewritten.text().contains("theorem rewrite_ok"));
        assert!(rewritten.text().contains("theorem rewrite_compile"));
        assert_eq!(COMPACT_REPORTS.len(), 11);
        for required in [
            "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
            "'NiyamInputGenerated.input_ok' does not depend on any axioms",
            "'NiyamInputRewriteGenerated.rewrite_compile' does not depend on any axioms",
            "'NiyamInputCompactGenerated.selected_ok' does not depend on any axioms",
        ] {
            assert!(COMPACT_REPORTS.contains(&required), "missing {required}");
        }
        assert_eq!(COMPACT_BYTES_REPORTS.len(), 19);
        let prepared = prepare_compact_input(src).unwrap();
        assert_eq!(prepared.input().guard_specs(), &[(Op::Le, 10)]);
        let bad_elf = prepared.certify_bytes(&[0u8; 320]).unwrap_err();
        assert_eq!(bad_elf.code, "E_ELF_LAYOUT");
    }

    #[test]
    #[ignore = "requires pinned Lean"]
    fn kernel_rejects_false_rewrite_witness() {
        let src = "fn main(x: U64) -> U64 { (x + 0) * 1 }";
        let checked = check_rewritten_input(src).unwrap();
        let mut mutated = String::new();
        for line in checked.text().lines() {
            if line.starts_with("theorem rewrite_ok :") {
                mutated.push_str(
                    "theorem rewrite_ok : Preserves inputTree rewrittenTree := same inputTree\n",
                );
            } else {
                mutated.push_str(line);
                mutated.push('\n');
            }
        }
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(
            check_reports(
                &mutated,
                &lean,
                &["'NiyamInputRewriteGenerated.rewrite_ok' does not depend on any axioms"]
            )
            .is_err()
        );
    }

    #[test]
    #[ignore = "requires pinned Lean"]
    fn compact_kernel_rejects_wrong_selected_plan() {
        let checked =
            check_compact_input("fn main(x: U64) -> U64 requires x <= 10 { x + 2 }").unwrap();
        let mutated = checked
            .text()
            .lines()
            .map(|line| {
                if line.starts_with("def selectedPlan :") {
                    "def selectedPlan : Plan := .input"
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(
            check_reports(
                &mutated,
                &lean,
                &["'NiyamInputCompactGenerated.selected_ok' does not depend on any axioms"]
            )
            .is_err()
        );
    }
}
