#![forbid(unsafe_code)]
//! Universal modular contract and closed-main proof bridge over canonical typed IR.
//! Lean independently checks canonical IR well-formedness, formal IR-to-core lowering
//! correspondence, modular helper contracts, and closed-main concrete evaluation.
//! Source parser, checker selection, OS, and native codegen remain trusted.
use niyam_core::{CORE_MODEL_VERSION, IrExpr, IrExprKind, IrProgram, IrSpecExpr, IrSpecExprKind};
use niyam_eval::Value;
use niyam_syntax::{Diagnostic, Op, Span, Type};
mod binary_size;
pub use binary_size::check_binary_size;
mod compiler_dag;
mod custom_loop;
pub use compiler_dag::{check_compiler_dag, check_compiler_dag_parallel, execute_compiler_dag};
mod elf64;
pub use elf64::{
    DIRECT_ELF_ENTRY, ELF64_HEADER_SIZE, ELF64_PHDR_SIZE, Elf64Layout, validate_direct_elf64,
};
mod frame_machine;
mod heap_machine;
pub use heap_machine::{
    BranchArmPlan, CheckedHeap, HeapIndex, HeapPlan, MultiBranchPlan, MultiLoopPlan, check_heap,
};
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
    prepare_compact_input,
};
mod native_bytes;
mod native_io;
mod native_stream;
mod scalability;
pub use native_bytes::check_native_bytes;
pub use native_io::check_compact_io;
pub use native_stream::{CheckedNativeStream, check_native_stream};
pub use scalability::{
    AUX_SHARED_BYTES, AUX_SLOT_BYTES, ExecBounds, MAX_AUX_STATE_BYTES, MAX_CHANNEL_DEPTH,
    MAX_DAG_AST_VISITS, MAX_DAG_NODES, MAX_DAG_PARAMS, MAX_EDGES, MAX_EGRAPH_CLASSES,
    MAX_EGRAPH_NODES, MAX_NODES, MAX_PARTITION_PAYLOAD_BYTES, MAX_PARTITIONS, MAX_RETRIES,
    MAX_REWRITE_STEPS, MAX_TOTAL_PAYLOAD_BYTES, MAX_WORKER_QUEUE, MAX_WORKERS, OptExpr,
    WORKER_STACK_BYTES, aux_state_bytes, verify_execution_graph_certificate,
    verify_optimization_certificate, verify_scalable_dag_certificate,
    verify_scalable_stream_certificate,
};
pub mod runtime;
mod ternary;
mod universal;
pub use memory::check_memory_source;
use std::{
    env, fs,
    io::{self, Read},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
pub use ternary::check_ternary_shape;

/// Embedded canonical Lean 4 core model checked alongside generated certificates.
///
/// Topic: proof checking
const MODEL: &str = include_str!("../../../proofs/Core.lean");
/// Expected Lean version substring required from the pinned `NIYAM_LEAN` binary.
///
/// Topic: proof checking
const LEAN_VERSION: &str = "version 4.19.0,";
/// Expected Lean git commit prefix required from the pinned `NIYAM_LEAN` binary.
///
/// Topic: proof checking
const LEAN_COMMIT: &str = "6caaee842e94";
/// Exact axiom-free report line required for `NiyamGenerated.program_ok`.
///
/// Topic: proof checking
const AXIOM_REPORT: &str = "'NiyamGenerated.program_ok' does not depend on any axioms";
/// Maximum wall-clock duration allowed for a single Lean checker invocation.
///
/// Topic: Lean checker invocation
const TOOL_TIMEOUT: Duration = Duration::from_secs(90);
/// Polling interval between `try_wait` checks while waiting for Lean to exit.
///
/// Topic: Lean checker invocation
const TOOL_POLL_INTERVAL: Duration = Duration::from_millis(10);
/// Upper bound on captured stdout or stderr bytes from a single tool run.
///
/// Topic: Lean checker invocation
const MAX_TOOL_OUTPUT_BYTES: usize = 16 * 1024 * 1024;
/// Upper bound on generated canonical Lean certificate bytes.
///
/// Topic: strict source proof lowering
const MAX_PROOF_BYTES: usize = 524_288;
/// Monotonic counter used to give concurrent temporary Lean files unique names.
///
/// Topic: proof checking
static NEXT: AtomicU64 = AtomicU64::new(0);

/// Construct a zero-span diagnostic for proof-gate failures; called across `niyam-proof`.
///
/// Topic: strict source proof lowering
fn err(code: &'static str, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, Span { start: 0, end: 0 }, message)
}

/// Normalize CRLF and bare CR line endings to canonical LF so embedded models
/// and generated certificates stay byte-identical across Windows and Unix.
///
/// Topic: canonical proof text normalization
pub(crate) fn normalize_lf(text: &str) -> String {
    if !text.contains('\r') {
        return text.to_owned();
    }
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// Return the normalized expression-level prefix of `proofs/Core.lean` up to
/// `-- Structural list helpers`, closed with `end Niyam`, for callers that do
/// not need IR lowering or modular call-guard theorems.
///
/// Topic: canonical proof text normalization
pub(crate) fn core_expr_model() -> String {
    let full = normalize_lf(MODEL);
    if let Some((head, _)) = full.split_once("\n-- Structural list helpers") {
        format!("{head}\nend Niyam\n")
    } else {
        full
    }
}

/// Owned temporary directory used to pass generated Lean certificates to the
/// checker and clean them up automatically on drop.
///
/// Topic: proof scratch directory
pub struct Scratch(PathBuf);
impl Scratch {
    /// Creates a uniquely named scratch directory with restrictive permissions
    /// on Unix targets and default directory creation on non-Unix targets.
    ///
    /// Topic: proof scratch directory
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
            #[cfg(unix)]
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            #[cfg(not(unix))]
            let builder = fs::DirBuilder::new();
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
    /// Return the temporary directory path managed by this `Scratch` guard.
    ///
    /// Topic: proof scratch directory
    pub fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for Scratch {
    /// Remove the temporary scratch directory when the guard goes out of scope.
    ///
    /// Topic: proof scratch directory
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Map a binary operator to its Lean `Niyam.Op` constructor name.
///
/// Topic: strict source proof lowering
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

/// Map a primitive `Type` to its Lean `Niyam.Ty` constructor name; called by IR encoders.
///
/// Topic: strict source proof lowering
fn lean_ty(ty: Type) -> &'static str {
    match ty {
        Type::U64 => "Ty.num",
        Type::Bool => "Ty.boolean",
    }
}

/// Serialize a canonical `IrSpecExpr` into Lean `Niyam.Expr` syntax (identical to
/// `Core.lean` contract expressions, permitting unbounded natural literals).
///
/// Topic: strict source proof lowering
pub(crate) fn lower_ir_spec_to_core(expr: &IrSpecExpr) -> String {
    match &expr.kind {
        IrSpecExprKind::Nat(digits) => format!("(Expr.number {digits})"),
        IrSpecExprKind::Bool(b) => format!("(Expr.boolean {b})"),
        IrSpecExprKind::Var(i) => format!("(Expr.var {i})"),
        IrSpecExprKind::Not(inner) => format!("(Expr.not {})", lower_ir_spec_to_core(inner)),
        IrSpecExprKind::Binary(op, left, right) => format!(
            "(Expr.binary Op.{} {} {})",
            op_name(*op),
            lower_ir_spec_to_core(left),
            lower_ir_spec_to_core(right)
        ),
        IrSpecExprKind::If(cond, yes, no) => format!(
            "(Expr.choose {} {} {})",
            lower_ir_spec_to_core(cond),
            lower_ir_spec_to_core(yes),
            lower_ir_spec_to_core(no)
        ),
    }
}

/// Serialize a canonical `IrExpr` into Lean `Niyam.IrExpr` syntax for `def irProgram`.
///
/// Topic: strict source proof lowering
fn encode_lean_ir_expr(expr: &IrExpr) -> String {
    match &expr.kind {
        IrExprKind::U64(n) => format!("(IrExpr.number {n})"),
        IrExprKind::Bool(b) => format!("(IrExpr.boolean {b})"),
        IrExprKind::Var(i) => format!("(IrExpr.var {i})"),
        IrExprKind::Not(inner) => format!("(IrExpr.not {})", encode_lean_ir_expr(inner)),
        IrExprKind::Binary(op, left, right) => format!(
            "(IrExpr.binary Op.{} {} {})",
            op_name(*op),
            encode_lean_ir_expr(left),
            encode_lean_ir_expr(right)
        ),
        IrExprKind::If(cond, yes, no) => format!(
            "(IrExpr.choose {} {} {})",
            encode_lean_ir_expr(cond),
            encode_lean_ir_expr(yes),
            encode_lean_ir_expr(no)
        ),
        IrExprKind::Let { value, body } => format!(
            "(IrExpr.letIn {} {})",
            encode_lean_ir_expr(value),
            encode_lean_ir_expr(body)
        ),
        IrExprKind::Call { callee, args } => {
            let encoded_args = args
                .iter()
                .map(encode_lean_ir_expr)
                .collect::<Vec<_>>()
                .join(", ");
            format!("(IrExpr.call {callee} [{encoded_args}])")
        }
    }
}

/// Serialize an entire canonical `IrProgram` into Lean `Niyam.IrProgram` syntax so
/// the Lean kernel independently verifies `irCheckProgram` and `irLowerProgram`.
///
/// Topic: strict source proof lowering
fn encode_lean_ir_program(ir: &IrProgram) -> String {
    let entries = ir
        .functions
        .iter()
        .map(|f| {
            let params = f
                .params
                .iter()
                .map(|ty| lean_ty(*ty))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{{ params := [{params}], result := {}, pre := {}, post := {}, body := {} }}",
                lean_ty(f.result),
                lower_ir_spec_to_core(&f.requires),
                lower_ir_spec_to_core(&f.ensures),
                encode_lean_ir_expr(&f.body)
            )
        })
        .collect::<Vec<_>>()
        .join(",\n  ");
    format!("[\n  {entries}\n]")
}

/// Lower a canonical `IrExpr` into Lean `Niyam.Expr` matching `Core.irLowerExpr`
/// definitionally (`rfl`), using `shiftExpr` on multi-argument calls and referencing
/// earlier lowered `(pre, body, post)` definitions by name.
///
/// Topic: strict source proof lowering
pub(crate) fn lower_ir_expr_to_core(
    expr: &IrExpr,
    func_def_names: &[(String, String, String)],
) -> Result<String, Diagnostic> {
    Ok(match &expr.kind {
        IrExprKind::U64(n) => format!("(Expr.number {n})"),
        IrExprKind::Bool(b) => format!("(Expr.boolean {b})"),
        IrExprKind::Var(i) => format!("(Expr.var {i})"),
        IrExprKind::Not(inner) => format!(
            "(Expr.not {})",
            lower_ir_expr_to_core(inner, func_def_names)?
        ),
        IrExprKind::Binary(op, left, right) => format!(
            "(Expr.binary Op.{} {} {})",
            op_name(*op),
            lower_ir_expr_to_core(left, func_def_names)?,
            lower_ir_expr_to_core(right, func_def_names)?
        ),
        IrExprKind::If(cond, yes, no) => format!(
            "(Expr.choose {} {} {})",
            lower_ir_expr_to_core(cond, func_def_names)?,
            lower_ir_expr_to_core(yes, func_def_names)?,
            lower_ir_expr_to_core(no, func_def_names)?
        ),
        IrExprKind::Let { value, body } => format!(
            "(Expr.letIn {} {})",
            lower_ir_expr_to_core(value, func_def_names)?,
            lower_ir_expr_to_core(body, func_def_names)?
        ),
        IrExprKind::Call { callee, args } => {
            let (c_pre, c_body, c_post) = func_def_names.get(*callee).ok_or_else(|| {
                Diagnostic::new(
                    "E_PROOF_SCOPE",
                    expr.span,
                    "call target must be an earlier topologically verified function",
                )
            })?;
            let mut lowered_args = Vec::with_capacity(args.len());
            for arg in args {
                lowered_args.push(lower_ir_expr_to_core(arg, func_def_names)?);
            }
            let mut acc = format!("(Expr.guard {c_pre} {c_body} {c_post})");
            for (offset, arg_expr) in lowered_args.into_iter().enumerate().rev() {
                let shifted = if offset == 0 {
                    arg_expr
                } else {
                    format!("(shiftExpr {offset} 0 {arg_expr})")
                };
                acc = format!("(Expr.letIn {shifted} {acc})");
            }
            acc
        }
    })
}

/// Format a concrete `Value` witness as a Lean `Niyam.Value` term.
///
/// Topic: strict source proof lowering
fn formal_value(value: Value) -> String {
    match value {
        Value::U64(n) => format!("(Value.num ⟨{n}, by decide⟩)"),
        Value::Bool(b) => format!("(Value.boolean {b})"),
    }
}

/// Prepared proof bundle prior to invoking the independent Lean checker.
///
/// Topic: strict source proof lowering
struct PreparedProgram {
    proof_text: String,
    ir_artifact: String,
    ir_hash: String,
    value: Option<Value>,
}

/// Generated Lean definitions and theorem conjunction fragments for all helper
/// functions in topological order; produced by `emit_helper_sections`.
///
/// Topic: strict source proof lowering
struct HelperSections {
    func_def_names: Vec<(String, String, String)>,
    definitions: String,
    props: String,
    terms: String,
}

/// Assign Lean `(pre, body, post)` names in canonical IR order and emit modular
/// universal proof blocks for every helper function; called by `prepare_program`.
///
/// Topic: strict source proof lowering
fn emit_helper_sections(ir: &IrProgram, executable: bool) -> Result<HelperSections, Diagnostic> {
    let mut func_def_names: Vec<(String, String, String)> = Vec::with_capacity(ir.functions.len());
    let mut helper_indices: Vec<Option<usize>> = Vec::with_capacity(ir.functions.len());
    let mut next_helper = 0usize;
    for func in &ir.functions {
        if executable && ir.main == Some(func.id) {
            func_def_names.push(("pre".into(), "body".into(), "post".into()));
            helper_indices.push(None);
        } else {
            let h = next_helper;
            next_helper += 1;
            func_def_names.push((
                format!("helper{h}_pre"),
                format!("helper{h}_body"),
                format!("helper{h}_post"),
            ));
            helper_indices.push(Some(h));
        }
    }

    let mut definitions = String::new();
    let mut props = String::new();
    let mut terms = String::new();
    let mut verified_helpers: Vec<Option<universal::VerifiedHelper<'_>>> =
        (0..ir.functions.len()).map(|_| None).collect();

    for func in &ir.functions {
        if let Some(h) = helper_indices[func.id] {
            let helper_code = universal::generate(func, h, ir, &func_def_names, &verified_helpers)?;
            definitions.push_str(&helper_code);
            props.push_str(&format!(" ∧ helper{h}_spec"));
            terms.push_str(&format!(", helper{h}_ok"));
            verified_helpers[func.id] = Some(universal::VerifiedHelper {
                func,
                helper_index: h,
            });
        }
    }

    Ok(HelperSections {
        func_def_names,
        definitions,
        props,
        terms,
    })
}

/// Assemble the canonical LF Lean certificate for an executable program with `main`;
/// called by `prepare_program`.
///
/// Topic: strict source proof lowering
fn assemble_executable_proof(
    ir: &IrProgram,
    sections: &HelperSections,
    ir_lean: &str,
    lowered_list: &str,
) -> Result<(String, Value), Diagnostic> {
    let main = ir
        .main_function()
        .ok_or_else(|| err("E_PROOF_SCOPE", "strict mode requires main"))?;
    let body = lower_ir_expr_to_core(&main.body, &sections.func_def_names)?;
    let pre = lower_ir_spec_to_core(&main.requires);
    let post = lower_ir_spec_to_core(&main.ensures);
    // The Rust IR evaluator proposes a concrete witness; it is not a proof authority.
    let result = niyam_eval::evaluate_ir_body(ir)?;
    let witness = formal_value(result);
    let ty = lean_ty(main.result);
    let proof = normalize_lf(&format!(
        r#"{MODEL}

namespace NiyamGenerated
open Niyam
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
def irProgram : IrProgram := {ir_lean}
{}
def body : Expr := {body}
def pre : Expr := {pre}
def post : Expr := {post}
def witness : Value := {witness}
theorem program_ok :
    irCheckProgram irProgram = true ∧
    irLowerProgram irProgram = some [{lowered_list}] ∧
    typeOf [] body = some {ty} ∧
    specTypeOf [] pre = some Ty.boolean ∧
    specTypeOf [{ty}] post = some Ty.boolean ∧
    specEval [] pre = .ok (.boolean true) ∧
    eval body = .ok witness ∧
    specEval [toSpec witness] post = .ok (.boolean true){} := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl{}⟩
#print axioms program_ok
end NiyamGenerated
"#,
        sections.definitions, sections.props, sections.terms
    ));
    Ok((proof, result))
}

/// Assemble the canonical LF Lean certificate for a library module without `main`;
/// called by `prepare_program`.
///
/// Topic: strict source proof lowering
fn assemble_library_proof(sections: &HelperSections, ir_lean: &str, lowered_list: &str) -> String {
    normalize_lf(&format!(
        r#"{MODEL}

namespace NiyamGenerated
open Niyam
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
def irProgram : IrProgram := {ir_lean}
{}
theorem program_ok :
    irCheckProgram irProgram = true ∧
    irLowerProgram irProgram = some [{lowered_list}]{} := by
  exact ⟨rfl, rfl{}⟩
#print axioms program_ok
end NiyamGenerated
"#,
        sections.definitions, sections.props, sections.terms
    ))
}

/// Parse, statically validate, build canonical typed IR, lower, and assemble a
/// canonical LF Lean certificate for either an executable (`executable == true`)
/// or a library module (`executable == false`).
///
/// Topic: strict source proof lowering
fn prepare_program(source: &str, executable: bool) -> Result<PreparedProgram, Diagnostic> {
    let checked = niyam_core::check(niyam_syntax::parse(source)?, executable)?;
    let ir = checked.ir();
    let ir_artifact = ir.encode_artifact();
    let ir_hash = ir.sha256_hex();

    let sections = emit_helper_sections(ir, executable)?;
    let ir_lean = encode_lean_ir_program(ir);
    let lowered_list = sections
        .func_def_names
        .iter()
        .map(|(p, b, q)| format!("({p}, {b}, {q})"))
        .collect::<Vec<_>>()
        .join(", ");

    let (proof_text, value) = if executable {
        let (proof, result) = assemble_executable_proof(ir, &sections, &ir_lean, &lowered_list)?;
        (proof, Some(result))
    } else {
        (
            assemble_library_proof(&sections, &ir_lean, &lowered_list),
            None,
        )
    };

    if proof_text.len() > MAX_PROOF_BYTES {
        return Err(err("E_LIMIT", "generated proof size exceeds limit"));
    }
    Ok(PreparedProgram {
        proof_text,
        ir_artifact,
        ir_hash,
        value,
    })
}

/// Convenience wrapper preparing an executable strict program for unit tests.
///
/// Topic: strict source proof lowering
#[cfg(test)]
fn prepare(source: &str) -> Result<(String, Value), Diagnostic> {
    let prepared = prepare_program(source, true)?;
    let value = prepared
        .value
        .ok_or_else(|| err("E_PROOF_SCOPE", "strict mode requires main"))?;
    Ok((prepared.proof_text, value))
}

/// Strip Lean toolchain override environment variables and detach stdin before
/// invoking the pinned checker; called by `tool_output` and `niyam-proof` tests.
///
/// Topic: Lean checker invocation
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
/// Read at most `limit` bytes from a child pipe so memory stays bounded.
///
/// Topic: Lean checker invocation
fn read_bounded(pipe: impl Read, limit: usize) -> io::Result<Vec<u8>> {
    let mut buf = Vec::new();
    let max_read = (limit as u64).saturating_add(1);
    pipe.take(max_read).read_to_end(&mut buf)?;
    if buf.len() > limit {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("proof tool output exceeds {limit} byte limit"),
        ));
    }
    Ok(buf)
}

/// Kill and reap a child process on timeout or wait failure so no handle leaks.
///
/// Topic: Lean checker invocation
fn terminate_child(child: &mut Child) {
    let _ = child.kill();
    let _ = child.wait();
}

/// Poll a spawned child until it exits or `timeout` elapses, killing and
/// reaping it if the deadline is reached or waiting fails.
///
/// Topic: Lean checker invocation
fn wait_with_timeout(child: &mut Child, timeout: Duration) -> Result<ExitStatus, Diagnostic> {
    let deadline = Instant::now() + timeout;
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return Ok(status),
            Ok(None) => {
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    terminate_child(child);
                    return Err(err(
                        "E_PROOF_TOOL",
                        format!("pinned Lean exceeded {}s timeout", timeout.as_secs()),
                    ));
                }
                thread::sleep(remaining.min(TOOL_POLL_INTERVAL));
            }
            Err(e) => {
                terminate_child(child);
                return Err(err(
                    "E_PROOF_TOOL",
                    format!("failed while waiting for pinned Lean: {e}"),
                ));
            }
        }
    }
}

/// Join a scoped pipe-reader thread and map panics or IO errors to diagnostics.
///
/// Topic: Lean checker invocation
fn join_pipe(
    handle: thread::ScopedJoinHandle<'_, io::Result<Vec<u8>>>,
    stream_name: &str,
) -> Result<Vec<u8>, Diagnostic> {
    handle
        .join()
        .map_err(|_| {
            err(
                "E_PROOF_TOOL",
                format!("Lean {stream_name} reader panicked"),
            )
        })?
        .map_err(|e| {
            err(
                "E_PROOF_IO",
                format!("failed reading Lean {stream_name}: {e}"),
            )
        })
}

/// Run a command directly with piped stdout/stderr drained on scoped threads
/// and enforce a cross-platform wall-clock timeout without external wrappers.
///
/// Topic: Lean checker invocation
fn run_command_bounded(cmd: &mut Command, timeout: Duration) -> Result<Output, Diagnostic> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd
        .spawn()
        .map_err(|e| err("E_PROOF_TOOL", format!("cannot launch pinned Lean: {e}")))?;
    let (Some(stdout_pipe), Some(stderr_pipe)) = (child.stdout.take(), child.stderr.take()) else {
        terminate_child(&mut child);
        return Err(err(
            "E_PROOF_TOOL",
            "cannot capture stdout/stderr pipes for pinned Lean",
        ));
    };
    let (status_res, stdout_res, stderr_res) = thread::scope(|scope| {
        let out_handle = scope.spawn(|| read_bounded(stdout_pipe, MAX_TOOL_OUTPUT_BYTES));
        let err_handle = scope.spawn(|| read_bounded(stderr_pipe, MAX_TOOL_OUTPUT_BYTES));
        let status_res = wait_with_timeout(&mut child, timeout);
        (
            status_res,
            join_pipe(out_handle, "stdout"),
            join_pipe(err_handle, "stderr"),
        )
    });
    let status = status_res?;
    Ok(Output {
        status,
        stdout: stdout_res?,
        stderr: stderr_res?,
    })
}

/// Execute the pinned Lean binary directly with a sanitized environment and
/// bounded wall-clock wait across Windows and Unix hosts.
///
/// Topic: Lean checker invocation
fn tool_output(path: &std::ffi::OsStr, args: &[&std::ffi::OsStr]) -> Result<Output, Diagnostic> {
    let mut cmd = Command::new(path);
    cmd.args(args);
    clean_environment(&mut cmd);
    run_command_bounded(&mut cmd, TOOL_TIMEOUT)
}
/// Verify generated Lean proof text against the default `NiyamGenerated.program_ok`
/// axiom-free report; called by `check_source` and tests.
///
/// Topic: Lean checker invocation
fn check_text(text: &str, lean: &std::ffi::OsStr) -> Result<(), Diagnostic> {
    check_reports(text, lean, &[AXIOM_REPORT])
}
/// Check that one `#print axioms` output line satisfies the restricted
/// `propext`-only policy for a named theorem (no `Classical.choice`,
/// `Quot.sound`, `sorryAx`, `Lean.ofReduceBool`, or custom axioms).
///
/// Topic: Lean checker invocation
fn satisfies_propext_only(stdout: &str, theorem: &str) -> bool {
    let axiom_free = format!("'{theorem}' does not depend on any axioms");
    let propext_only = format!("'{theorem}' depends on axioms: [propext]");
    let prefix = format!("'{theorem}' depends on axioms:");
    let mut matched = false;
    for line in stdout.lines().map(str::trim) {
        if line == axiom_free || line == propext_only {
            matched = true;
        } else if line.starts_with(&prefix) {
            return false;
        }
    }
    matched
}
/// Validate raw Lean checker output against exact pinned reports in
/// `strict_reports`, the restricted `propext`-only theorem allowlist in
/// `propext_theorems`, and fail-closed `sorry`, `sorryAx`, and unlisted-axiom
/// guards.
///
/// Called by `check_reports_policy`, unit tests in
/// `tests::pinned_axiom_report_policy_accepts_exact_and_rejects_sorry`, and
/// `scalability::tests::propext_only_policy_rejects_disallowed_axioms`.
/// Delegates per-theorem checks to `satisfies_propext_only`.
///
/// Topic: Lean checker invocation
fn validate_lean_output_policy(
    stdout: &str,
    stderr: &str,
    strict_reports: &[&str],
    propext_theorems: &[&str],
) -> bool {
    if stdout.contains("declaration uses 'sorry'")
        || stderr.contains("declaration uses 'sorry'")
        || stdout.contains("sorryAx")
        || stderr.contains("sorryAx")
        || strict_reports
            .iter()
            .any(|report| report.contains("sorryAx"))
    {
        return false;
    }
    let no_unlisted_axioms = stdout
        .lines()
        .map(str::trim)
        .filter(|line| line.contains("depends on axioms:"))
        .all(|line| {
            strict_reports.contains(&line)
                || propext_theorems
                    .iter()
                    .any(|thm| line == format!("'{thm}' depends on axioms: [propext]"))
        });
    let strict_ok = strict_reports
        .iter()
        .all(|report| stdout.lines().any(|line| line.trim() == *report));
    let propext_ok = propext_theorems
        .iter()
        .all(|theorem| satisfies_propext_only(stdout, theorem));
    no_unlisted_axioms && strict_ok && propext_ok
}
/// Run the pinned Lean checker against canonical LF proof text, enforcing exact
/// pinned report lines for `strict_reports`, the restricted `propext`-only
/// policy for `propext_theorems`, and fail-closed `sorry`/`sorryAx`/unlisted-axiom
/// checks.
///
/// Topic: Lean checker invocation
fn check_reports_policy(
    text: &str,
    lean: &std::ffi::OsStr,
    strict_reports: &[&str],
    propext_theorems: &[&str],
) -> Result<(), Diagnostic> {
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
    let canonical = normalize_lf(text);
    fs::write(&file, canonical).map_err(|e| err("E_PROOF_IO", e.to_string()))?;
    let out = tool_output(lean, &[file.as_os_str()])?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let policy_ok = validate_lean_output_policy(&stdout, &stderr, strict_reports, propext_theorems);
    if !out.status.success() || !policy_ok {
        let summary: String = format!("{stdout}\n{stderr}").chars().take(1200).collect();
        return Err(err(
            "E_PROOF_REJECTED",
            format!("Lean rejected proof or axiom policy: {summary}"),
        ));
    }
    Ok(())
}
/// Run the pinned Lean checker against canonical LF proof text and verify that
/// every required theorem axiom report matches the exact pinned `reports`
/// (rejecting `sorry`, `sorryAx`, and any unlisted axiom dependency).
///
/// Topic: Lean checker invocation
fn check_reports(text: &str, lean: &std::ffi::OsStr, reports: &[&str]) -> Result<(), Diagnostic> {
    check_reports_policy(text, lean, reports, &[])
}

/// Constructed only after the independent Lean process accepts the exact generated
/// theorem, canonical typed IR validation, and lowering correspondence.
///
/// Topic: strict source proof lowering
pub struct CheckedProof {
    source: String,
    text: String,
    ir_artifact: String,
    ir_hash: String,
    value: Value,
}
impl CheckedProof {
    /// Return the original verified source text.
    ///
    /// Topic: strict source proof lowering
    pub fn source(&self) -> &str {
        &self.source
    }
    /// Return the exact Lean 4 certificate accepted by the pinned kernel.
    ///
    /// Topic: strict source proof lowering
    pub fn text(&self) -> &str {
        &self.text
    }
    /// Return the canonical versioned `.nyir` artifact bound to this certificate.
    ///
    /// Topic: strict source proof lowering
    pub fn ir_artifact(&self) -> &str {
        &self.ir_artifact
    }
    /// Return the 64-hex SHA-256 digest of the canonical typed IR body.
    ///
    /// Topic: strict source proof lowering
    pub fn ir_hash(&self) -> &str {
        &self.ir_hash
    }
    /// Return the formal core model version identifier bound to this certificate.
    ///
    /// Topic: strict source proof lowering
    pub fn model_version(&self) -> &'static str {
        CORE_MODEL_VERSION
    }
    /// Return the verified `main` result witness.
    ///
    /// Topic: strict source proof lowering
    pub fn value(&self) -> Value {
        self.value
    }
}

/// Constructed only after the independent Lean process accepts every function and
/// modular contract in a library module (without requiring `main`).
///
/// Topic: strict source proof lowering
pub struct CheckedLibraryProof {
    source: String,
    text: String,
    ir_artifact: String,
    ir_hash: String,
}
impl CheckedLibraryProof {
    /// Return the original verified library source text.
    ///
    /// Topic: strict source proof lowering
    pub fn source(&self) -> &str {
        &self.source
    }
    /// Return the exact Lean 4 certificate accepted by the pinned kernel.
    ///
    /// Topic: strict source proof lowering
    pub fn text(&self) -> &str {
        &self.text
    }
    /// Return the canonical versioned `.nyir` artifact bound to this certificate.
    ///
    /// Topic: strict source proof lowering
    pub fn ir_artifact(&self) -> &str {
        &self.ir_artifact
    }
    /// Return the 64-hex SHA-256 digest of the canonical typed IR body.
    ///
    /// Topic: strict source proof lowering
    pub fn ir_hash(&self) -> &str {
        &self.ir_hash
    }
}

/// Verify an executable Niyam v0.1 source file (requiring zero-arg `main`) using
/// pinned Lean 4.19.0 and zero axioms.
///
/// Topic: strict source proof lowering
pub fn check_source(source: &str) -> Result<CheckedProof, Diagnostic> {
    let prepared = prepare_program(source, true)?;
    let value = prepared
        .value
        .ok_or_else(|| err("E_PROOF_SCOPE", "strict mode requires main"))?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&prepared.proof_text, &lean)?;
    Ok(CheckedProof {
        source: source.to_owned(),
        text: prepared.proof_text,
        ir_artifact: prepared.ir_artifact,
        ir_hash: prepared.ir_hash,
        value,
    })
}

/// Verify a library Niyam v0.1 source file (no `main` required) using pinned Lean
/// 4.19.0, proving canonical IR validity, lowering correspondence, and every
/// function's modular contract with zero axioms.
///
/// Topic: strict source proof lowering
pub fn check_library_source(source: &str) -> Result<CheckedLibraryProof, Diagnostic> {
    let prepared = prepare_program(source, false)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&prepared.proof_text, &lean)?;
    Ok(CheckedLibraryProof {
        source: source.to_owned(),
        text: prepared.proof_text,
        ir_artifact: prepared.ir_artifact,
        ir_hash: prepared.ir_hash,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Verify basic lowering, de Bruijn indexing, and strict-scope rejections.
    ///
    /// Topic: tests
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
    /// Verify unguarded arithmetic, contradictory preconditions, false postconditions,
    /// unguarded division/remainder, undefined contracts, and modular callee precondition
    /// violations are all rejected before kernel admission.
    ///
    /// Topic: tests
    #[test]
    fn universal_scope_and_range_rejections() {
        for source in [
            "fn bad(x: U64) -> U64 { x + 1 } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 { x - 1 } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 { x * x } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 requires x < 1 && x > 1 { x } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 requires false { x } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 requires x <= 5 ensures result == 99 { x } fn main() -> U64 { 0 }",
            "fn bad(a: U64, b: U64) -> U64 { a / b } fn main() -> U64 { 0 }",
            "fn bad(a: U64, b: U64) -> U64 { a % b } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 requires 1 / 0 == 1 { x } fn main() -> U64 { 0 }",
            "fn bad(x: U64) -> U64 requires x - 1 == 0 { x } fn main() -> U64 { 0 }",
            // Modular callee precondition violation: caller does not guarantee x < MAX!
            "fn add1(x: U64) -> U64 requires x < 18446744073709551615 ensures result == x + 1 { x + 1 }
             fn caller(y: U64) -> U64 { add1(y) }
             fn main() -> U64 { 0 }",
            // Modularity check: weak callee postcondition (`ensures true`) cannot justify caller's second call.
            "fn inc_weak(x: U64) -> U64 requires x < 18446744073709551615 { x + 1 }
             fn twice_bad(y: U64) -> U64 requires y < 10 { inc_weak(inc_weak(y)) }
             fn main() -> U64 { 0 }",
        ] {
            assert!(prepare(source).is_err(), "must reject: {source}");
        }
    }

    /// Verify M1 v0.1 canonical IR lowering, modular helper-to-helper calls, Bool helpers,
    /// branch-guarded division, short-circuit guards, lets, relational preconditions,
    /// unbounded contract literals, and library mode all generate valid Lean certificates.
    ///
    /// Topic: tests
    #[test]
    fn m1_modular_and_ir_lowering_admissions() {
        for source in [
            "fn div1(x: U64) -> U64 { x / 1 } fn main() -> U64 { div1(42) }",
            "fn id_bool(x: Bool) -> Bool ensures result == x { x } fn main() -> Bool { id_bool(true) }",
            "fn f(x: U64) -> U64 { x } fn g(x: U64) -> U64 { f(x) } fn main() -> U64 { g(7) }",
            "fn safe_div(a: U64, b: U64) -> U64 ensures result <= a { if b == 0 { 0 } else { a / b } } fn main() -> U64 { safe_div(20, 0) + safe_div(20, 4) }",
            "fn add1(x: U64) -> U64 requires x < 18446744073709551615 ensures result == x + 1 { x + 1 }
             fn add2(y: U64) -> U64 requires y < 18446744073709551614 ensures result == y + 2 { let t = add1(y); add1(t) }
             fn main() -> U64 ensures result == 42 { add2(40) }",
            "fn big_lit(x: U64) -> U64 requires x + 1 < 18446744073709551616 ensures result == x + 1 && result < 18446744073709551616 { x + 1 }
             fn main() -> U64 { big_lit(41) }",
            "fn abs_diff(a: U64, b: U64) -> U64 ensures result <= a || result <= b { if a >= b { a - b } else { b - a } }
             fn main() -> U64 { abs_diff(3, 10) }",
            "fn sc(a: U64, b: U64) -> Bool { b != 0 && a / b > 0 } fn main() -> Bool { sc(10, 0) }",
            "fn const_ans() -> U64 ensures result == 42 { 42 } fn main() -> U64 { const_ans() }",
        ] {
            let (proof, _) = prepare(source).unwrap_or_else(|e| panic!("failed {source}: {e}"));
            assert!(proof.contains("irCheckProgram irProgram = true"));
            assert!(proof.contains("irLowerProgram irProgram = some"));
        }
        // Library mode (no main) prepares cleanly.
        let lib = prepare_program(
            "fn add1(x: U64) -> U64 requires x < 18446744073709551615 ensures result == x + 1 { x + 1 }",
            false,
        )
        .unwrap();
        assert!(lib.value.is_none());
        assert!(lib.proof_text.contains("irCheckProgram irProgram = true"));
    }

    /// Exercise the full M1 v0.1 modular contract suite under pinned Lean 4.19.0:
    /// branch-guarded division, short-circuit guards, modular helper-to-helper calls,
    /// Bool functions, let bindings, relational preconditions, unbounded contract literals,
    /// library checking, and forged IR rejection.
    ///
    /// Topic: tests
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn m1_modular_kernel_full_gate() {
        let cases: &[(&str, Value)] = &[
            (
                "fn safe_div(a: U64, b: U64) -> U64 ensures result <= a { if b == 0 { 0 } else { a / b } }
                 fn main() -> U64 ensures result == 5 { safe_div(20, 0) + safe_div(20, 4) }",
                Value::U64(5),
            ),
            (
                "fn add1(x: U64) -> U64 requires x < 18446744073709551615 ensures result == x + 1 { x + 1 }
                 fn add2(y: U64) -> U64 requires y < 18446744073709551614 ensures result == y + 2 { let t = add1(y); add1(t) }
                 fn main() -> U64 ensures result == 42 { add2(40) }",
                Value::U64(42),
            ),
            (
                "fn big_lit(x: U64) -> U64 requires x + 1 < 18446744073709551616 ensures result == x + 1 && result < 18446744073709551616 { x + 1 }
                 fn main() -> U64 { big_lit(41) }",
                Value::U64(42),
            ),
            (
                "fn abs_diff(a: U64, b: U64) -> U64 ensures result <= a || result <= b { if a >= b { a - b } else { b - a } }
                 fn main() -> U64 { abs_diff(3, 10) + abs_diff(10, 3) }",
                Value::U64(14),
            ),
            (
                "fn sc(a: U64, b: U64) -> Bool { b != 0 && a / b > 0 }
                 fn neg(p: Bool) -> Bool ensures result == !p { !p }
                 fn main() -> Bool { neg(sc(10, 0)) && sc(10, 2) }",
                Value::Bool(true),
            ),
            (
                "fn rem_safe(a: U64, b: U64) -> U64 requires b >= 1 && b <= 10 ensures result < 10 { a % b }
                 fn main() -> U64 { rem_safe(17, 5) }",
                Value::U64(2),
            ),
            (
                "fn sub_rel(a: U64, b: U64) -> U64 requires b <= a ensures result == a - b && result <= a { a - b }
                 fn main() -> U64 { sub_rel(18446744073709551615, 18446744073709551610) }",
                Value::U64(5),
            ),
            (
                "fn clamped_inc(x: U64) -> U64 ensures result >= x { if x < 18446744073709551615 { x + 1 } else { x } }
                 fn main() -> U64 { clamped_inc(18446744073709551615) }",
                Value::U64(u64::MAX),
            ),
            (
                "fn pick(flag: Bool, a: U64, b: U64) -> U64 { if flag { a } else { b } }
                 fn main() -> U64 { pick(false, 1, 99) }",
                Value::U64(99),
            ),
            (
                "fn guarded_pre(a: U64, b: U64) -> U64 requires b != 0 && a / b <= 100 ensures result <= a { a / b }
                 fn main() -> U64 { guarded_pre(20, 4) }",
                Value::U64(5),
            ),
            (
                "fn answer() -> U64 ensures result == 42 { 42 }
                 fn main() -> U64 { answer() }",
                Value::U64(42),
            ),
        ];
        for (src, expected) in cases {
            let checked = check_source(src)
                .unwrap_or_else(|e| panic!("Lean rejected valid M1 program:\n{src}\nerr: {e}"));
            assert_eq!(checked.value(), *expected, "value mismatch for {src}");
            // Verify canonical IR artifact parses cleanly and matches recorded hash.
            let parsed_ir =
                niyam_core::IrProgram::parse_and_validate_artifact(checked.ir_artifact(), true)
                    .unwrap();
            assert_eq!(parsed_ir.sha256_hex(), checked.ir_hash());
            assert_eq!(
                niyam_eval::evaluate_ir_main_checked(&parsed_ir).unwrap(),
                *expected
            );
        }
        // Library mode (no main) passes independent Lean check!
        let lib = check_library_source(
            "fn safe_div(a: U64, b: U64) -> U64 ensures result <= a { if b == 0 { 0 } else { a / b } }
             fn add1(x: U64) -> U64 requires x < 18446744073709551615 ensures result == x + 1 { x + 1 }",
        )
        .unwrap();
        assert!(
            niyam_core::IrProgram::parse_and_validate_artifact(lib.ir_artifact(), false).is_ok()
        );

        // Forging `irProgram` without matching lowered body must be rejected by Lean (`irLowerProgram`).
        let (text, _) = prepare("fn main() -> U64 { 42 }").unwrap();
        let forged = text.replace("IrExpr.number 42", "IrExpr.number 43");
        assert_ne!(text, forged);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&forged, &lean).is_err());
    }

    /// Verify canonical LF normalization across mixed line endings and confirm
    /// strict proof generation produces identical LF text for CRLF and LF inputs.
    ///
    /// Topic: tests
    #[test]
    fn canonical_lf_proof_normalization() {
        assert_eq!(normalize_lf("a\r\nb\rc\nd"), "a\nb\nc\nd");
        let lf = "fn f(x: U64) -> U64 requires x <= 10 ensures result == x + 1 { x + 1 }\nfn main() -> U64 { f(4) }\n";
        let crlf = lf.replace('\n', "\r\n");
        let (proof_lf, val_lf) = prepare(lf).unwrap();
        let (proof_crlf, val_crlf) = prepare(&crlf).unwrap();
        assert_eq!(val_lf, val_crlf);
        assert_eq!(proof_lf, proof_crlf);
        assert!(!proof_lf.contains('\r'));
    }

    /// Verify `core_expr_model` returns the LF-normalized expression prefix of
    /// `Core.lean` closed with `end Niyam`, while `prepare` keeps full `MODEL`.
    ///
    /// Topic: tests
    #[test]
    fn core_expr_model_slices_cleanly_while_prepare_keeps_full_model() {
        let prefix = core_expr_model();
        assert!(!prefix.contains('\r'));
        assert!(!prefix.contains("-- Structural list helpers"));
        assert!(prefix.ends_with("end Niyam\n"));
        assert!(prefix.len() < normalize_lf(MODEL).len());
        let (full, _) = prepare("fn main() -> U64 { 42 }").unwrap();
        assert!(full.contains("-- Structural list helpers"));
    }

    /// Exercise universal helper verification and confirm mutating helper0_post
    /// is rejected by the pinned Lean checker.
    ///
    /// Topic: tests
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
            .join("\n");
        assert_ne!(text, changed);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&changed, &lean).is_err());
    }
    /// Verify `validate_lean_output_policy` accepts exact pinned `strict_reports`
    /// (including AI1 `TernaryKernel.lean` standard-axiom lines) while rejecting
    /// missing reports, altered or unlisted axioms, and `sorry`/`sorryAx` anywhere
    /// in stdout, stderr, or `strict_reports`.
    ///
    /// Topic: tests
    #[test]
    fn pinned_axiom_report_policy_accepts_exact_and_rejects_sorry() {
        let pinned = [
            AXIOM_REPORT,
            "'NiyamTernary.contribution_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "'NiyamTernary.dot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "'NiyamTernary.dot_append' depends on axioms: [propext]",
            "'NiyamTernary.pair_safe' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "'NiyamTernary.pair_correction' depends on axioms: [propext, Quot.sound]",
            "'NiyamTernary.corrected_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "'NiyamTernary.row_word_safe' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "'NiyamTernary.tiled_column' depends on axioms: [propext, Quot.sound]",
        ];
        let exact_stdout = format!("{}\n", pinned.join("\n"));
        assert!(validate_lean_output_policy(&exact_stdout, "", &pinned, &[]));

        // Missing one required pinned report must be rejected.
        let missing_one = format!("{}\n", pinned[..pinned.len() - 1].join("\n"));
        assert!(!validate_lean_output_policy(&missing_one, "", &pinned, &[]));

        // An unlisted axiom dependency alongside all pinned lines must be rejected.
        let with_extra =
            format!("{exact_stdout}'NiyamTernary.extra' depends on axioms: [propext]\n");
        assert!(!validate_lean_output_policy(&with_extra, "", &pinned, &[]));

        // Mutating any pinned theorem's axiom set (e.g. adding custom or compiler axioms) must fail.
        let mutated_axiom = exact_stdout.replace(
            "'NiyamTernary.dot_append' depends on axioms: [propext]",
            "'NiyamTernary.dot_append' depends on axioms: [propext, Lean.ofReduceBool]",
        );
        assert!(!validate_lean_output_policy(
            &mutated_axiom,
            "",
            &pinned,
            &[]
        ));

        // `sorryAx` must be rejected unconditionally even if listed inside `strict_reports`.
        let sorry_line = "'NiyamGenerated.program_ok' depends on axioms: [sorryAx]";
        assert!(!validate_lean_output_policy(
            &format!("{sorry_line}\n"),
            "",
            &[sorry_line],
            &[],
        ));
        assert!(!validate_lean_output_policy(
            &exact_stdout,
            "note: theorem depends on sorryAx\n",
            &pinned,
            &[],
        ));
        assert!(!validate_lean_output_policy(
            &format!("{exact_stdout}warning: declaration uses 'sorry'\n"),
            "",
            &pinned,
            &[],
        ));
        assert!(!validate_lean_output_policy(
            &exact_stdout,
            "Generated.lean:1:0: warning: declaration uses 'sorry'\n",
            &pinned,
            &[],
        ));
    }

    /// Verify that a missing Lean executable always fails closed.
    ///
    /// Topic: tests
    #[test]
    fn missing_checker_never_succeeds() {
        let (text, _) = prepare("fn main() -> U64 { 42 }").unwrap();
        assert!(check_text(&text, std::ffi::OsStr::new("/no/such/niyam-lean")).is_err());
    }

    /// Verify bounded subprocess execution enforces timeouts, kills hanging
    /// children, rejects oversized output, and drains large pipes without deadlock.
    ///
    /// Topic: tests
    #[test]
    fn bounded_subprocess_enforces_timeout_and_bounds() {
        let err_res = read_bounded(io::Cursor::new(vec![0u8; 9]), 8);
        assert!(
            err_res.is_err(),
            "read_bounded must reject oversized output"
        );
        assert_eq!(
            read_bounded(io::Cursor::new(vec![1u8; 8]), 8)
                .unwrap()
                .len(),
            8
        );

        #[cfg(windows)]
        let mut hang = {
            let mut c = Command::new("powershell");
            c.args(["-NoProfile", "-Command", "Start-Sleep -Seconds 5"]);
            c
        };
        #[cfg(not(windows))]
        let mut hang = {
            let mut c = Command::new("sh");
            c.args(["-c", "sleep 5"]);
            c
        };
        clean_environment(&mut hang);
        let timeout_err = run_command_bounded(&mut hang, Duration::from_millis(250)).unwrap_err();
        assert_eq!(timeout_err.code, "E_PROOF_TOOL");

        #[cfg(windows)]
        let mut large = {
            let mut c = Command::new("powershell");
            c.args([
                "-NoProfile",
                "-Command",
                "[Console]::Out.Write('a' * 131072)",
            ]);
            c
        };
        #[cfg(not(windows))]
        let mut large = {
            let mut c = Command::new("sh");
            c.args([
                "-c",
                "dd if=/dev/zero bs=1024 count=128 2>/dev/null | tr '\\0' a",
            ]);
            c
        };
        clean_environment(&mut large);
        let out = run_command_bounded(&mut large, Duration::from_secs(10)).unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout.len(), 131_072);
    }
    /// Verify executable `check_source` acceptance, rejection, contract arithmetic, and tamper detection under pinned Lean.
    ///
    /// Topic: tests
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
