//! Universal source proof and bounded stack lowering for one runtime U64 input.
use super::{MODEL, check_reports, env, err, runtime::Code, universal};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

/// Constructed only after the pinned kernel checks the universally quantified
/// source and stack-body theorems. Native lowering and adapters remain trusted.
pub struct CheckedInput {
    source: String,
    text: String,
    guards: Vec<Code>,
    body: Code,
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
fn body(
    e: &Expr,
    name: &str,
    depth: usize,
    fuel: &mut usize,
) -> Result<(Code, String), Diagnostic> {
    visit(fuel)?;
    match &e.kind {
        ExprKind::Number(n) => Ok((Code::Num(*n), format!("(.num {n})"))),
        ExprKind::Name(n) if n == name => Ok((Code::Load(depth), ".input".into())),
        ExprKind::Binary(op @ (Op::Add | Op::Sub | Op::Mul), a, b) => {
            let (a, ta) = body(a, name, depth, fuel)?;
            let (b, tb) = body(b, name, depth + 1, fuel)?;
            let opname = super::op_name(*op);
            Ok((
                seq(seq(a, b), Code::Binary(*op)),
                format!("(.binary .{opname} {ta} {tb})"),
            ))
        }
        _ => Err(err(
            "E_INPUT_SCOPE",
            "only U64 parameter and +, -, * expressions are supported",
        )),
    }
}
fn guards(e: &Expr, name: &str, out: &mut Vec<Code>, fuel: &mut usize) -> Result<(), Diagnostic> {
    visit(fuel)?;
    match &e.kind {
        ExprKind::Bool(true) => Ok(()),
        ExprKind::Binary(Op::And, a, b) => {
            guards(a, name, out, fuel)?;
            guards(b, name, out, fuel)
        }
        ExprKind::Binary(op @ (Op::Eq | Op::Lt | Op::Le | Op::Gt | Op::Ge), a, b) => {
            match (&a.kind, &b.kind) {
                (ExprKind::Name(n), ExprKind::Number(k)) if n == name => {
                    out.push(seq(seq(Code::Load(0), Code::Num(*k)), Code::Binary(*op)));
                    Ok(())
                }
                _ => Err(err("E_INPUT_SCOPE", "expected parameter/literal bound")),
            }
        }
        _ => Err(err("E_INPUT_SCOPE", "unsupported runtime precondition")),
    }
}
pub fn check_input(source: &str) -> Result<CheckedInput, Diagnostic> {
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
    if let Some(e) = &f.requires {
        guards(e, name, &mut pre, &mut fuel)?;
    }
    let (code, tree) = body(&f.body.result, name, 0, &mut fuel)?;
    let code_text = code.lean();
    let universal = universal::generate(f, 0)?;
    let stack_model = include_str!("../../../proofs/Runtime.lean");
    let input_model = include_str!("../../../proofs/Input.lean");
    let text = format!(
        r#"{MODEL}
{stack_model}
{input_model}
namespace NiyamInputGenerated
open Niyam
set_option maxRecDepth 1024
set_option maxHeartbeats 200000
{universal}
def inputTree : NiyamInput.Tree := {tree}
def inputCode : NiyamRuntime.Code := {code_text}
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
"#
    );
    if text.len() > 262_144 {
        return Err(err("E_LIMIT", "generated input proof exceeds size limit"));
    }
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &text,
        &lean,
        &[
            "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
            "'NiyamInputGenerated.input_ok' does not depend on any axioms",
            "'NiyamInput.input_slot' does not depend on any axioms",
            "'NiyamInput.binary_eval' does not depend on any axioms",
            "'NiyamInput.compile_correct' does not depend on any axioms",
        ],
    )?;
    Ok(CheckedInput {
        source: source.to_owned(),
        text,
        guards: pre,
        body: code,
    })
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
pub fn check_optimized_input(source: &str) -> Result<CheckedOptimizedInput, Diagnostic> {
    let input = check_input(source)?;
    let text = format!(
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
    );
    if text.len() > 524_288 {
        return Err(err(
            "E_LIMIT",
            "generated optimization proof exceeds size limit",
        ));
    }
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &text,
        &lean,
        &[
            "'NiyamInputGenerated.helper0_ok' does not depend on any axioms",
            "'NiyamInputGenerated.input_ok' does not depend on any axioms",
            "'NiyamInputOptimize.word_agrees' does not depend on any axioms",
            "'NiyamInputOptimize.nat_slot' does not depend on any axioms",
            "'NiyamInputOptimize.unchecked_binary' does not depend on any axioms",
            "'NiyamInputOptimize.unchecked_correct' does not depend on any axioms",
            "'NiyamInputOptimizationGenerated.optimized_ok' does not depend on any axioms",
        ],
    )?;
    Ok(CheckedOptimizedInput { input, text })
}
