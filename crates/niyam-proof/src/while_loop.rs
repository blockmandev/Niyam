//! Restricted source-bound termination proof and independent loop-core decoder.
use super::{AXIOM_REPORT, check_reports, check_text, env, err, normalize_lf};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

const MODEL: &str = include_str!("../../../proofs/WhileLoop.lean");
const MACHINE: &str = include_str!("../../../proofs/WhileMachine.lean");
const DECIDE: &str = "(of_decide_eq_true rfl)";
const MAX_WORK: u64 = 10_000_000;

pub struct CheckedWhile {
    source: String,
    text: String,
    limit: u64,
    stride: u64,
    batch: u64,
}
impl CheckedWhile {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn limit(&self) -> u64 {
        self.limit
    }
    pub fn stride(&self) -> u64 {
        self.stride
    }
    pub fn batch(&self) -> u64 {
        self.batch
    }
    /// Bind actual emitted loop-core bytes to the decoded checked plan using
    /// canonical LF text so certificates match across Windows and Unix.
    ///
    /// Topic: while-loop certificate generation
    fn core_text(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        if bytes.len() > 64 {
            return Err(scope());
        }
        let list = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let k = self.stride;
        let b = self.batch;
        let limit = self.limit;
        let text = normalize_lf(&format!(
            r#"{}
namespace NiyamGenerated
open NiyamWhileLoop
def coreBytes : List Nat := [{list}]
theorem exact_decode : decode coreBytes = some ({k},{b}) := rfl
theorem native_core_ok (n : Nat) (hn : n ≤ {limit}) :
    ∃ c, decodedRun coreBytes n n = some (0,c) ∧ c ≤ n := by
  exact decoded_terminates coreBytes {k} {} n n exact_decode {DECIDE}
    (Nat.lt_of_le_of_lt hn {DECIDE}) (Nat.le_refl n)
#print axioms exact_decode
#print axioms native_core_ok
end NiyamGenerated
"#,
            self.text,
            b - 1
        ));
        Ok(text)
    }
    pub fn certify_core(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        let text = self.core_text(bytes)?;
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        check_reports(
            &text,
            &lean,
            &[
                AXIOM_REPORT,
                "'NiyamGenerated.exact_decode' does not depend on any axioms",
                "'NiyamGenerated.native_core_ok' does not depend on any axioms",
            ],
        )?;
        Ok(text)
    }
    /// Stronger M8.4 certificate: independent instruction decoding and
    /// finite instruction-step correspondence in canonical LF form. The
    /// existing M8.3 profile retains its original certificate and manifest.
    ///
    /// Topic: while-loop certificate generation
    pub fn certify_machine(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        let core = self.core_text(bytes)?;
        let k = self.stride;
        let b = self.batch - 1;
        let limit = self.limit;
        let text = normalize_lf(&format!(
            r#"{core}
{MACHINE}
namespace NiyamGenerated
open NiyamWhileLoop NiyamWhileMachine
theorem exact_machine_decode : decodeAll coreBytes.length 0 coreBytes = some (code {k} {b}) := rfl
theorem machine_program_ok (n : Nat) (hn : n ≤ {limit}) (r : Reg) (ha : r.a=n) :
    ∃ p c out, decodeAll coreBytes.length 0 coreBytes = some p ∧
      run {k} ({b}+1) n n = some (0,c) ∧
      Reach p ⟨0,r⟩ ⟨haltPC (nested {b}),out⟩ ∧
      out.a = c ∧ out.sp = r.sp ∧ c ≤ n ∧
      stepMachine p ⟨haltPC (nested {b}),out⟩ = none := by
  exact bytes_machine_ok coreBytes {k} {b} n r exact_machine_decode {DECIDE}
    {DECIDE} {DECIDE} (Nat.lt_of_le_of_lt hn {DECIDE}) ha
#print axioms exact_machine_decode
#print axioms machine_program_ok
end NiyamGenerated
"#
        ));
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        check_reports(
            &text,
            &lean,
            &[
                AXIOM_REPORT,
                "'NiyamGenerated.exact_decode' does not depend on any axioms",
                "'NiyamGenerated.native_core_ok' does not depend on any axioms",
                "'NiyamGenerated.exact_machine_decode' does not depend on any axioms",
                "'NiyamGenerated.machine_program_ok' does not depend on any axioms",
            ],
        )?;
        Ok(text)
    }
}
fn scope() -> Diagnostic {
    err(
        "E_WHILE_SCOPE",
        "expected while_verified(n, state > 0, state, descending transition, iterations)",
    )
}
fn num(e: &Expr) -> Result<u64, Diagnostic> {
    if let ExprKind::Number(n) = e.kind {
        Ok(n)
    } else {
        Err(scope())
    }
}
fn named(e: &Expr, n: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(s) if s==n)
}
fn binary(e: &Expr, op: Op, name: &str) -> Result<u64, Diagnostic> {
    if let ExprKind::Binary(o, a, b) = &e.kind
        && *o == op
        && named(a, name)
    {
        return num(b);
    }
    Err(scope())
}
fn transition(e: &Expr) -> Result<u64, Diagnostic> {
    if let Ok(1) = binary(e, Op::Sub, "state") {
        return Ok(1);
    }
    let ExprKind::If(guard, a, b) = &e.kind else {
        return Err(err(
            "E_WHILE_MEASURE",
            "transition must strictly decrease the natural state without borrowing",
        ));
    };
    let k = binary(guard, Op::Lt, "state")?;
    if !a.bindings.is_empty()
        || !b.bindings.is_empty()
        || k == 0
        || k > 10_000_000
        || num(&a.result)? != 0
        || binary(&b.result, Op::Sub, "state")? != k
    {
        return Err(err(
            "E_WHILE_MEASURE",
            "expected positive guarded saturating subtraction",
        ));
    }
    Ok(k)
}
/// Validate the restricted `main(n: U64)` signature, reserved parameter names,
/// and input/postcondition bounds for `prepare`.
///
/// Topic: while-loop certificate generation
fn parse_while_header(f: &niyam_syntax::Function) -> Result<(&str, u64, u64), Diagnostic> {
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(scope());
    };
    if f.name != "main"
        || f.result != Type::U64
        || ["state", "inner", "iterations"].contains(&param.as_str())
        || !f.body.bindings.is_empty()
    {
        return Err(scope());
    }
    let limit = binary(f.requires.as_ref().ok_or_else(scope)?, Op::Le, param)?;
    let post = binary(f.ensures.as_ref().ok_or_else(scope)?, Op::Le, "result")?;
    if post < limit {
        return Err(err(
            "E_WHILE_POST",
            "iteration result bound must cover the admitted input range",
        ));
    }
    Ok((param.as_str(), limit, post))
}

/// Validate either a nested `while_countdown` body or a single-step transition
/// and return `(batch, stride)`; called by `prepare`.
///
/// Topic: while-loop certificate generation
fn parse_while_body(body: &Expr) -> Result<(u64, u64), Diagnostic> {
    let ExprKind::Call(name, args) = &body.kind else {
        return Ok((1, transition(body)?));
    };
    let [count, guard, measure, update, action] = args.as_slice() else {
        return Err(scope());
    };
    let batch = num(count)?;
    if name != "while_countdown"
        || !(2..=1000).contains(&batch)
        || binary(guard, Op::Gt, "inner")? != 0
        || !named(measure, "inner")
        || binary(update, Op::Sub, "inner")? != 1
    {
        return Err(err(
            "E_WHILE_MEASURE",
            "nested countdown requires positive literal 2..1000 and unit decrease",
        ));
    }
    if !matches!(action.kind, ExprKind::If(..)) {
        return Err(err(
            "E_WHILE_MEASURE",
            "nested action must saturate even after state reaches zero",
        ));
    }
    Ok((batch, transition(action)?))
}

/// Parse and validate a restricted while-loop source program and assemble its
/// canonical LF Lean termination proof text.
///
/// Topic: while-loop certificate generation
fn prepare(source: &str) -> Result<CheckedWhile, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope());
    };
    let (param, limit, post) = parse_while_header(f)?;
    let ExprKind::Call(name, args) = &f.body.result.kind else {
        return Err(scope());
    };
    let [seed, guard, measure, body, output] = args.as_slice() else {
        return Err(scope());
    };
    if name != "while_verified"
        || !named(seed, param)
        || binary(guard, Op::Gt, "state")? != 0
        || !named(measure, "state")
        || !named(output, "iterations")
    {
        return Err(scope());
    }
    let (batch, stride) = parse_while_body(body)?;
    if limit > MAX_WORK || limit.checked_mul(batch).is_none_or(|w| w > MAX_WORK) {
        return Err(err(
            "E_WHILE_LIMIT",
            "maximum conservative work exceeds 10000000 transitions",
        ));
    }
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamWhileLoop
theorem program_ok (n : Nat) (hn : n ≤ {limit}) :
    ∃ c, run {stride} {batch} n n = some (0,c) ∧ c ≤ n ∧ c ≤ {post} := by
  obtain ⟨c,h,hc⟩ := terminates {stride} {} n n {DECIDE}
    (Nat.lt_of_le_of_lt hn {DECIDE}) (Nat.le_refl n)
  exact ⟨c,h,hc,Nat.le_trans hc (Nat.le_trans hn {DECIDE})⟩
#print axioms program_ok
end NiyamGenerated
"#,
        batch - 1
    ));
    Ok(CheckedWhile {
        source: source.to_owned(),
        text,
        limit,
        stride,
        batch,
    })
}
pub fn check_while(source: &str) -> Result<CheckedWhile, Diagnostic> {
    let p = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&p.text, &lean)?;
    Ok(p)
}
#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/while_loop.nym");
    const NESTED: &str = include_str!("../../../examples/while_loop_nested.nym");
    /// Validate restricted while-loop admission and reject non-decreasing or
    /// unsafe mutations identically for both LF and CRLF fixture inputs.
    ///
    /// Topic: tests
    #[test]
    fn rejects_non_decreasing_and_unsafe() {
        let good_lf = normalize_lf(GOOD);
        let good_crlf = good_lf.replace('\n', "\r\n");
        let nested_lf = normalize_lf(NESTED);
        let nested_crlf = nested_lf.replace('\n', "\r\n");
        let checked_lf = prepare(&good_lf).unwrap();
        let checked_crlf = prepare(&good_crlf).unwrap();
        assert_eq!(checked_lf.text, checked_crlf.text);
        assert!(!checked_lf.text.contains('\r'));
        let checked_nested_lf = prepare(&nested_lf).unwrap();
        let checked_nested_crlf = prepare(&nested_crlf).unwrap();
        assert_eq!(checked_nested_lf.text, checked_nested_crlf.text);
        assert!(!checked_nested_lf.text.contains('\r'));
        let core = [
            69, 49, 201, 72, 133, 192, 116, 23, 73, 255, 193, 72, 61, 3, 0, 0, 0, 114, 8, 72, 45,
            3, 0, 0, 0, 235, 2, 49, 192, 235, 228, 76, 137, 200,
        ];
        let core_lf = checked_lf.core_text(&core).unwrap();
        let core_crlf = checked_crlf.core_text(&core).unwrap();
        assert_eq!(core_lf, core_crlf);
        assert!(!core_lf.contains('\r'));
        for bad in [
            good_lf.replace("state - 3", "state + 3"),
            good_lf.replace("state < 3", "state < 0"),
            good_lf.replace("state - 3", "state - 4"),
            good_lf.replace("state > 0", "state > 1"),
            good_lf.replace("state,\n", "n,\n"),
            good_crlf.replace("state,\r\n", "n,\r\n"),
            good_lf.replace("result <= 10000000", "result <= 9"),
            nested_lf.replace("inner - 1", "inner + 1"),
            nested_lf.replace("if state < 3 { 0 } else { state - 3 }", "state - 1"),
            nested_lf.replace("2500000", "10000000"),
            nested_crlf.replace("2500000", "10000000"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn proof_and_wrong_witness() {
        let p = check_while(GOOD).unwrap();
        assert!(check_while(NESTED).is_ok());
        let core = [
            69, 49, 201, 72, 133, 192, 116, 23, 73, 255, 193, 72, 61, 3, 0, 0, 0, 114, 8, 72, 45,
            3, 0, 0, 0, 235, 2, 49, 192, 235, 228, 76, 137, 200,
        ];
        assert!(p.certify_core(&core).is_ok());
        for pos in [2, 7, 13, 18, 21, 30, 33] {
            let mut changed = core;
            changed[pos] ^= 1;
            assert!(p.certify_core(&changed).is_err(), "mutated byte {pos}");
        }
        let bad = p.text.replace("some (0,c)", "some (1,c)");
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&bad, &lean).is_err());
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn machine_program_and_forged_instruction_witness() {
        let proof = check_while(GOOD).unwrap();
        let core = [
            69, 49, 201, 72, 133, 192, 116, 23, 73, 255, 193, 72, 61, 3, 0, 0, 0, 114, 8, 72, 45,
            3, 0, 0, 0, 235, 2, 49, 192, 235, 228, 76, 137, 200,
        ];
        let certified = proof.certify_machine(&core).unwrap();
        let forged = certified.replace("= some (code 3 0) := rfl", "= some (code 4 0) := rfl");
        assert_ne!(forged, certified);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(
            check_reports(
                &forged,
                &lean,
                &[
                    AXIOM_REPORT,
                    "'NiyamGenerated.machine_program_ok' does not depend on any axioms"
                ]
            )
            .is_err()
        );
        let mut changed = core;
        changed[30] ^= 1;
        assert!(proof.certify_machine(&changed).is_err());
    }
}
