//! M8.5: exact source-bound two-local stack frame with instruction model.
use super::{AXIOM_REPORT, check_reports, check_text, env, err, normalize_lf};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

const MODEL: &str = include_str!("../../../proofs/StackMachine.lean");
const DECIDE: &str = "(of_decide_eq_true rfl)";
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackSlot {
    First,
    Second,
}
impl StackSlot {
    pub fn offset(self) -> u8 {
        match self {
            Self::First => 0,
            Self::Second => 8,
        }
    }
    fn lean(self) -> &'static str {
        match self {
            Self::First => ".first",
            Self::Second => ".second",
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct StackPlan {
    pub limit: u64,
    pub increment: u64,
    pub pivot: u64,
    pub guard: StackSlot,
    pub then_slot: StackSlot,
    pub else_slot: StackSlot,
}
pub struct CheckedStack {
    source: String,
    text: String,
    plan: StackPlan,
}
impl CheckedStack {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn plan(&self) -> StackPlan {
        self.plan
    }
    /// Bind emitted stack-machine core bytes to the checked plan in canonical
    /// LF form so certificates match across Windows and Unix checkouts.
    ///
    /// Topic: stack-machine certificate generation
    pub fn certify(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        if bytes.len() > 64 {
            return Err(scope());
        }
        let list = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let StackPlan {
            limit,
            increment: k,
            pivot: p,
            guard,
            then_slot,
            else_slot,
        } = self.plan;
        let (g, t, e) = (guard.lean(), then_slot.lean(), else_slot.lean());
        let text = normalize_lf(&format!(
            r#"{}
namespace NiyamGenerated
open NiyamStackMachine
def stackBytes : List Nat := [{list}]
theorem exact_stack_decode : decodeAll stackBytes.length 0 stackBytes = some (code {k} {p} {g} {t} {e}) := rfl
theorem stack_machine_ok (n base : Nat) (hn : n ≤ {limit})
    (ha : base%8=0) (hw : base+16<wordLimit) :
    ∃ ops out, decodeAll stackBytes.length 0 stackBytes = some ops ∧
      SafeReach ops (closed 0 n (base+16) false) out ∧
      out.rax = result n {k} {p} {g} {t} {e} ∧ out.rsp=base+16 ∧
      out.frame=none ∧ step ops out=none := by
  exact bytes_ok stackBytes n {k} {p} base {g} {t} {e} exact_stack_decode
    {DECIDE} {DECIDE} ha hw (Nat.lt_of_le_of_lt (Nat.add_le_add_right hn {k}) {DECIDE})
#print axioms exact_stack_decode
#print axioms stack_machine_ok
end NiyamGenerated
"#,
            self.text
        ));
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        check_reports(
            &text,
            &lean,
            &[
                AXIOM_REPORT,
                "'NiyamGenerated.exact_stack_decode' does not depend on any axioms",
                "'NiyamGenerated.stack_machine_ok' does not depend on any axioms",
            ],
        )?;
        Ok(text)
    }
}
fn scope() -> Diagnostic {
    err(
        "E_STACK_SCOPE",
        "expected unary U64 main, two distinct locals (input and first local plus literal), then if local < literal returning either local",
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
    matches!(&e.kind,ExprKind::Name(s) if s==n)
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
fn side(e: &Expr, a: &str, b: &str) -> Result<StackSlot, Diagnostic> {
    if named(e, a) {
        Ok(StackSlot::First)
    } else if named(e, b) {
        Ok(StackSlot::Second)
    } else {
        Err(scope())
    }
}
/// Validate the restricted `main(n: U64)` signature and precondition/postcondition
/// bounds for `prepare`.
///
/// Topic: stack-machine certificate generation
fn parse_stack_header(f: &niyam_syntax::Function) -> Result<(&str, u64, u64), Diagnostic> {
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(scope());
    };
    if f.name != "main" || f.result != Type::U64 {
        return Err(scope());
    }
    let limit = binary(f.requires.as_ref().ok_or_else(scope)?, Op::Le, param)?;
    let post = binary(f.ensures.as_ref().ok_or_else(scope)?, Op::Le, "result")?;
    Ok((param.as_str(), limit, post))
}

/// Validate the two stack-slot bindings and return their names plus the
/// increment literal; called by `prepare`.
///
/// Topic: stack-machine certificate generation
fn parse_stack_bindings<'a>(
    f: &'a niyam_syntax::Function,
    param: &str,
) -> Result<(&'a str, &'a str, u64), Diagnostic> {
    let [(a, _, x), (b, _, y)] = f.body.bindings.as_slice() else {
        return Err(scope());
    };
    if a == b || a == param || b == param || a == "result" || b == "result" || !named(x, param) {
        return Err(scope());
    }
    let k = binary(y, Op::Add, a)?;
    Ok((a.as_str(), b.as_str(), k))
}

/// Validate the trailing conditional branch over the two stack locals and
/// return its pivot and slot selectors; called by `prepare`.
///
/// Topic: stack-machine certificate generation
fn parse_stack_branch(
    result: &Expr,
    a: &str,
    b: &str,
) -> Result<(u64, StackSlot, StackSlot, StackSlot), Diagnostic> {
    let ExprKind::If(cond, yes, no) = &result.kind else {
        return Err(scope());
    };
    let ExprKind::Binary(Op::Lt, g, p) = &cond.kind else {
        return Err(scope());
    };
    if !yes.bindings.is_empty() || !no.bindings.is_empty() {
        return Err(scope());
    }
    let pivot = num(p)?;
    let guard = side(g, a, b)?;
    let then_slot = side(&yes.result, a, b)?;
    let else_slot = side(&no.result, a, b)?;
    Ok((pivot, guard, then_slot, else_slot))
}

/// Validate a bounded stack-machine local program and assemble its canonical LF
/// Lean proof obligation text.
///
/// Topic: stack-machine certificate generation
fn prepare(source: &str) -> Result<CheckedStack, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope());
    };
    let (param, limit, post) = parse_stack_header(f)?;
    let (a, b, k) = parse_stack_bindings(f, param)?;
    let (pivot, guard, then_slot, else_slot) = parse_stack_branch(&f.body.result, a, b)?;
    if k >= 2147483648 || pivot >= 2147483648 {
        return Err(err(
            "E_STACK_IMMEDIATE",
            "add/pivot must fit positive signed 32-bit immediate encoding",
        ));
    }
    let max = limit
        .checked_add(k)
        .ok_or_else(|| err("E_STACK_ARITH", "local addition may overflow"))?;
    if post < max {
        return Err(err(
            "E_STACK_POST",
            "result bound not implied by both possible local values",
        ));
    }
    let (g, t, e) = (guard.lean(), then_slot.lean(), else_slot.lean());
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamStackMachine
theorem program_ok (n : Nat) (hn : n ≤ {limit}) :
    n+{k}<wordLimit ∧ result n {k} {pivot} {g} {t} {e} ≤ {post} := by
  have h := Nat.add_le_add_right hn {k}
  exact ⟨Nat.lt_of_le_of_lt h {DECIDE}, Nat.le_trans (result_bound n {k} {pivot} {g} {t} {e}) (Nat.le_trans h {DECIDE})⟩
#print axioms program_ok
end NiyamGenerated
"#
    ));
    Ok(CheckedStack {
        source: source.to_owned(),
        text,
        plan: StackPlan {
            limit,
            increment: k,
            pivot,
            guard,
            then_slot,
            else_slot,
        },
    })
}
pub fn check_stack(source: &str) -> Result<CheckedStack, Diagnostic> {
    let p = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&p.text, &lean)?;
    Ok(p)
}
#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/stack_locals.nym");
    const WIDE: &str = include_str!("../../../examples/stack_word_boundary.nym");
    #[test]
    fn admission_and_word_bounds() {
        assert!(prepare(GOOD).is_ok());
        assert!(prepare(WIDE).is_ok());
        for bad in [
            GOOD.replace("let raised = saved + 3", "let raised = unknown + 3"),
            GOOD.replace("let raised = saved + 3", "let saved = saved + 3"),
            GOOD.replace("{ raised }", "{ unknown }"),
            GOOD.replace("10000003", "10000002"),
            GOOD.replace("saved + 3", "saved + 2147483648"),
            WIDE.replace("18446744073709551614", "18446744073709551615"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn machine_proof_rejects_forged_bytes() {
        let p = check_stack(GOOD).unwrap();
        assert!(check_stack(WIDE).is_ok());
        let bytes = [
            72, 131, 236, 16, 72, 137, 68, 36, 0, 72, 5, 3, 0, 0, 0, 72, 137, 68, 36, 8, 72, 139,
            68, 36, 0, 72, 61, 50, 0, 0, 0, 115, 7, 72, 139, 68, 36, 8, 235, 5, 72, 139, 68, 36, 0,
            72, 131, 196, 16,
        ];
        assert!(p.certify(&bytes).is_ok());
        for i in [3, 8, 19, 24, 32, 37, 39, 48] {
            let mut changed = bytes;
            changed[i] ^= 1;
            assert!(p.certify(&changed).is_err(), "changed byte {i}");
        }
    }
}
