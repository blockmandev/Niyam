//! M8.2 two-state simultaneous updates with conservation as a relational
//! invariant. Rust proposes branch witnesses, Lean checks the exact plan.
use super::{check_text, env, err, normalize_lf};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

const MODEL: &str = include_str!("../../../proofs/PairLoop.lean");
const MAX_ITERATIONS: u64 = 10_000_000;
const DECIDE: &str = "(of_decide_eq_true rfl)";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairSide {
    Left,
    Right,
}
impl PairSide {
    fn lean(self) -> &'static str {
        match self {
            Self::Left => ".left",
            Self::Right => ".right",
        }
    }
    fn variable(self) -> &'static str {
        match self {
            Self::Left => "x",
            Self::Right => "y",
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairAction {
    Hold,
    Swap,
    MoveLR(u64),
    MoveRL(u64),
    Reset(u64, u64),
}
impl PairAction {
    fn lean(self) -> String {
        match self {
            Self::Hold => ".hold".into(),
            Self::Swap => ".swap".into(),
            Self::MoveLR(k) => format!("(.moveLR {k})"),
            Self::MoveRL(k) => format!("(.moveRL {k})"),
            Self::Reset(a, b) => format!("(.reset {a} {b})"),
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairStep {
    Plain(PairAction),
    Choose(PairSide, u64, PairAction, PairAction),
}
impl PairStep {
    fn lean(self) -> String {
        match self {
            Self::Plain(a) => format!("(.plain {})", a.lean()),
            Self::Choose(s, p, a, b) => {
                format!("(.choose {} {p} {} {})", s.lean(), a.lean(), b.lean())
            }
        }
    }
}
pub struct CheckedPairLoop {
    source: String,
    text: String,
    count_limit: u64,
    seed: (u64, u64),
    step: PairStep,
    projection: PairSide,
}
impl CheckedPairLoop {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn text(&self) -> &str {
        &self.text
    }
    pub fn count_limit(&self) -> u64 {
        self.count_limit
    }
    pub fn seed(&self) -> (u64, u64) {
        self.seed
    }
    pub fn step(&self) -> PairStep {
        self.step
    }
    pub fn projection(&self) -> PairSide {
        self.projection
    }
}
fn scope() -> Diagnostic {
    err(
        "E_PAIR_LOOP_SCOPE",
        "expected repeat_pair(n, initial_left, initial_right, left + right == total, pair transition, left or right)",
    )
}
fn invariant(message: &str) -> Diagnostic {
    err("E_PAIR_LOOP_INVARIANT", message)
}
fn num(e: &Expr) -> Result<u64, Diagnostic> {
    match e.kind {
        ExprKind::Number(n) => Ok(n),
        _ => Err(scope()),
    }
}
fn named(e: &Expr, n: &str) -> bool {
    matches!(&e.kind,ExprKind::Name(s) if s==n)
}
fn side(e: &Expr) -> Result<PairSide, Diagnostic> {
    if named(e, "left") {
        Ok(PairSide::Left)
    } else if named(e, "right") {
        Ok(PairSide::Right)
    } else {
        Err(scope())
    }
}
fn offset(e: &Expr, op: Op, name: &str) -> Option<u64> {
    if let ExprKind::Binary(o, a, b) = &e.kind
        && *o == op
        && named(a, name)
    {
        return num(b).ok();
    }
    None
}
fn action(e: &Expr) -> Result<PairAction, Diagnostic> {
    let ExprKind::Call(name, args) = &e.kind else {
        return Err(scope());
    };
    let [a, b] = args.as_slice() else {
        return Err(scope());
    };
    if name != "pair" {
        return Err(scope());
    }
    if named(a, "left") && named(b, "right") {
        return Ok(PairAction::Hold);
    }
    if named(a, "right") && named(b, "left") {
        return Ok(PairAction::Swap);
    }
    if let (Ok(a), Ok(b)) = (num(a), num(b)) {
        return Ok(PairAction::Reset(a, b));
    }
    if let (Some(k), Some(m)) = (offset(a, Op::Sub, "left"), offset(b, Op::Add, "right")) {
        if k == m {
            return Ok(PairAction::MoveLR(k));
        }
        return Err(invariant("transfer must subtract and add the same amount"));
    }
    if let (Some(k), Some(m)) = (offset(a, Op::Add, "left"), offset(b, Op::Sub, "right")) {
        if k == m {
            return Ok(PairAction::MoveRL(k));
        }
        return Err(invariant("transfer must subtract and add the same amount"));
    }
    Err(scope())
}
fn step(e: &Expr) -> Result<PairStep, Diagnostic> {
    if let ExprKind::If(c, a, b) = &e.kind {
        let ExprKind::Binary(Op::Lt, v, p) = &c.kind else {
            return Err(scope());
        };
        if !a.bindings.is_empty() || !b.bindings.is_empty() {
            return Err(scope());
        }
        Ok(PairStep::Choose(
            side(v)?,
            num(p)?,
            action(&a.result)?,
            action(&b.result)?,
        ))
    } else {
        Ok(PairStep::Plain(action(e)?))
    }
}
// The selected guard refines the donor bound directly or through x+y=total.
fn action_witness(
    a: PairAction,
    total: u64,
    guard: Option<(PairSide, u64, bool)>,
) -> Result<String, Diagnostic> {
    let (donor, k) = match a {
        PairAction::Hold | PairAction::Swap => return Ok("True.intro".into()),
        PairAction::Reset(a, b) => {
            if a.checked_add(b) != Some(total) {
                return Err(invariant("reset does not preserve conservation"));
            }
            return Ok(DECIDE.into());
        }
        PairAction::MoveLR(k) => (PairSide::Left, k),
        PairAction::MoveRL(k) => (PairSide::Right, k),
    };
    let v = donor.variable();
    if k == 0 {
        return Ok(format!("Nat.zero_le {v}"));
    }
    if let Some((s, p, then_branch)) = guard {
        if !then_branch && s == donor && k <= p {
            return Ok(format!("Nat.le_trans {DECIDE} g"));
        }
        if then_branch && s != donor && k.checked_add(p - 1).is_some_and(|n| n <= total) {
            let h = if donor == PairSide::Left {
                "h"
            } else {
                "((Nat.add_comm y x).trans h)"
            };
            let other = s.variable();
            return Ok(format!(
                "complement_ge {v} {other} {k} {} {total} {h} (Nat.le_of_lt_succ g) {DECIDE}",
                p - 1
            ));
        }
    }
    Err(invariant(
        "cannot prove donor has sufficient balance on every admitted state of this branch",
    ))
}
fn preservation(s: PairStep, total: u64) -> Result<String, Diagnostic> {
    match s {
        PairStep::Plain(a) => Ok(format!(
            "preserves_plain (fun x y h => {})",
            action_witness(a, total, None)?
        )),
        PairStep::Choose(side, p, a, b) => {
            if p == 0 || p > total {
                return Err(invariant(
                    "pivot must split conservation interval into two nonempty branches",
                ));
            }
            let a = action_witness(a, total, Some((side, p, true)))?;
            let b = action_witness(b, total, Some((side, p, false)))?;
            Ok(format!(
                "preserves_choose (fun x y h g => {a}) (fun x y h g => {b})"
            ))
        }
    }
}
/// Validate the restricted `main(n: U64)` signature and iteration limit
/// precondition for `prepare`.
///
/// Topic: pair-loop certificate generation
fn parse_pair_header(f: &niyam_syntax::Function) -> Result<(&str, u64), Diagnostic> {
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(scope());
    };
    if f.name != "main"
        || f.result != Type::U64
        || param == "left"
        || param == "right"
        || !f.body.bindings.is_empty()
    {
        return Err(scope());
    }
    let Some(Expr {
        kind: ExprKind::Binary(Op::Le, n, max),
        ..
    }) = &f.requires
    else {
        return Err(scope());
    };
    if !named(n, param) {
        return Err(scope());
    }
    let count_limit = num(max)?;
    if count_limit > MAX_ITERATIONS {
        return Err(err("E_PAIR_LOOP_LIMIT", "iteration limit exceeds 10000000"));
    }
    Ok((param.as_str(), count_limit))
}

/// Validate the `left + right == total` conservation invariant against the
/// initial seed and the declared `result <= bound` postcondition; called by `prepare`.
///
/// Topic: pair-loop certificate generation
fn parse_conservation(
    inv: &Expr,
    ensures: Option<&Expr>,
    seed: (u64, u64),
) -> Result<(u64, u64), Diagnostic> {
    let ExprKind::Binary(Op::Eq, ab, total) = &inv.kind else {
        return Err(scope());
    };
    let ExprKind::Binary(Op::Add, a, b) = &ab.kind else {
        return Err(scope());
    };
    if !named(a, "left") || !named(b, "right") {
        return Err(scope());
    }
    let total = num(total)?;
    if seed.0.checked_add(seed.1) != Some(total) {
        return Err(invariant("initial state does not satisfy conservation"));
    }
    let Some(Expr {
        kind: ExprKind::Binary(Op::Le, r, bound),
        ..
    }) = ensures
    else {
        return Err(scope());
    };
    if !named(r, "result") {
        return Err(scope());
    }
    let post_bound = num(bound)?;
    if post_bound < total {
        return Err(invariant("result bound not implied by conservation"));
    }
    Ok((total, post_bound))
}

/// Validate a pair-conservation loop program and assemble its canonical LF
/// Lean preservation and bounded-execution proof text.
///
/// Topic: pair-loop certificate generation
fn prepare(source: &str) -> Result<CheckedPairLoop, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope());
    };
    let (param, count_limit) = parse_pair_header(f)?;
    let ExprKind::Call(name, args) = &f.body.result.kind else {
        return Err(scope());
    };
    let [n, a, b, inv, body, projection] = args.as_slice() else {
        return Err(scope());
    };
    if name != "repeat_pair" || !named(n, param) {
        return Err(scope());
    }
    let seed = (num(a)?, num(b)?);
    let (total, post_bound) = parse_conservation(inv, f.ensures.as_ref(), seed)?;
    let projection = side(projection)?;
    let step = step(body)?;
    let proof = preservation(step, total)?;
    let body = step.lean();
    let proj = projection.lean();
    let (a, b) = seed;
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamPairLoop
def body : Step := {body}
def output : Side := {proj}
theorem preservation : Preserves body {total} := {proof}
theorem program_ok (n : Nat) (hn : n ≤ {count_limit}) :
    (source body n ({a},{b})).1 + (source body n ({a},{b})).2 = {total} ∧
    run body n ({a},{b}) = some (source body n ({a},{b}),n) ∧
    value output (source body n ({a},{b})).1 (source body n ({a},{b})).2 ≤ {post_bound} ∧ n ≤ {count_limit} := by
  have h := loop_ok preservation {DECIDE} n ({a},{b}) {DECIDE}
  exact ⟨h.1,h.2,Nat.le_trans (projection_bound output _ _ {total} h.1) {DECIDE},hn⟩
#print axioms preservation
#print axioms program_ok
end NiyamGenerated
"#
    ));
    Ok(CheckedPairLoop {
        source: source.to_owned(),
        text,
        count_limit,
        seed,
        step,
        projection,
    })
}
pub fn check_pair_loop(source: &str) -> Result<CheckedPairLoop, Diagnostic> {
    let p = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&p.text, &lean)?;
    Ok(p)
}

#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/pair_loop.nym");
    #[test]
    fn conservation_admission() {
        assert!(prepare(GOOD).is_ok());
        for bad in [
            GOOD.replace("20, 80", "21, 80"),
            GOOD.replace("right - 3", "right - 4"),
            GOOD.replace("left + 3, right - 3", "left + 60, right - 60"),
            GOOD.replace("left - 7, right + 7", "left - 51, right + 51"),
            GOOD.replace("n <= 10000000", "n <= 10000001"),
            GOOD.replace("result <= 100", "result <= 99"),
            GOOD.replace("left < 50", "left < 0"),
            GOOD.replace("left + 3, right - 3", "40, 61"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn pair_proof_and_false_witness() {
        let p = check_pair_loop(GOOD).unwrap();
        let bad = p.text.replace(").2 = 100 ∧", ").2 = 99 ∧");
        assert_ne!(bad, p.text);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&bad, &lean).is_err());
        let right = GOOD.replace(
            "if left < 50 { pair(left + 3, right - 3) } else { pair(left - 7, right + 7) }",
            "if right < 50 { pair(left - 3, right + 3) } else { pair(left + 7, right - 7) }",
        );
        assert!(check_pair_loop(&right).is_ok());
        let swap = GOOD.replace(
            "if left < 50 { pair(left + 3, right - 3) } else { pair(left - 7, right + 7) }",
            "pair(right, left)",
        );
        assert!(check_pair_loop(&swap).is_ok());
    }
}
