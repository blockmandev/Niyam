//! M8.1 custom single-state bounded loop with independently checked range
//! witnesses. Rust proposes bounds; Lean proves initialization, preservation,
//! checked evaluation and exact iteration count for every admitted input.
use super::{check_text, env, err, normalize_lf};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

const MODEL: &str = include_str!("../../../proofs/CustomLoop.lean");
const MAX_ITERATIONS: u64 = 10_000_000;

#[derive(Clone, Debug)]
pub enum LoopTree {
    State,
    Literal(u64),
    Add(Box<Self>, Box<Self>),
    Mul(Box<Self>, Box<Self>),
    Sub(Box<Self>, u64),
}
impl LoopTree {
    fn lean(&self) -> String {
        match self {
            Self::State => ".state".into(),
            Self::Literal(n) => format!("(.lit {n})"),
            Self::Add(a, b) => format!("(.add {} {})", a.lean(), b.lean()),
            Self::Mul(a, b) => format!("(.mul {} {})", a.lean(), b.lean()),
            Self::Sub(a, n) => format!("(.sub {} {n})", a.lean()),
        }
    }
}
#[derive(Clone, Debug)]
pub enum LoopStep {
    Assign(LoopTree),
    Choose(u64, LoopTree, LoopTree),
}
impl LoopStep {
    fn lean(&self) -> String {
        match self {
            Self::Assign(a) => format!("(.assign {})", a.lean()),
            Self::Choose(p, a, b) => format!("(.choose {p} {} {})", a.lean(), b.lean()),
        }
    }
}
pub struct CheckedCustomLoop {
    source: String,
    text: String,
    count_limit: u64,
    seed: u64,
    step: LoopStep,
}
impl CheckedCustomLoop {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn text(&self) -> &str {
        &self.text
    }
    pub fn count_limit(&self) -> u64 {
        self.count_limit
    }
    pub fn seed(&self) -> u64 {
        self.seed
    }
    pub fn step(&self) -> &LoopStep {
        &self.step
    }
}

fn scope() -> Diagnostic {
    err(
        "E_CUSTOM_LOOP_SCOPE",
        "expected main(n: U64), requires n <= literal, ensures result >= lo && result <= hi, repeat_verified(n, seed, state >= lo && state <= hi, expression)",
    )
}
fn invariant(message: &str) -> Diagnostic {
    err("E_CUSTOM_LOOP_INVARIANT", message)
}
fn num(e: &Expr) -> Result<u64, Diagnostic> {
    match e.kind {
        ExprKind::Number(n) => Ok(n),
        _ => Err(scope()),
    }
}
fn named(e: &Expr, n: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(s) if s == n)
}
/// Parse an inclusive interval predicate `name >= lo && name <= hi` and reject
/// inverted bounds; shared with `heap_machine` for loop-invariant validation.
///
/// Topic: custom-loop certificate generation
pub(crate) fn range(e: &Expr, name: &str) -> Result<(u64, u64), Diagnostic> {
    let ExprKind::Binary(Op::And, a, b) = &e.kind else {
        return Err(scope());
    };
    let ExprKind::Binary(Op::Ge, l, lo) = &a.kind else {
        return Err(scope());
    };
    let ExprKind::Binary(Op::Le, r, hi) = &b.kind else {
        return Err(scope());
    };
    if !named(l, name) || !named(r, name) {
        return Err(scope());
    }
    let (lo, hi) = (num(lo)?, num(hi)?);
    if lo > hi {
        return Err(Diagnostic::new(
            "E_CUSTOM_LOOP_INVARIANT",
            e.span,
            "empty interval",
        ));
    }
    Ok((lo, hi))
}
fn tree(e: &Expr, fuel: &mut usize) -> Result<LoopTree, Diagnostic> {
    *fuel = fuel
        .checked_sub(1)
        .ok_or_else(|| err("E_CUSTOM_LOOP_LIMIT", "body exceeds 32 tree nodes"))?;
    Ok(match &e.kind {
        ExprKind::Number(n) => LoopTree::Literal(*n),
        ExprKind::Name(n) if n == "state" => LoopTree::State,
        ExprKind::Binary(Op::Add, a, b) => {
            LoopTree::Add(Box::new(tree(a, fuel)?), Box::new(tree(b, fuel)?))
        }
        ExprKind::Binary(Op::Mul, a, b) => {
            LoopTree::Mul(Box::new(tree(a, fuel)?), Box::new(tree(b, fuel)?))
        }
        ExprKind::Binary(Op::Sub, a, b) => LoopTree::Sub(Box::new(tree(a, fuel)?), num(b)?),
        _ => return Err(scope()),
    })
}
/// Parse a loop transition expression (`Assign` or pivoted `Choose`); shared
/// with `heap_machine` for M8.8 bounded heap-loop verification.
///
/// Topic: custom-loop certificate generation
pub(crate) fn step(e: &Expr) -> Result<LoopStep, Diagnostic> {
    let mut fuel = 32;
    if let ExprKind::If(c, a, b) = &e.kind {
        let ExprKind::Binary(Op::Lt, x, p) = &c.kind else {
            return Err(scope());
        };
        if !named(x, "state") || !a.bindings.is_empty() || !b.bindings.is_empty() {
            return Err(scope());
        }
        Ok(LoopStep::Choose(
            num(p)?,
            tree(&a.result, &mut fuel)?,
            tree(&b.result, &mut fuel)?,
        ))
    } else {
        Ok(LoopStep::Assign(tree(e, &mut fuel)?))
    }
}
/// Conservative interval witness `[lo, hi]` paired with its Lean proof term;
/// produced by `witness` and validated by `preserved`.
///
/// Topic: custom-loop certificate generation
pub(crate) struct Witness {
    pub(crate) lo: u64,
    pub(crate) hi: u64,
    pub(crate) term: String,
}
const DECIDE: &str = "(of_decide_eq_true rfl)";
/// Compute a conservative U64 range witness and Lean proof term for `LoopTree`
/// assuming `state ∈ [lo, hi]`; shared with `heap_machine`.
///
/// Topic: custom-loop certificate generation
pub(crate) fn witness(t: &LoopTree, lo: u64, hi: u64) -> Result<Witness, Diagnostic> {
    let overflow = || invariant("cannot establish U64 bounds for every invariant state");
    Ok(match t {
        LoopTree::State => Witness {
            lo,
            hi,
            term: format!("(range_state {lo} {hi} {DECIDE})"),
        },
        LoopTree::Literal(n) => Witness {
            lo: *n,
            hi: *n,
            term: format!("(range_lit {lo} {hi} {n} {DECIDE})"),
        },
        LoopTree::Add(a, b) | LoopTree::Mul(a, b) => {
            let a = witness(a, lo, hi)?;
            let b = witness(b, lo, hi)?;
            let (l, h, lemma) = if matches!(t, LoopTree::Add(..)) {
                (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi), "range_add")
            } else {
                (a.lo.checked_mul(b.lo), a.hi.checked_mul(b.hi), "range_mul")
            };
            Witness {
                lo: l.ok_or_else(overflow)?,
                hi: h.ok_or_else(overflow)?,
                term: format!("({lemma} {} {} {DECIDE})", a.term, b.term),
            }
        }
        LoopTree::Sub(a, n) => {
            let a = witness(a, lo, hi)?;
            Witness {
                lo: a
                    .lo
                    .checked_sub(*n)
                    .ok_or_else(|| invariant("subtraction may underflow"))?,
                hi: a.hi.checked_sub(*n).ok_or_else(overflow)?,
                term: format!("(range_sub {} {DECIDE} {DECIDE})", a.term),
            }
        }
    })
}
/// Verify that a computed range `Witness` lies within the declared invariant
/// interval `[lo, hi]`; shared with `heap_machine`.
///
/// Topic: custom-loop certificate generation
pub(crate) fn preserved(w: &Witness, lo: u64, hi: u64) -> Result<(), Diagnostic> {
    if w.lo < lo || w.hi > hi {
        return Err(invariant(
            "loop body does not conservatively preserve the declared interval",
        ));
    }
    Ok(())
}
fn preservation(s: &LoopStep, lo: u64, hi: u64) -> Result<String, Diagnostic> {
    match s {
        LoopStep::Assign(t) => {
            let w = witness(t, lo, hi)?;
            preserved(&w, lo, hi)?;
            Ok(format!("preserves_assign {} {DECIDE} {DECIDE}", w.term))
        }
        LoopStep::Choose(p, a, b) => {
            if *p <= lo || *p > hi {
                return Err(invariant(
                    "pivot must split the invariant into two nonempty intervals",
                ));
            }
            let a = witness(a, lo, p - 1)?;
            let b = witness(b, *p, hi)?;
            preserved(&a, lo, hi)?;
            preserved(&b, lo, hi)?;
            Ok(format!(
                "preserves_choose {DECIDE} {} {} {DECIDE} {DECIDE} {DECIDE} {DECIDE}",
                a.term, b.term
            ))
        }
    }
}
/// Validate the restricted `main(n: U64)` signature and loop bound precondition
/// for `prepare`, returning the parameter name and checked iteration limit.
///
/// Topic: custom-loop certificate generation
fn parse_loop_header(f: &niyam_syntax::Function) -> Result<(&str, u64), Diagnostic> {
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(scope());
    };
    if f.name != "main" || f.result != Type::U64 || param == "state" || !f.body.bindings.is_empty()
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
        return Err(err(
            "E_CUSTOM_LOOP_LIMIT",
            "iteration limit exceeds 10000000",
        ));
    }
    Ok((param.as_str(), count_limit))
}

/// Validate the `repeat_verified` call arguments, invariant bounds, and
/// postcondition implication for `prepare`.
///
/// Topic: custom-loop certificate generation
fn parse_loop_bounds<'a>(
    f: &'a niyam_syntax::Function,
    param: &str,
) -> Result<(u64, u64, u64, u64, u64, &'a Expr), Diagnostic> {
    let ExprKind::Call(name, args) = &f.body.result.kind else {
        return Err(scope());
    };
    let [n, seed, inv, body] = args.as_slice() else {
        return Err(scope());
    };
    if name != "repeat_verified" || !named(n, param) {
        return Err(scope());
    }
    let seed = num(seed)?;
    let (lo, hi) = range(inv, "state")?;
    let (post_lo, post_hi) = range(f.ensures.as_ref().ok_or_else(scope)?, "result")?;
    if seed < lo || seed > hi {
        return Err(invariant("seed violates invariant"));
    }
    if post_lo > lo || post_hi < hi {
        return Err(invariant("invariant does not imply postcondition"));
    }
    Ok((seed, lo, hi, post_lo, post_hi, body))
}

/// Validate a custom-invariant loop program and assemble its canonical LF
/// Lean preservation and bounded-execution certificate text.
///
/// Topic: custom-loop certificate generation
fn prepare(source: &str) -> Result<CheckedCustomLoop, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope());
    };
    let (param, count_limit) = parse_loop_header(f)?;
    let (seed, lo, hi, post_lo, post_hi, body) = parse_loop_bounds(f, param)?;
    let step = step(body)?;
    let proof = preservation(&step, lo, hi)?;
    let step_text = step.lean();
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamCustomLoop
def body : Step := {step_text}
theorem preservation : Preserves body {lo} {hi} := {proof}
theorem program_ok (n : Nat) (hn : n ≤ {count_limit}) :
    {post_lo} ≤ source body n {seed} ∧ source body n {seed} ≤ {post_hi} ∧
    run body n {seed} = some (source body n {seed}, n) ∧ n ≤ {count_limit} := by
  have h := loop_ok preservation n {seed} {DECIDE} {DECIDE}
  exact ⟨Nat.le_trans {DECIDE} h.1, Nat.le_trans h.2.1 {DECIDE}, h.2.2, hn⟩
#print axioms preservation
#print axioms program_ok
end NiyamGenerated
"#
    ));
    if text.len() > 262_144 {
        return Err(err("E_CUSTOM_LOOP_LIMIT", "certificate exceeds size limit"));
    }
    Ok(CheckedCustomLoop {
        source: source.to_owned(),
        text,
        count_limit,
        seed,
        step,
    })
}
pub fn check_custom_loop(source: &str) -> Result<CheckedCustomLoop, Diagnostic> {
    let p = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&p.text, &lean)?;
    Ok(p)
}

#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/custom_loop.nym");
    #[test]
    fn admission_and_rejection() {
        assert!(prepare(GOOD).is_ok());
        for bad in [
            GOOD.replace("repeat_verified(n, 3", "repeat_verified(n, 0"),
            GOOD.replace("state * 2 + 1", "state * 3 + 1"),
            GOOD.replace("state - 49", "state - 51"),
            GOOD.replace("state - 49", "state - 50"),
            GOOD.replace("result <= 99", "result <= 98"),
            GOOD.replace("n <= 10000000", "n <= 10000001"),
            GOOD.replace("state < 50", "state < 1"),
            GOOD.replace("state * 2 + 1", "state * 18446744073709551615"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn custom_invariant_and_false_witness() {
        let p = check_custom_loop(GOOD).unwrap();
        let bad = p
            .text
            .replace("source body n 3 ≤ 99", "source body n 3 ≤ 0");
        assert_ne!(bad, p.text);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&bad, &lean).is_err());
        let straight = GOOD.replace(
            "if state < 50 { state * 2 + 1 } else { state - 49 }",
            "state * 0 + 17",
        );
        assert!(check_custom_loop(&straight).is_ok());
    }
}
