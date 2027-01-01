//! Restricted loop source profile. Every accepted AST has exactly one
//! bounded conditional recurrence and an independently checked range contract.
use super::{check_text, env, err, normalize_lf};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

const MODEL: &str = include_str!("../../../proofs/InputLoop.lean");
const MAX_ITERATIONS: u64 = 10_000_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopPlan {
    pub limit: u64,
    pub seed: u32,
    pub pivot: u32,
    pub increment: u32,
    pub decrement: u32,
    pub bound: u32,
}

pub struct CheckedLoop {
    source: String,
    text: String,
    plan: LoopPlan,
}
impl CheckedLoop {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn text(&self) -> &str {
        &self.text
    }
    pub fn plan(&self) -> LoopPlan {
        self.plan
    }
}

fn invalid() -> Diagnostic {
    err(
        "E_LOOP_SCOPE",
        "expected main(n: U64), requires n <= literal, ensures result < bound, and repeat_bounded(n, seed, pivot, increment, decrement, bound)",
    )
}
fn number(x: &Expr) -> Result<u64, Diagnostic> {
    if let ExprKind::Number(n) = x.kind {
        Ok(n)
    } else {
        Err(invalid())
    }
}
fn named(x: &Expr, name: &str) -> bool {
    matches!(&x.kind, ExprKind::Name(n) if n == name)
}
fn literal32(x: &Expr) -> Result<u32, Diagnostic> {
    u32::try_from(number(x)?).map_err(|_| err("E_LOOP_BOUND", "loop constants must fit U32"))
}
/// Validate the restricted `main(n: U64)` signature and iteration limit
/// precondition for `prepare`.
///
/// Topic: input-loop certificate generation
fn parse_loop_header(f: &niyam_syntax::Function) -> Result<(&str, u64), Diagnostic> {
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(invalid());
    };
    if f.name != "main" || f.result != Type::U64 || !f.body.bindings.is_empty() {
        return Err(invalid());
    }
    let Some(Expr {
        kind: ExprKind::Binary(Op::Le, n, bound),
        ..
    }) = &f.requires
    else {
        return Err(invalid());
    };
    if !named(n, param) {
        return Err(invalid());
    }
    let limit = number(bound)?;
    if limit > MAX_ITERATIONS {
        return Err(err("E_LOOP_LIMIT", "iteration limit exceeds 10000000"));
    }
    Ok((param.as_str(), limit))
}

/// Validate the postcondition bound and recurrence invariant inequalities for
/// a parsed `LoopPlan`; called by `prepare`.
///
/// Topic: input-loop certificate generation
fn validate_loop_plan(plan: LoopPlan, ensures: Option<&Expr>) -> Result<(), Diagnostic> {
    let Some(Expr {
        kind: ExprKind::Binary(Op::Lt, result, end),
        ..
    }) = ensures
    else {
        return Err(invalid());
    };
    if !named(result, "result") || number(end)? != u64::from(plan.bound) {
        return Err(invalid());
    }
    if plan.seed >= plan.bound
        || u64::from(plan.pivot) + u64::from(plan.increment) > u64::from(plan.bound)
        || plan.decrement > plan.pivot
    {
        return Err(err(
            "E_LOOP_INVARIANT",
            "require seed < bound, pivot + increment <= bound, decrement <= pivot",
        ));
    }
    Ok(())
}

/// Parse and validate a bounded input-loop program into its `LoopPlan` for
/// `check_loop`.
///
/// Topic: input-loop certificate generation
fn prepare(source: &str) -> Result<LoopPlan, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(invalid());
    };
    let (param, limit) = parse_loop_header(f)?;
    let ExprKind::Call(name, args) = &f.body.result.kind else {
        return Err(invalid());
    };
    let [n, seed, pivot, inc, dec, bound] = args.as_slice() else {
        return Err(invalid());
    };
    if name != "repeat_bounded" || !named(n, param) {
        return Err(invalid());
    }
    let plan = LoopPlan {
        limit,
        seed: literal32(seed)?,
        pivot: literal32(pivot)?,
        increment: literal32(inc)?,
        decrement: literal32(dec)?,
        bound: literal32(bound)?,
    };
    validate_loop_plan(plan, f.ensures.as_ref())?;
    Ok(plan)
}

/// Build the canonical LF Lean proof text for a bounded recurrence plan.
///
/// Topic: input-loop certificate generation
fn certificate(p: LoopPlan) -> String {
    let LoopPlan {
        limit,
        seed,
        pivot,
        increment,
        decrement,
        bound,
    } = p;
    normalize_lf(&format!(
        "{MODEL}\nnamespace NiyamGenerated\nopen NiyamInputLoop\n\
        theorem program_ok (n : Nat) (hn : n ≤ {limit}) :\n  \
          selected {pivot} {increment} {decrement} n {seed} =\n    \
            (source {pivot} {increment} {decrement} n {seed}, n, true) ∧\n  \
          source {pivot} {increment} {decrement} n {seed} < {bound} ∧ n ≤ {limit} := by\n  \
          have h := loop_ok {pivot} {increment} {decrement} {bound} n {seed}\n    \
            (of_decide_eq_true rfl) (of_decide_eq_true rfl)\n    \
            (of_decide_eq_true rfl) (of_decide_eq_true rfl)\n  \
          exact ⟨h.1, h.2, hn⟩\n#print axioms program_ok\nend NiyamGenerated\n"
    ))
}

pub fn check_loop(source: &str) -> Result<CheckedLoop, Diagnostic> {
    let plan = prepare(source)?;
    let text = certificate(plan);
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&text, &lean)?;
    Ok(CheckedLoop {
        source: source.to_owned(),
        text,
        plan,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/input_loop.nym");

    #[test]
    fn strict_loop_shape_and_invariants() {
        assert_eq!(prepare(GOOD).unwrap().limit, 10_000_000);
        for bad in [
            GOOD.replace("n <= 10000000", "n <= 10000001"),
            GOOD.replace("7, 50000", "100000, 50000"),
            GOOD.replace("50000, 7919", "99999, 7919"),
            GOOD.replace("40009, 100000", "50001, 100000"),
            GOOD.replace("result < 100000", "result < 99999"),
            GOOD.replace("repeat_bounded(n,", "repeat_bounded(0,"),
            GOOD.replace("n <= 10000000", "n < 10000000"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
    }

    #[test]
    #[ignore = "requires pinned Lean"]
    fn universal_loop_and_false_witness() {
        let p = check_loop(GOOD).unwrap();
        let bad = p.text().replace(
            "source 50000 7919 40009 n 7 < 100000",
            "source 50000 7919 40009 n 7 < 0",
        );
        assert_ne!(bad, p.text());
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&bad, &lean).is_err());
    }
}
