//! Symbolic checked executable and unbounded mathematical contract arithmetic
//! proof constructors (`+`, `-`, `*`, `/`, `%`) for universal helper proofs.
use niyam_eval::BigNat;
use niyam_syntax::{Diagnostic, Op, Span};

use super::{Bounds, NumShape, ProofState, SymNum, big_one, range, scope, u64_max};

/// Compute the structural shape of an addition `a + b` for alias/shift tracking;
/// called by `eval_num_add`.
///
/// Topic: modular universal proof generation
fn add_result_shape(a: &SymNum, b: &SymNum) -> NumShape {
    match (&a.shape, &b.shape) {
        (NumShape::Const(ca), NumShape::Const(cb)) => {
            ca.checked_add(cb).map_or(NumShape::Other, NumShape::Const)
        }
        (NumShape::Slot(slot_id), NumShape::Const(cb)) => NumShape::AddConst {
            base_slot: Some(*slot_id),
            base_term: a.term.clone(),
            offset: cb.clone(),
            eq_proof: None,
        },
        (
            NumShape::AddConst {
                base_slot,
                base_term,
                offset,
                eq_proof: None,
            },
            NumShape::Const(cb),
        ) => match offset.checked_add(cb) {
            Some(total) => NumShape::AddConst {
                base_slot: *base_slot,
                base_term: base_term.clone(),
                offset: total,
                eq_proof: Some(format!("Nat.add_assoc ({base_term}) {offset} {cb}")),
            },
            None => NumShape::Other,
        },
        (_, NumShape::Const(cb)) => NumShape::AddConst {
            base_slot: None,
            base_term: a.term.clone(),
            offset: cb.clone(),
            eq_proof: None,
        },
        _ => NumShape::Other,
    }
}

/// Emit symbolic interval and Lean evaluation proofs for `a + b`; called by `eval_num_binary`.
///
/// Topic: modular universal proof generation
fn eval_num_add(a: &SymNum, b: &SymNum, is_spec: bool, span: Span) -> Result<SymNum, Diagnostic> {
    let (x, y) = (&a.bounds, &b.bounds);
    let lo =
        x.lo.checked_add(&y.lo)
            .ok_or_else(|| range(span, "addition lower bound exceeds limit"))?;
    let hi =
        x.hi.checked_add(&y.hi)
            .ok_or_else(|| range(span, "addition upper bound exceeds limit"))?;
    if !is_spec && hi > u64_max() {
        return Err(range(
            span,
            "cannot prove addition fits U64 for all permitted inputs",
        ));
    }
    let lp = format!("Nat.add_le_add ({}) ({})", x.lo_proof, y.lo_proof);
    let hp = format!("Nat.add_le_add ({}) ({})", x.hi_proof, y.hi_proof);
    let eval = if is_spec {
        format!("spec_add ({}) ({})", a.eval, b.eval)
    } else {
        format!(
            "num_add ({}) ({}) (Nat.lt_of_le_of_lt ({hp}) (by decide : {hi} < limit))",
            a.eval, b.eval
        )
    };
    Ok(SymNum {
        term: format!("({} + {})", a.term, b.term),
        bounds: Bounds {
            lo,
            hi,
            lo_proof: lp,
            hi_proof: hp,
        },
        eval,
        shape: add_result_shape(a, b),
    })
}

/// Emit symbolic interval and Lean evaluation proofs for `a * b`; called by `eval_num_binary`.
///
/// Topic: modular universal proof generation
fn eval_num_mul(a: &SymNum, b: &SymNum, is_spec: bool, span: Span) -> Result<SymNum, Diagnostic> {
    let (x, y) = (&a.bounds, &b.bounds);
    let lo =
        x.lo.checked_mul(&y.lo)
            .ok_or_else(|| range(span, "multiplication lower bound exceeds limit"))?;
    let hi =
        x.hi.checked_mul(&y.hi)
            .ok_or_else(|| range(span, "multiplication upper bound exceeds limit"))?;
    if !is_spec && hi > u64_max() {
        return Err(range(
            span,
            "cannot prove multiplication fits U64 for all permitted inputs",
        ));
    }
    let lp = format!("Nat.mul_le_mul ({}) ({})", x.lo_proof, y.lo_proof);
    let hp = format!("Nat.mul_le_mul ({}) ({})", x.hi_proof, y.hi_proof);
    let eval = if is_spec {
        format!("spec_mul ({}) ({})", a.eval, b.eval)
    } else {
        format!(
            "num_mul ({}) ({}) (Nat.lt_of_le_of_lt ({hp}) (by decide : {hi} < limit))",
            a.eval, b.eval
        )
    };
    let shape = match (&a.shape, &b.shape) {
        (NumShape::Const(ca), NumShape::Const(cb)) => {
            ca.checked_mul(cb).map_or(NumShape::Other, NumShape::Const)
        }
        _ => NumShape::Other,
    };
    Ok(SymNum {
        term: format!("({} * {})", a.term, b.term),
        bounds: Bounds {
            lo,
            hi,
            lo_proof: lp,
            hi_proof: hp,
        },
        eval,
        shape,
    })
}

/// Emit symbolic interval and Lean evaluation proofs for checked `a - b`;
/// called by `eval_num_binary`.
///
/// Topic: modular universal proof generation
fn eval_num_sub(
    a: &SymNum,
    b: &SymNum,
    is_spec: bool,
    span: Span,
    state: &ProofState,
) -> Result<SymNum, Diagnostic> {
    let (x, y) = (&a.bounds, &b.bounds);
    let nonneg = state.prove_le(b, a).ok_or_else(|| {
        range(
            span,
            "cannot prove subtraction nonnegative for all permitted inputs",
        )
    })?;
    let (lo, lp) = match x.lo.checked_sub(&y.hi) {
        Some(d) if !d.is_zero() => (
            d,
            format!("nat_sub_le_sub_bounds ({}) ({})", x.lo_proof, y.hi_proof),
        ),
        _ => (
            BigNat::zero(),
            format!("Nat.zero_le ({} - {})", a.term, b.term),
        ),
    };
    let (hi, hp) = match x.hi.checked_sub(&y.lo) {
        Some(u) => (
            u,
            format!("nat_sub_le_sub_bounds ({}) ({})", x.hi_proof, y.lo_proof),
        ),
        None => (
            x.hi.clone(),
            format!(
                "Nat.le_trans (Nat.sub_le ({}) ({})) ({})",
                a.term, b.term, x.hi_proof
            ),
        ),
    };
    if !is_spec && hi > u64_max() {
        return Err(range(
            span,
            "cannot prove subtraction fits U64 for all permitted inputs",
        ));
    }
    let eval = if is_spec {
        format!("spec_sub ({}) ({}) ({nonneg})", a.eval, b.eval)
    } else {
        format!(
            "num_sub ({}) ({}) ({nonneg}) (Nat.lt_of_le_of_lt ({hp}) (by decide : {hi} < limit))",
            a.eval, b.eval
        )
    };
    let shape = match (&a.shape, &b.shape) {
        (NumShape::Const(ca), NumShape::Const(cb)) => {
            ca.checked_sub(cb).map_or(NumShape::Other, NumShape::Const)
        }
        _ => NumShape::SubOf {
            lhs_term: a.term.clone(),
            rhs_term: b.term.clone(),
        },
    };
    Ok(SymNum {
        term: format!("({} - {})", a.term, b.term),
        bounds: Bounds {
            lo,
            hi,
            lo_proof: lp,
            hi_proof: hp,
        },
        eval,
        shape,
    })
}

/// Emit symbolic interval and Lean evaluation proofs for checked `a / b`;
/// called by `eval_num_binary`.
///
/// Topic: modular universal proof generation
fn eval_num_div(
    a: &SymNum,
    b: &SymNum,
    is_spec: bool,
    span: Span,
    state: &ProofState,
) -> Result<SymNum, Diagnostic> {
    let (x, y) = (&a.bounds, &b.bounds);
    let hpos = state.prove_pos(b).ok_or_else(|| {
        range(
            span,
            "cannot prove divisor is nonzero for all permitted inputs",
        )
    })?;
    let hnz = format!("nat_ne_zero_of_pos ({hpos})");
    let (ylo_val, ylo_proof, ylo_pos) = if y.lo >= big_one() {
        (
            y.lo.clone(),
            y.lo_proof.clone(),
            format!("(by decide : 1 ≤ {})", y.lo),
        )
    } else {
        (big_one(), hpos.clone(), "Nat.le_refl 1".into())
    };
    let (hi, _) =
        x.hi.checked_div_rem(&ylo_val)
            .ok_or_else(|| range(span, "division bound error"))?;
    let hp = format!(
        "nat_div_le_bound ({}) ({ylo_proof}) ({ylo_pos})",
        x.hi_proof
    );
    let (lo, lp) = div_lower_bound(a, b, &hpos, span)?;
    if !is_spec && hi > u64_max() {
        return Err(range(
            span,
            "cannot prove division fits U64 for all permitted inputs",
        ));
    }
    let eval = if is_spec {
        format!("spec_div ({}) ({}) ({hnz})", a.eval, b.eval)
    } else {
        format!(
            "num_div ({}) ({}) ({hnz}) (Nat.lt_of_le_of_lt ({hp}) (by decide : {hi} < limit))",
            a.eval, b.eval
        )
    };
    let shape = match (&a.shape, &b.shape) {
        (NumShape::Const(ca), NumShape::Const(cb)) => ca
            .checked_div_rem(cb)
            .map_or(NumShape::Other, |(q, _)| NumShape::Const(q)),
        _ => NumShape::DivOf {
            num_term: a.term.clone(),
            den_term: b.term.clone(),
        },
    };
    Ok(SymNum {
        term: format!("({} / {})", a.term, b.term),
        bounds: Bounds {
            lo,
            hi,
            lo_proof: lp,
            hi_proof: hp,
        },
        eval,
        shape,
    })
}

/// Compute a proven lower bound for `a / b` when `b.bounds.hi > 0`; called by `eval_num_div`.
///
/// Topic: modular universal proof generation
fn div_lower_bound(
    a: &SymNum,
    b: &SymNum,
    hpos: &str,
    span: Span,
) -> Result<(BigNat, String), Diagnostic> {
    if !b.bounds.hi.is_zero() {
        let (ql, _) = a
            .bounds
            .lo
            .checked_div_rem(&b.bounds.hi)
            .ok_or_else(|| range(span, "division bound error"))?;
        if !ql.is_zero() {
            return Ok((
                ql,
                format!(
                    "nat_div_le_bound ({}) ({}) ({hpos})",
                    a.bounds.lo_proof, b.bounds.hi_proof
                ),
            ));
        }
    }
    Ok((
        BigNat::zero(),
        format!("Nat.zero_le ({} / {})", a.term, b.term),
    ))
}

/// Emit symbolic interval and Lean evaluation proofs for checked `a % b`;
/// called by `eval_num_binary`.
///
/// Topic: modular universal proof generation
fn eval_num_rem(
    a: &SymNum,
    b: &SymNum,
    is_spec: bool,
    span: Span,
    state: &ProofState,
) -> Result<SymNum, Diagnostic> {
    let hpos = state.prove_pos(b).ok_or_else(|| {
        range(
            span,
            "cannot prove remainder divisor is nonzero for all permitted inputs",
        )
    })?;
    let hnz = format!("nat_ne_zero_of_pos ({hpos})");
    let hi = b.bounds.hi.checked_sub(&big_one()).ok_or_else(|| {
        range(
            span,
            "cannot prove remainder divisor upper bound is positive",
        )
    })?;
    let hp = format!("nat_mod_le_pred ({hpos}) ({})", b.bounds.hi_proof);
    if !is_spec && hi > u64_max() {
        return Err(range(
            span,
            "cannot prove remainder fits U64 for all permitted inputs",
        ));
    }
    let lp = format!("Nat.zero_le ({} % {})", a.term, b.term);
    let eval = if is_spec {
        format!("spec_rem ({}) ({}) ({hnz})", a.eval, b.eval)
    } else {
        format!(
            "num_rem ({}) ({}) ({hnz}) (Nat.lt_of_le_of_lt ({hp}) (by decide : {hi} < limit))",
            a.eval, b.eval
        )
    };
    let shape = match (&a.shape, &b.shape) {
        (NumShape::Const(ca), NumShape::Const(cb)) => ca
            .checked_div_rem(cb)
            .map_or(NumShape::Other, |(_, r)| NumShape::Const(r)),
        _ => NumShape::Other,
    };
    Ok(SymNum {
        term: format!("({} % {})", a.term, b.term),
        bounds: Bounds {
            lo: BigNat::zero(),
            hi,
            lo_proof: lp,
            hi_proof: hp,
        },
        eval,
        shape,
    })
}

/// Apply checked executable or mathematical contract arithmetic on symbolic
/// numeric operands `(a_in, b_in)`, emitting explicit interval and safety proof terms.
///
/// Topic: modular universal proof generation
pub(super) fn eval_num_binary(
    op: Op,
    a_in: &SymNum,
    b_in: &SymNum,
    is_spec: bool,
    span: Span,
    state: &ProofState,
) -> Result<SymNum, Diagnostic> {
    let a = state.refresh_num(a_in);
    let b = state.refresh_num(b_in);
    match op {
        Op::Add => eval_num_add(&a, &b, is_spec, span),
        Op::Mul => eval_num_mul(&a, &b, is_spec, span),
        Op::Sub => eval_num_sub(&a, &b, is_spec, span, state),
        Op::Div => eval_num_div(&a, &b, is_spec, span, state),
        Op::Rem => eval_num_rem(&a, &b, is_spec, span, state),
        _ => Err(scope(span, "unsupported numeric operator")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::universal::VarSlot;

    /// Build a minimal empty `ProofState` for arithmetic unit tests.
    ///
    /// Topic: tests
    fn empty_state() -> ProofState {
        ProofState {
            venv_name: "venv0".into(),
            env: Vec::new(),
            param_senv: Vec::new(),
            slots: Vec::new(),
            rel_facts: Vec::new(),
            eq_aliases: Vec::new(),
            bool_facts: Vec::new(),
            next_id: 0,
            splits_remaining: 4,
        }
    }

    /// Construct a constant `SymNum` with exact singleton interval `[v, v]`.
    ///
    /// Topic: tests
    fn sym_const(v: u64) -> SymNum {
        let bn = BigNat::from_u64(v);
        SymNum {
            term: v.to_string(),
            bounds: Bounds {
                lo: bn.clone(),
                hi: bn.clone(),
                lo_proof: format!("Nat.le_refl {v}"),
                hi_proof: format!("Nat.le_refl {v}"),
            },
            eval: format!("num_const venv0 {v} (by decide)"),
            shape: NumShape::Const(bn),
        }
    }

    /// Verify `eval_num_binary` handles checked `Add`/`Mul` overflow differently
    /// between executable and mathematical contract modes, and rejects bad ops.
    ///
    /// Topic: tests
    #[test]
    fn add_mul_and_unsupported_op_behavior() {
        let sp = Span { start: 0, end: 0 };
        let st = empty_state();
        let max = sym_const(u64::MAX);
        let two = sym_const(2);
        assert_eq!(
            eval_num_binary(Op::Add, &max, &two, false, sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_RANGE"
        );
        let spec_sum = eval_num_binary(Op::Add, &max, &two, true, sp, &st).unwrap();
        assert!(spec_sum.bounds.hi > u64_max());
        assert!(spec_sum.eval.starts_with("spec_add"));
        assert_eq!(
            eval_num_binary(Op::Mul, &max, &two, false, sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_RANGE"
        );
        let spec_prod = eval_num_binary(Op::Mul, &max, &two, true, sp, &st).unwrap();
        assert!(spec_prod.eval.starts_with("spec_mul"));
        assert_eq!(
            eval_num_binary(Op::And, &two, &two, false, sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_SCOPE"
        );
    }

    /// Verify `eval_num_binary` enforces nonnegativity for `Sub`, nonzero divisors
    /// for `Div`/`Rem`, and tracks `AddConst` shapes for slot offsets.
    ///
    /// Topic: tests
    #[test]
    fn sub_div_rem_and_slot_shift_shape() {
        let sp = Span { start: 0, end: 0 };
        let mut st = empty_state();
        let x_bounds = Bounds {
            lo: BigNat::from_u64(0),
            hi: BigNat::from_u64(10),
            lo_proof: "hxlo".into(),
            hi_proof: "hxhi".into(),
        };
        st.slots.push(VarSlot {
            term: "x".into(),
            bounds: x_bounds.clone(),
        });
        let x = SymNum {
            term: "x".into(),
            bounds: x_bounds,
            eval: "hx".into(),
            shape: NumShape::Slot(0),
        };
        let one = sym_const(1);
        let three = sym_const(3);
        let ten = sym_const(10);
        let zero = sym_const(0);

        let shifted = eval_num_binary(Op::Add, &x, &one, false, sp, &st).unwrap();
        assert!(matches!(
            shifted.shape,
            NumShape::AddConst {
                base_slot: Some(0),
                ..
            }
        ));
        assert_eq!(
            eval_num_binary(Op::Sub, &one, &three, false, sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_RANGE"
        );
        let diff = eval_num_binary(Op::Sub, &ten, &three, false, sp, &st).unwrap();
        assert_eq!(diff.bounds.lo, BigNat::from_u64(7));
        assert_eq!(diff.bounds.hi, BigNat::from_u64(7));
        assert_eq!(
            eval_num_binary(Op::Div, &ten, &zero, false, sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_RANGE"
        );
        let q = eval_num_binary(Op::Div, &ten, &three, false, sp, &st).unwrap();
        assert_eq!(q.bounds.lo, BigNat::from_u64(3));
        assert_eq!(q.bounds.hi, BigNat::from_u64(3));
        assert_eq!(
            eval_num_binary(Op::Rem, &ten, &zero, false, sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_RANGE"
        );
        let r = eval_num_binary(Op::Rem, &ten, &three, false, sp, &st).unwrap();
        assert_eq!(r.bounds.hi, BigNat::from_u64(2));
    }
}
