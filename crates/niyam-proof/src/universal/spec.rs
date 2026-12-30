//! Symbolic contract evaluation, contract truth proving, precondition definedness,
//! and helper postcondition closing for modular universal proofs.
use niyam_core::{IrFunction, IrSpecExpr, IrSpecExprKind};
use niyam_eval::BigNat;
use niyam_syntax::{Diagnostic, Op, Span, Type};

use super::arith::eval_num_binary;
use super::prove::prove_expr;
use super::{
    Bounds, NumShape, PredShape, ProofState, SymBool, SymNum, SymVal, VerifiedHelper, range, scope,
    spec_num_rel,
};

/// Evaluate a contract variable reference in `senv_name`; called by `eval_spec_expr`.
///
/// Topic: modular universal proof generation
fn eval_spec_var(
    idx: usize,
    span: Span,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<SymVal, Diagnostic> {
    let val = senv_vals
        .get(idx)
        .ok_or_else(|| scope(span, "out-of-bounds contract variable"))?;
    match val {
        SymVal::Num(n) => {
            let mut n = state.refresh_num(n);
            n.eval = format!("spec_num_var {senv_name} {idx} ({}) rfl", n.term);
            Ok(SymVal::Num(n))
        }
        SymVal::Bool(b) => {
            let known = b.known.clone().or_else(|| state.known_bool(&b.term));
            Ok(SymVal::Bool(SymBool {
                term: b.term.clone(),
                eval: format!("spec_bool_var {senv_name} {idx} ({}) rfl", b.term),
                known,
                pred: PredShape::BoolTerm(b.term.clone()),
            }))
        }
    }
}

/// Evaluate a contract numeric ordering comparison (`<`, `<=`, `>`, `>=`);
/// called by `eval_spec_binary`.
///
/// Topic: modular universal proof generation
fn eval_spec_ord(op: Op, a: SymNum, b: SymNum, span: Span) -> Result<SymVal, Diagnostic> {
    let (sym, lemma) = spec_num_rel(op).ok_or_else(|| scope(span, "bad op"))?;
    Ok(SymVal::Bool(SymBool {
        term: format!("(decide ({} {sym} {}))", a.term, b.term),
        eval: format!("{lemma} ({}) ({})", a.eval, b.eval),
        known: None,
        pred: PredShape::NumCmp {
            op,
            lhs: Box::new(a),
            rhs: Box::new(b),
        },
    }))
}

/// Evaluate a contract equality or inequality (`==`, `!=`) on matching operand types;
/// called by `eval_spec_binary`.
///
/// Topic: modular universal proof generation
fn eval_spec_eq(op: Op, a: SymVal, b: SymVal, span: Span) -> Result<SymVal, Diagnostic> {
    match (a, b) {
        (SymVal::Num(a), SymVal::Num(b)) => eval_spec_ord(op, a, b, span),
        (SymVal::Bool(a), SymVal::Bool(b)) => {
            let (sym, lemma) = if op == Op::Eq {
                ("=", "spec_eq_bool")
            } else {
                ("≠", "spec_ne_bool")
            };
            Ok(SymVal::Bool(SymBool {
                term: format!("(decide ({} {sym} {}))", a.term, b.term),
                eval: format!("{lemma} ({}) ({})", a.eval, b.eval),
                known: None,
                pred: PredShape::BoolEq {
                    op,
                    lhs_term: a.term,
                    rhs_term: b.term,
                },
            }))
        }
        _ => Err(scope(span, "mismatched equality types in contract")),
    }
}

/// Evaluate a contract short-circuit Boolean operator (`&&` or `||`);
/// called by `eval_spec_binary`.
///
/// Topic: modular universal proof generation
fn eval_spec_logic(
    op: Op,
    left: &IrSpecExpr,
    right: &IrSpecExpr,
    span: Span,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<SymVal, Diagnostic> {
    let SymVal::Bool(a) = eval_spec_expr(left, senv_name, senv_vals, state)? else {
        return Err(scope(span, "contract logical operator requires Bool"));
    };
    let short_val = op == Op::Or;
    if let Some((v, p)) = &a.known
        && *v == short_val
    {
        let lemma = if op == Op::And {
            "spec_and_false"
        } else {
            "spec_or_true"
        };
        return Ok(SymVal::Bool(SymBool {
            term: short_val.to_string(),
            eval: format!("{lemma} (({p}) ▸ ({}))", a.eval),
            known: Some((short_val, "rfl".into())),
            pred: PredShape::Const(short_val),
        }));
    }
    let SymVal::Bool(b) = eval_spec_expr(right, senv_name, senv_vals, state)? else {
        return Err(scope(span, "contract logical operator requires Bool"));
    };
    let (sym, lemma, pred) = if op == Op::And {
        (
            "&&",
            "spec_and",
            PredShape::And(Box::new(a.pred), Box::new(b.pred)),
        )
    } else {
        (
            "||",
            "spec_or",
            PredShape::Or(Box::new(a.pred), Box::new(b.pred)),
        )
    };
    Ok(SymVal::Bool(SymBool {
        term: format!("({} {sym} {})", a.term, b.term),
        eval: format!("{lemma} ({}) ({})", a.eval, b.eval),
        known: None,
        pred,
    }))
}

/// Evaluate a contract binary expression; called by `eval_spec_expr`.
///
/// Topic: modular universal proof generation
fn eval_spec_binary(
    op: Op,
    left: &IrSpecExpr,
    right: &IrSpecExpr,
    span: Span,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<SymVal, Diagnostic> {
    match op {
        Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem => {
            let (SymVal::Num(a), SymVal::Num(b)) = (
                eval_spec_expr(left, senv_name, senv_vals, state)?,
                eval_spec_expr(right, senv_name, senv_vals, state)?,
            ) else {
                return Err(scope(span, "contract arithmetic requires U64"));
            };
            eval_num_binary(op, &a, &b, true, span, state).map(SymVal::Num)
        }
        Op::Lt | Op::Le | Op::Gt | Op::Ge => {
            let (SymVal::Num(a), SymVal::Num(b)) = (
                eval_spec_expr(left, senv_name, senv_vals, state)?,
                eval_spec_expr(right, senv_name, senv_vals, state)?,
            ) else {
                return Err(scope(span, "contract ordering requires U64"));
            };
            eval_spec_ord(op, a, b, span)
        }
        Op::Eq | Op::Ne => {
            let a = eval_spec_expr(left, senv_name, senv_vals, state)?;
            let b = eval_spec_expr(right, senv_name, senv_vals, state)?;
            eval_spec_eq(op, a, b, span)
        }
        Op::And | Op::Or => eval_spec_logic(op, left, right, span, senv_name, senv_vals, state),
    }
}

/// Evaluate a contract `if`/`else` expression when the condition resolves statically;
/// called by `eval_spec_expr`.
///
/// Topic: modular universal proof generation
fn eval_spec_if(
    cond: &IrSpecExpr,
    yes: &IrSpecExpr,
    no: &IrSpecExpr,
    span: Span,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<SymVal, Diagnostic> {
    let SymVal::Bool(c) = eval_spec_expr(cond, senv_name, senv_vals, state)? else {
        return Err(scope(span, "contract if requires Bool"));
    };
    let Some((bval, cproof)) = &c.known else {
        return Err(scope(
            span,
            "contract conditional requires statically resolved condition in this branch",
        ));
    };
    let branch = if *bval { yes } else { no };
    let res = eval_spec_expr(branch, senv_name, senv_vals, state)?;
    let suffix = if *bval { "true" } else { "false" };
    Ok(match res {
        SymVal::Num(mut n) => {
            n.eval = format!(
                "spec_num_choose_{suffix} (({cproof}) ▸ ({})) ({})",
                c.eval, n.eval
            );
            SymVal::Num(n)
        }
        SymVal::Bool(mut b) => {
            b.eval = format!(
                "spec_bool_choose_{suffix} (({cproof}) ▸ ({})) ({})",
                c.eval, b.eval
            );
            SymVal::Bool(b)
        }
    })
}

/// Evaluate a contract `IrSpecExpr` symbolically in `senv_name`, returning a `SymVal`
/// whose evaluation proof establishes `SpecNum` or `SpecBool`.
///
/// Topic: modular universal proof generation
pub(super) fn eval_spec_expr(
    expr: &IrSpecExpr,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<SymVal, Diagnostic> {
    match &expr.kind {
        IrSpecExprKind::Nat(digits) => {
            let n = BigNat::parse_decimal(digits).map_err(|msg| scope(expr.span, msg))?;
            Ok(SymVal::Num(SymNum {
                term: digits.clone(),
                bounds: Bounds {
                    lo: n.clone(),
                    hi: n.clone(),
                    lo_proof: format!("Nat.le_refl {digits}"),
                    hi_proof: format!("Nat.le_refl {digits}"),
                },
                eval: format!("spec_num_const {senv_name} {digits}"),
                shape: NumShape::Const(n),
            }))
        }
        IrSpecExprKind::Bool(b) => Ok(SymVal::Bool(SymBool {
            term: b.to_string(),
            eval: format!("spec_bool_const {senv_name} {b}"),
            known: Some((*b, "rfl".into())),
            pred: PredShape::Const(*b),
        })),
        IrSpecExprKind::Var(idx) => eval_spec_var(*idx, expr.span, senv_name, senv_vals, state),
        IrSpecExprKind::Not(inner) => {
            let SymVal::Bool(b) = eval_spec_expr(inner, senv_name, senv_vals, state)? else {
                return Err(scope(expr.span, "contract negation requires Bool"));
            };
            let known = b
                .known
                .map(|(v, p)| (!v, format!("congrArg (fun x => !x) ({p})")));
            Ok(SymVal::Bool(SymBool {
                term: format!("(!({}))", b.term),
                eval: format!("spec_not ({})", b.eval),
                known,
                pred: PredShape::Not(Box::new(b.pred)),
            }))
        }
        IrSpecExprKind::Binary(op, left, right) => {
            eval_spec_binary(*op, left, right, expr.span, senv_name, senv_vals, state)
        }
        IrSpecExprKind::If(cond, yes, no) => {
            eval_spec_if(cond, yes, no, expr.span, senv_name, senv_vals, state)
        }
    }
}

/// Prove a numeric or Boolean relational contract comparison `l op r`;
/// called by `prove_spec_true`.
///
/// Topic: modular universal proof generation
fn prove_spec_cmp(
    op: Op,
    l: &IrSpecExpr,
    r: &IrSpecExpr,
    span: Span,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<(String, String), Diagnostic> {
    let lv = eval_spec_expr(l, senv_name, senv_vals, state)?;
    let rv = eval_spec_expr(r, senv_name, senv_vals, state)?;
    match (lv, rv) {
        (SymVal::Num(a), SymVal::Num(b)) => {
            let (sym, lemma) = spec_num_rel(op).ok_or_else(|| scope(span, "bad comparison"))?;
            let prop = format!("{} {sym} {}", a.term, b.term);
            let h = prove_num_rel_prop(op, &a, &b, state).ok_or_else(|| {
                range(
                    span,
                    "contract obligation not established by supported proof fragment",
                )
            })?;
            Ok((
                format!("{lemma} ({}) ({})", a.eval, b.eval),
                format!("decide_eq_true (show {prop} from {h})"),
            ))
        }
        (SymVal::Bool(a), SymVal::Bool(b)) => {
            let (sym, lemma) = if op == Op::Eq {
                ("=", "spec_eq_bool")
            } else {
                ("≠", "spec_ne_bool")
            };
            let prop = format!("{} {sym} {}", a.term, b.term);
            let h = prove_bool_cmp(op, &a, &b, state, span)?;
            Ok((
                format!("{lemma} ({}) ({})", a.eval, b.eval),
                format!("decide_eq_true (show {prop} from {h})"),
            ))
        }
        _ => Err(scope(span, "mismatched contract comparison types")),
    }
}

/// Prove a conditional contract predicate `if cond { yes } else { no }`;
/// called by `prove_spec_true`.
///
/// Topic: modular universal proof generation
fn prove_spec_if(
    cond: &IrSpecExpr,
    yes: &IrSpecExpr,
    no: &IrSpecExpr,
    span: Span,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<(String, String), Diagnostic> {
    let SymVal::Bool(c) = eval_spec_expr(cond, senv_name, senv_vals, state)? else {
        return Err(scope(span, "contract if requires Bool"));
    };
    if let Ok(ht) = prove_bool_eq(&c, true, state, cond.span) {
        let (ye, yt) = prove_spec_true(yes, senv_name, senv_vals, state)?;
        return Ok((
            format!("spec_bool_choose_true (({ht}) ▸ ({})) ({ye})", c.eval),
            yt,
        ));
    }
    if let Ok(hf) = prove_bool_eq(&c, false, state, cond.span) {
        let (ne, nt) = prove_spec_true(no, senv_name, senv_vals, state)?;
        return Ok((
            format!("spec_bool_choose_false (({hf}) ▸ ({})) ({ne})", c.eval),
            nt,
        ));
    }
    Err(range(
        span,
        "cannot resolve conditional contract predicate in this branch",
    ))
}

/// Prove that a Boolean contract expression evaluates to `.ok (.boolean true)` in
/// `senv_name`, returning `(spec_bool_eval_proof, truth_eq_true_proof)`.
///
/// Topic: modular universal proof generation
pub(super) fn prove_spec_true(
    expr: &IrSpecExpr,
    senv_name: &str,
    senv_vals: &[SymVal],
    state: &ProofState,
) -> Result<(String, String), Diagnostic> {
    match &expr.kind {
        IrSpecExprKind::Bool(true) => {
            Ok((format!("spec_bool_const {senv_name} true"), "rfl".into()))
        }
        IrSpecExprKind::Bool(false) => Err(range(
            expr.span,
            "contract predicate is unconditionally false",
        )),
        IrSpecExprKind::Binary(Op::And, l, r) => {
            let (le, lt) = prove_spec_true(l, senv_name, senv_vals, state)?;
            let (re, rt) = prove_spec_true(r, senv_name, senv_vals, state)?;
            Ok((
                format!("spec_and ({le}) ({re})"),
                format!("and_intro ({lt}) ({rt})"),
            ))
        }
        IrSpecExprKind::Binary(Op::Or, l, r) => {
            if let Ok((le, lt)) = prove_spec_true(l, senv_name, senv_vals, state) {
                return Ok((format!("spec_or_true (({lt}) ▸ ({le}))"), "rfl".into()));
            }
            let SymVal::Bool(lb) = eval_spec_expr(l, senv_name, senv_vals, state)? else {
                return Err(scope(expr.span, "contract || requires Bool"));
            };
            let (re, rt) = prove_spec_true(r, senv_name, senv_vals, state)?;
            Ok((
                format!("spec_or ({}) ({re})", lb.eval),
                format!("or_intro_right ({rt})"),
            ))
        }
        IrSpecExprKind::Not(inner) => {
            let SymVal::Bool(b) = eval_spec_expr(inner, senv_name, senv_vals, state)? else {
                return Err(scope(expr.span, "contract ! requires Bool"));
            };
            let hf = prove_bool_eq(&b, false, state, expr.span)?;
            Ok((
                format!("spec_not ({})", b.eval),
                format!("congrArg (fun x => !x) ({hf})"),
            ))
        }
        IrSpecExprKind::Var(_) => {
            let SymVal::Bool(b) = eval_spec_expr(expr, senv_name, senv_vals, state)? else {
                return Err(scope(expr.span, "contract predicate requires Bool"));
            };
            let ht = prove_bool_eq(&b, true, state, expr.span)?;
            Ok((b.eval, ht))
        }
        IrSpecExprKind::Binary(
            op @ (Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Eq | Op::Ne),
            l,
            r,
        ) => prove_spec_cmp(*op, l, r, expr.span, senv_name, senv_vals, state),
        IrSpecExprKind::If(cond, yes, no) => {
            prove_spec_if(cond, yes, no, expr.span, senv_name, senv_vals, state)
        }
        _ => Err(scope(expr.span, "unsupported contract predicate")),
    }
}

/// Prove the positive numeric relation `lhs op rhs` using `ProofState`;
/// called by `prove_spec_cmp` and `prove_bool_eq`.
///
/// Topic: modular universal proof generation
fn prove_num_rel_prop(op: Op, lhs: &SymNum, rhs: &SymNum, state: &ProofState) -> Option<String> {
    match op {
        Op::Eq => state.prove_eq(lhs, rhs),
        Op::Ne => state.prove_ne(lhs, rhs),
        Op::Lt => state.prove_lt(lhs, rhs),
        Op::Le => state.prove_le(lhs, rhs),
        Op::Gt => state.prove_lt(rhs, lhs),
        Op::Ge => state.prove_le(rhs, lhs),
        _ => None,
    }
}

/// Prove the negated numeric relation `¬ (lhs op rhs)` using `ProofState`;
/// called by `prove_bool_eq`.
///
/// Topic: modular universal proof generation
fn prove_num_rel_neg(op: Op, lhs: &SymNum, rhs: &SymNum, state: &ProofState) -> Option<String> {
    match op {
        Op::Eq => state.prove_ne(lhs, rhs),
        Op::Ne => state
            .prove_eq(lhs, rhs)
            .map(|p| format!("fun h => h ({p})")),
        Op::Lt => state
            .prove_le(rhs, lhs)
            .map(|p| format!("Nat.not_lt_of_ge ({p})")),
        Op::Le => state
            .prove_lt(rhs, lhs)
            .map(|p| format!("Nat.not_le_of_gt ({p})")),
        Op::Gt => state
            .prove_le(lhs, rhs)
            .map(|p| format!("Nat.not_lt_of_ge ({p})")),
        Op::Ge => state
            .prove_lt(lhs, rhs)
            .map(|p| format!("Nat.not_le_of_gt ({p})")),
        _ => None,
    }
}

/// Construct a proof that `b.term = want` from known constants or `state.bool_facts`.
///
/// Topic: modular universal proof generation
fn prove_bool_eq(
    b: &SymBool,
    want: bool,
    state: &ProofState,
    span: Span,
) -> Result<String, Diagnostic> {
    if let Some((v, p)) = &b.known
        && *v == want
    {
        return Ok(p.clone());
    }
    if let Some((v, p)) = state.known_bool(&b.term)
        && v == want
    {
        return Ok(p);
    }
    if let PredShape::NumCmp { op, lhs, rhs } = &b.pred {
        let h_opt = if want {
            prove_num_rel_prop(*op, lhs, rhs, state)
        } else {
            prove_num_rel_neg(*op, lhs, rhs, state)
        };
        if let Some(h) = h_opt {
            return Ok(if want {
                format!("decide_eq_true ({h})")
            } else {
                format!("decide_eq_false ({h})")
            });
        }
    }
    Err(range(
        span,
        "Boolean predicate truth not established in current branch",
    ))
}

/// Construct a proof of `a = b` or `a ≠ b` for symbolic Boolean expressions.
///
/// Topic: modular universal proof generation
fn prove_bool_cmp(
    op: Op,
    a: &SymBool,
    b: &SymBool,
    state: &ProofState,
    span: Span,
) -> Result<String, Diagnostic> {
    if op == Op::Eq && a.term == b.term {
        return Ok(format!("(rfl : {} = {})", a.term, b.term));
    }
    let ka = a.known.clone().or_else(|| state.known_bool(&a.term));
    let kb = b.known.clone().or_else(|| state.known_bool(&b.term));
    if let (Some((va, pa)), Some((vb, pb))) = (ka, kb) {
        if op == Op::Eq && va == vb {
            return Ok(format!("({pa}).trans ({pb}).symm"));
        }
        if op == Op::Ne && va != vb {
            return Ok(format!(
                "fun h => Bool.noConfusion (({pa}).symm.trans (h.trans ({pb})))"
            ));
        }
    }
    Err(range(
        span,
        "Boolean comparison not established by supported proof fragment",
    ))
}

/// Emit short-circuit precondition definedness split for `l && r` or `l || r`;
/// called by `emit_pre_defined`.
///
/// Topic: modular universal proof generation
fn emit_pre_defined_split(
    op: Op,
    lb: &SymBool,
    r: &IrSpecExpr,
    state: &mut ProofState,
    indent: &str,
    out: &mut String,
) -> Result<(), Diagnostic> {
    let hsplit = state.fresh("hpd");
    let mut inner_state = state.clone();
    inner_state.splits_remaining -= 1;
    let short_lemma = if op == Op::And {
        "spec_and_false"
    } else {
        "spec_or_true"
    };
    let cont_lemma = if op == Op::And {
        "spec_and_true"
    } else {
        "spec_or_false"
    };
    out.push_str(&format!(
        "{indent}have pre_defined : ∃ b : Bool, specEval senv0 helper_pre_ref = .ok (.boolean b) := by\n\
         {indent}  cases bool_cases_eq ({}) with\n",
        lb.term
    ));
    let sub = format!("{indent}    ");
    if op == Op::Or {
        out.push_str(&format!("{indent}  | inl {hsplit} =>\n"));
        inner_state.learn_pred(&lb.pred, false, &hsplit, &sub, out);
        let SymVal::Bool(rb) = eval_spec_expr(r, "senv0", &inner_state.param_senv, &inner_state)?
        else {
            return Err(scope(r.span, "precondition RHS requires Bool"));
        };
        out.push_str(&format!(
            "{sub}exact ⟨{}, {cont_lemma} ({hsplit} ▸ ({})) ({})⟩\n\
             {indent}  | inr {hsplit} =>\n\
             {sub}exact ⟨true, {short_lemma} ({hsplit} ▸ ({}))⟩\n",
            rb.term, lb.eval, rb.eval, lb.eval
        ));
    } else {
        out.push_str(&format!(
            "{indent}  | inl {hsplit} =>\n\
             {sub}exact ⟨false, {short_lemma} ({hsplit} ▸ ({}))⟩\n\
             {indent}  | inr {hsplit} =>\n",
            lb.eval
        ));
        inner_state.learn_pred(&lb.pred, true, &hsplit, &sub, out);
        let SymVal::Bool(rb) = eval_spec_expr(r, "senv0", &inner_state.param_senv, &inner_state)?
        else {
            return Err(scope(r.span, "precondition RHS requires Bool"));
        };
        out.push_str(&format!(
            "{sub}exact ⟨{}, {cont_lemma} ({hsplit} ▸ ({})) ({})⟩\n",
            rb.term, lb.eval, rb.eval
        ));
    }
    Ok(())
}

/// Emit Lean tactics proving precondition definedness `∃ b : Bool, specEval senv0 pre = .ok (.boolean b)`,
/// supporting short-circuit guards like `b != 0 && a / b <= 10` and `b == 0 || a / b <= 10`.
///
/// Topic: modular universal proof generation
pub(super) fn emit_pre_defined(
    pre: &IrSpecExpr,
    state: &mut ProofState,
    indent: &str,
    out: &mut String,
) -> Result<Option<SymBool>, Diagnostic> {
    if let Ok(SymVal::Bool(b)) = eval_spec_expr(pre, "senv0", &state.param_senv, state) {
        out.push_str(&format!(
            "{indent}have pre_eq : SpecBool senv0 helper_pre_ref {} := {}\n",
            b.term, b.eval
        ));
        return Ok(Some(b));
    }
    let IrSpecExprKind::Binary(op @ (Op::And | Op::Or), l, r) = &pre.kind else {
        return Err(range(
            pre.span,
            "cannot prove precondition definedness for all typed inputs",
        ));
    };
    if state.splits_remaining == 0 {
        return Err(scope(pre.span, "precondition split limit exceeded"));
    }
    let SymVal::Bool(lb) = eval_spec_expr(l, "senv0", &state.param_senv, state)? else {
        return Err(scope(pre.span, "precondition operator requires Bool"));
    };
    emit_pre_defined_split(*op, &lb, r, state, indent, out)?;
    Ok(None)
}

/// Handle a guarded `l && r` precondition assuming `hpre` holds;
/// called by `emit_guarded_pre_and_body`.
///
/// Topic: modular universal proof generation
fn emit_guarded_pre_and(
    target: (&IrFunction, usize, &[Option<VerifiedHelper<'_>>]),
    lb: &SymBool,
    r: &IrSpecExpr,
    state: &mut ProofState,
    emit: (&str, &mut String),
) -> Result<(), Diagnostic> {
    let (func, helper_index, helpers) = target;
    let (indent, out) = emit;
    let hsplit = state.fresh("hpbr");
    let sub = format!("{indent}  ");
    out.push_str(&format!(
        "{indent}cases bool_cases_eq ({}) with\n\
         {indent}| inl {hsplit} =>\n\
         {sub}have hf : SpecBool senv0 helper{helper_index}_pre false := spec_and_false ({hsplit} ▸ ({}))\n\
         {sub}exact False.elim (Bool.noConfusion (SpecValue.boolean.inj (Except.ok.inj (hf.symm.trans hpre))))\n\
         {indent}| inr {hsplit} =>\n",
        lb.term, lb.eval
    ));
    let mut tstate = state.clone();
    tstate.learn_pred(&lb.pred, true, &hsplit, &sub, out);
    let SymVal::Bool(rb) = eval_spec_expr(r, "senv0", &tstate.param_senv, &tstate)? else {
        return Err(scope(r.span, "precondition RHS requires Bool"));
    };
    let hr_eq = tstate.fresh("hpr");
    out.push_str(&format!(
        "{sub}have {hr_eq} : {} = true := pre_true (spec_and_true ({hsplit} ▸ ({})) ({})) hpre\n",
        rb.term, lb.eval, rb.eval
    ));
    tstate.learn_pred(&rb.pred, true, &hr_eq, &sub, out);
    if tstate.contradiction_proof().is_some() {
        return Err(range(
            func.requires.span,
            "contradictory or unsatisfiable precondition",
        ));
    }
    prove_body_and_post(func, helper_index, helpers, tstate, &sub, out)
}

/// Handle a guarded `l || r` precondition assuming `hpre` holds;
/// called by `emit_guarded_pre_and_body`.
///
/// Topic: modular universal proof generation
fn emit_guarded_pre_or(
    target: (&IrFunction, usize, &[Option<VerifiedHelper<'_>>]),
    lb: &SymBool,
    r: &IrSpecExpr,
    state: &mut ProofState,
    emit: (&str, &mut String),
) -> Result<(), Diagnostic> {
    let (func, helper_index, helpers) = target;
    let (indent, out) = emit;
    let hsplit = state.fresh("hpbr");
    let sub = format!("{indent}  ");
    let mut any_sat = false;
    out.push_str(&format!(
        "{indent}cases bool_cases_eq ({}) with\n{indent}| inl {hsplit} =>\n",
        lb.term
    ));
    let mut fstate = state.clone();
    fstate.learn_pred(&lb.pred, false, &hsplit, &sub, out);
    let SymVal::Bool(rb) = eval_spec_expr(r, "senv0", &fstate.param_senv, &fstate)? else {
        return Err(scope(r.span, "precondition RHS requires Bool"));
    };
    let hr_eq = fstate.fresh("hpr");
    out.push_str(&format!(
        "{sub}have {hr_eq} : {} = true := pre_true (spec_or_false ({hsplit} ▸ ({})) ({})) hpre\n",
        rb.term, lb.eval, rb.eval
    ));
    fstate.learn_pred(&rb.pred, true, &hr_eq, &sub, out);
    if let Some(contra) = fstate.contradiction_proof() {
        out.push_str(&format!("{sub}exact False.elim ({contra})\n"));
    } else {
        any_sat = true;
        prove_body_and_post(func, helper_index, helpers, fstate, &sub, out)?;
    }

    out.push_str(&format!("{indent}| inr {hsplit} =>\n"));
    let mut tstate = state.clone();
    tstate.learn_pred(&lb.pred, true, &hsplit, &sub, out);
    if let Some(contra) = tstate.contradiction_proof() {
        out.push_str(&format!("{sub}exact False.elim ({contra})\n"));
    } else {
        any_sat = true;
        prove_body_and_post(func, helper_index, helpers, tstate, &sub, out)?;
    }
    if !any_sat {
        return Err(range(
            func.requires.span,
            "contradictory or unsatisfiable precondition",
        ));
    }
    Ok(())
}

/// Emit Lean tactics that assume `hpre : specEval senv0 pre = .ok (.boolean true)`
/// for a short-circuit precondition and then prove the helper body and postcondition
/// inside every satisfiable branch; returns `Err` if all branches are contradictory.
///
/// Topic: modular universal proof generation
pub(super) fn emit_guarded_pre_and_body(
    func: &IrFunction,
    helper_index: usize,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: &mut ProofState,
    indent: &str,
    out: &mut String,
) -> Result<(), Diagnostic> {
    let IrSpecExprKind::Binary(op @ (Op::And | Op::Or), l, r) = &func.requires.kind else {
        return Err(range(
            func.requires.span,
            "cannot extract assumptions from guarded precondition",
        ));
    };
    let SymVal::Bool(lb) = eval_spec_expr(l, "senv0", &state.param_senv, state)? else {
        return Err(scope(l.span, "precondition LHS requires Bool"));
    };
    if *op == Op::And {
        emit_guarded_pre_and((func, helper_index, helpers), &lb, r, state, (indent, out))
    } else {
        emit_guarded_pre_or((func, helper_index, helpers), &lb, r, state, (indent, out))
    }
}

/// Prove the body and postcondition of `func` from the current `state` by running
/// CPS symbolic execution over `func.body` and closing each path with `func.ensures`.
///
/// Topic: modular universal proof generation
pub(super) fn prove_body_and_post(
    func: &IrFunction,
    helper_index: usize,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: ProofState,
    indent: &str,
    out: &mut String,
) -> Result<(), Diagnostic> {
    prove_expr(
        &func.body,
        helpers,
        state,
        indent,
        out,
        &|final_state, res_val, ind, buf| {
            finish_helper_goal(func, helper_index, &final_state, res_val, ind, buf)
        },
    )
}

/// Close a leaf path of a helper proof by verifying `func.ensures` on the computed
/// symbolic return value and emitting the exact existential witness pair.
///
/// Topic: modular universal proof generation
fn finish_helper_goal(
    func: &IrFunction,
    helper_index: usize,
    state: &ProofState,
    res_val: SymVal,
    indent: &str,
    out: &mut String,
) -> Result<(), Diagnostic> {
    match (func.result, res_val) {
        (Type::U64, SymVal::Num(res)) => {
            let mut post_vals = Vec::with_capacity(state.param_senv.len() + 1);
            post_vals.push(SymVal::Num(res.clone()));
            post_vals.extend(state.param_senv.iter().cloned());
            let (post_eval, post_truth) =
                prove_spec_true(&func.ensures, "postenv", &post_vals, state)?;
            out.push_str(&format!(
                "{indent}have result_ok : NumEval venv0 helper{helper_index}_body ({}) := {}\n\
                 {indent}obtain ⟨hr, hresult⟩ := result_ok\n\
                 {indent}let postenv : List SpecValue := .num ({}) :: senv0\n\
                 {indent}have post_eq : SpecBool postenv helper{helper_index}_post _ := {post_eval}\n\
                 {indent}exact ⟨⟨{}, hr⟩, hresult, spec_true post_eq ({post_truth})⟩\n",
                res.term, res.eval, res.term, res.term
            ));
            Ok(())
        }
        (Type::Bool, SymVal::Bool(res)) => {
            let mut post_vals = Vec::with_capacity(state.param_senv.len() + 1);
            post_vals.push(SymVal::Bool(res.clone()));
            post_vals.extend(state.param_senv.iter().cloned());
            let (post_eval, post_truth) =
                prove_spec_true(&func.ensures, "postenv", &post_vals, state)?;
            out.push_str(&format!(
                "{indent}have hresult : BoolEval venv0 helper{helper_index}_body ({}) := {}\n\
                 {indent}let postenv : List SpecValue := .boolean ({}) :: senv0\n\
                 {indent}have post_eq : SpecBool postenv helper{helper_index}_post _ := {post_eval}\n\
                 {indent}exact ⟨{}, hresult, spec_true post_eq ({post_truth})⟩\n",
                res.term, res.eval, res.term, res.term
            ));
            Ok(())
        }
        _ => Err(scope(
            func.span,
            "return value type mismatch in helper proof",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::universal::VarSlot;

    /// Build a `ProofState` with one bounded `U64` parameter slot `a0` in `[0, 10]`.
    ///
    /// Topic: tests
    fn bounded_param_state() -> ProofState {
        let bounds = Bounds {
            lo: BigNat::zero(),
            hi: BigNat::from_u64(10),
            lo_proof: "Nat.zero_le a0.val".into(),
            hi_proof: "hhi".into(),
        };
        let param = SymVal::Num(SymNum {
            term: "a0.val".into(),
            bounds: bounds.clone(),
            eval: "spec_num_var senv0 0 a0.val rfl".into(),
            shape: NumShape::Slot(0),
        });
        ProofState {
            venv_name: "venv0".into(),
            env: vec![param.clone()],
            param_senv: vec![param],
            slots: vec![VarSlot {
                term: "a0.val".into(),
                bounds,
            }],
            rel_facts: Vec::new(),
            eq_aliases: Vec::new(),
            bool_facts: Vec::new(),
            next_id: 0,
            splits_remaining: 4,
        }
    }

    /// Construct a contract expression node with zero span and inferred type.
    ///
    /// Topic: tests
    fn sp_expr(kind: IrSpecExprKind) -> IrSpecExpr {
        let ty = match &kind {
            IrSpecExprKind::Nat(_) | IrSpecExprKind::Var(_) => Type::U64,
            IrSpecExprKind::Binary(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem, _, _) => {
                Type::U64
            }
            _ => Type::Bool,
        };
        IrSpecExpr {
            kind,
            ty,
            span: Span { start: 0, end: 0 },
        }
    }

    /// Verify `eval_spec_expr` handles unbounded naturals, short-circuit logic,
    /// static conditionals, and rejects out-of-bounds variable indices.
    ///
    /// Topic: tests
    #[test]
    fn eval_spec_expr_handles_unbounded_nats_and_guards() {
        let st = bounded_param_state();
        let big = sp_expr(IrSpecExprKind::Nat("18446744073709551616".into()));
        let val = eval_spec_expr(&big, "senv0", &st.param_senv, &st).unwrap();
        assert!(matches!(val, SymVal::Num(n) if n.term == "18446744073709551616"));

        let oob = sp_expr(IrSpecExprKind::Var(3));
        assert_eq!(
            eval_spec_expr(&oob, "senv0", &st.param_senv, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_SCOPE"
        );

        let sc_or = sp_expr(IrSpecExprKind::Binary(
            Op::Or,
            Box::new(sp_expr(IrSpecExprKind::Bool(true))),
            Box::new(sp_expr(IrSpecExprKind::Binary(
                Op::Eq,
                Box::new(sp_expr(IrSpecExprKind::Binary(
                    Op::Div,
                    Box::new(sp_expr(IrSpecExprKind::Nat("1".into()))),
                    Box::new(sp_expr(IrSpecExprKind::Nat("0".into()))),
                ))),
                Box::new(sp_expr(IrSpecExprKind::Nat("1".into()))),
            ))),
        ));
        let res = eval_spec_expr(&sc_or, "senv0", &st.param_senv, &st).unwrap();
        assert!(matches!(res, SymVal::Bool(b) if b.term == "true"));
    }

    /// Verify `prove_spec_true` and `emit_pre_defined` accept valid relational,
    /// Boolean, and guarded preconditions while rejecting `false`.
    ///
    /// Topic: tests
    #[test]
    fn prove_spec_true_and_emit_pre_defined() {
        let mut st = bounded_param_state();
        assert!(
            prove_spec_true(
                &sp_expr(IrSpecExprKind::Bool(true)),
                "senv0",
                &st.param_senv,
                &st
            )
            .is_ok()
        );
        assert_eq!(
            prove_spec_true(
                &sp_expr(IrSpecExprKind::Bool(false)),
                "senv0",
                &st.param_senv,
                &st
            )
            .unwrap_err()
            .code,
            "E_UNIVERSAL_RANGE"
        );
        let le = sp_expr(IrSpecExprKind::Binary(
            Op::Le,
            Box::new(sp_expr(IrSpecExprKind::Var(0))),
            Box::new(sp_expr(IrSpecExprKind::Nat("10".into()))),
        ));
        let (ev, tr) = prove_spec_true(&le, "senv0", &st.param_senv, &st).unwrap();
        assert!(ev.starts_with("spec_le"));
        assert!(tr.starts_with("decide_eq_true"));

        let guarded = sp_expr(IrSpecExprKind::Binary(
            Op::And,
            Box::new(sp_expr(IrSpecExprKind::Binary(
                Op::Ne,
                Box::new(sp_expr(IrSpecExprKind::Var(0))),
                Box::new(sp_expr(IrSpecExprKind::Nat("0".into()))),
            ))),
            Box::new(sp_expr(IrSpecExprKind::Binary(
                Op::Le,
                Box::new(sp_expr(IrSpecExprKind::Binary(
                    Op::Div,
                    Box::new(sp_expr(IrSpecExprKind::Nat("10".into()))),
                    Box::new(sp_expr(IrSpecExprKind::Var(0))),
                ))),
                Box::new(sp_expr(IrSpecExprKind::Nat("10".into()))),
            ))),
        ));
        let mut out = String::new();
        assert!(
            emit_pre_defined(&guarded, &mut st, "  ", &mut out)
                .unwrap()
                .is_none()
        );
        assert!(out.contains("have pre_defined"));
    }
}
