//! Continuation-passing symbolic proof builder over executable canonical IR
//! expressions, branch splits, `let` bindings, and modular helper calls.
use niyam_core::{IrExpr, IrExprKind};
use niyam_eval::BigNat;
use niyam_syntax::{Diagnostic, Op, Span, Type};

use super::arith::eval_num_binary;
use super::spec::{eval_spec_expr, prove_spec_true};
use super::{
    ArgsCont, Bounds, ExprCont, NumShape, PredShape, ProofState, SymBool, SymNum, SymVal, VarSlot,
    VerifiedHelper, exec_num_rel, range, scope, u64_max,
};

/// Read-only context grouping call argument IR expressions and verified helpers
/// for `prove_call_args`.
///
/// Topic: modular universal proof generation
struct CallArgsCtx<'a> {
    args: &'a [IrExpr],
    helpers: &'a [Option<VerifiedHelper<'a>>],
}

/// Prepared Lean argument bindings emitted prior to invoking a verified callee;
/// produced by `emit_call_arg_bindings`.
///
/// Topic: modular universal proof generation
struct PreparedCallArgs {
    rev_senv_vals: Vec<SymVal>,
    rev_val_list: String,
    rev_spec_list: String,
    rev_call_args: String,
    arg_eq_names: Vec<String>,
}

/// Build the symbolic value for a de Bruijn variable lookup; called by `prove_expr`.
///
/// Topic: modular universal proof generation
fn prove_var(idx: usize, span: Span, state: &ProofState) -> Result<SymVal, Diagnostic> {
    let bound = state
        .env
        .get(idx)
        .cloned()
        .ok_or_else(|| scope(span, "out-of-bounds IR variable in proof"))?;
    Ok(match bound {
        SymVal::Num(n) => {
            let mut n = state.refresh_num(&n);
            n.eval = format!("num_var {} {idx} _ rfl", state.venv_name);
            SymVal::Num(n)
        }
        SymVal::Bool(b) => {
            let known = b.known.clone().or_else(|| state.known_bool(&b.term));
            SymVal::Bool(SymBool {
                term: b.term.clone(),
                eval: format!("bool_var {} {idx} ({}) rfl", state.venv_name, b.term),
                known,
                pred: b.pred,
            })
        }
    })
}

/// Evaluate a non-short-circuiting executable binary operation on symbolic operands;
/// called by `prove_eager_binary`.
///
/// Topic: modular universal proof generation
fn eval_exec_binary_vals(
    op: Op,
    lv: SymVal,
    rv: SymVal,
    span: Span,
    state: &ProofState,
) -> Result<SymVal, Diagnostic> {
    match op {
        Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem => {
            let (SymVal::Num(a), SymVal::Num(b)) = (lv, rv) else {
                return Err(scope(span, "arithmetic requires U64"));
            };
            Ok(SymVal::Num(eval_num_binary(
                op, &a, &b, false, span, state,
            )?))
        }
        Op::Lt | Op::Le | Op::Gt | Op::Ge => {
            let (SymVal::Num(a), SymVal::Num(b)) = (lv, rv) else {
                return Err(scope(span, "ordering requires U64"));
            };
            let (sym, lemma) = exec_num_rel(op).ok_or_else(|| scope(span, "bad op"))?;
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
        Op::Eq | Op::Ne => eval_exec_eq_vals(op, lv, rv, span),
        Op::And | Op::Or => Err(scope(span, "short-circuit op handled separately")),
    }
}

/// Evaluate an executable `==` or `!=` comparison on matching numeric or Boolean
/// symbolic operands; called by `eval_exec_binary_vals`.
///
/// Topic: modular universal proof generation
fn eval_exec_eq_vals(op: Op, lv: SymVal, rv: SymVal, span: Span) -> Result<SymVal, Diagnostic> {
    match (lv, rv) {
        (SymVal::Num(a), SymVal::Num(b)) => {
            let (sym, lemma) = exec_num_rel(op).ok_or_else(|| scope(span, "bad op"))?;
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
        (SymVal::Bool(a), SymVal::Bool(b)) => {
            let (sym, lemma) = if op == Op::Eq {
                ("=", "bool_eq_bool")
            } else {
                ("≠", "bool_ne_bool")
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
        _ => Err(scope(span, "mismatched equality types")),
    }
}

/// Prove a short-circuit `left && right` or `left || right` expression with
/// path-sensitive case splitting; called by `prove_expr`.
///
/// Topic: modular universal proof generation
fn prove_short_circuit(
    op: Op,
    operands: (&IrExpr, &IrExpr),
    span: Span,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: ProofState,
    emit: (&str, &mut String),
    cont: &ExprCont<'_>,
) -> Result<(), Diagnostic> {
    let (left, right) = operands;
    let (indent, out) = emit;
    let short_val = op == Op::Or;
    let short_lemma = if op == Op::And {
        "bool_and_false"
    } else {
        "bool_or_true"
    };
    let cont_lemma = if op == Op::And {
        "bool_and_true"
    } else {
        "bool_or_false"
    };
    let prefix = if op == Op::And { "hand" } else { "hor" };

    prove_expr(
        left,
        helpers,
        state,
        indent,
        out,
        &|mut st, lv, ind, buf| {
            let SymVal::Bool(lb) = lv else {
                return Err(scope(span, "logical operator requires Bool"));
            };
            if let Some((v, p)) = lb.known.clone().or_else(|| st.known_bool(&lb.term)) {
                if v == short_val {
                    let res = SymVal::Bool(SymBool {
                        term: short_val.to_string(),
                        eval: format!("{short_lemma} (({p}) ▸ ({}))", lb.eval),
                        known: Some((short_val, "rfl".into())),
                        pred: PredShape::Const(short_val),
                    });
                    return cont(st, res, ind, buf);
                }
                return prove_short_rhs(
                    right,
                    (&lb, &p, cont_lemma),
                    span,
                    helpers,
                    st,
                    (ind, buf),
                    cont,
                );
            }
            if st.splits_remaining == 0 {
                return Err(scope(span, "branch/short-circuit split limit exceeded"));
            }
            st.splits_remaining -= 1;
            let hsc = st.fresh(prefix);
            buf.push_str(&format!("{ind}cases bool_cases_eq ({}) with\n", lb.term));
            let sub = format!("{ind}  ");
            for (branch_val, tag) in [(false, "inl"), (true, "inr")] {
                buf.push_str(&format!("{ind}| {tag} {hsc} =>\n"));
                let mut bstate = st.clone();
                bstate.learn_pred(&lb.pred, branch_val, &hsc, &sub, buf);
                if let Some(contra) = bstate.contradiction_proof() {
                    buf.push_str(&format!("{sub}exact False.elim ({contra})\n"));
                } else if branch_val == short_val {
                    let res = SymVal::Bool(SymBool {
                        term: short_val.to_string(),
                        eval: format!("{short_lemma} ({hsc} ▸ ({}))", lb.eval),
                        known: Some((short_val, "rfl".into())),
                        pred: PredShape::Const(short_val),
                    });
                    cont(bstate, res, &sub, buf)?;
                } else {
                    prove_short_rhs(
                        right,
                        (&lb, &hsc, cont_lemma),
                        span,
                        helpers,
                        bstate,
                        (&sub, buf),
                        cont,
                    )?;
                }
            }
            Ok(())
        },
    )
}

/// Evaluate the RHS of a non-short-circuited `&&`/`||` branch and combine its proof
/// with the LHS hypothesis; called by `prove_short_circuit`.
///
/// Topic: modular universal proof generation
fn prove_short_rhs(
    right: &IrExpr,
    left_info: (&SymBool, &str, &str),
    span: Span,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: ProofState,
    emit: (&str, &mut String),
    cont: &ExprCont<'_>,
) -> Result<(), Diagnostic> {
    let (lb, hl, cont_lemma) = left_info;
    let (indent, out) = emit;
    prove_expr(
        right,
        helpers,
        state,
        indent,
        out,
        &|st2, rv, ind2, buf2| {
            let SymVal::Bool(rb) = rv else {
                return Err(scope(span, "logical operator requires Bool"));
            };
            let res = SymVal::Bool(SymBool {
                term: rb.term.clone(),
                eval: format!("{cont_lemma} (({hl}) ▸ ({})) ({})", lb.eval, rb.eval),
                known: rb.known,
                pred: rb.pred,
            });
            cont(st2, res, ind2, buf2)
        },
    )
}

/// Wrap a branch result value with `num_choose_*` or `bool_choose_*`;
/// called by `prove_if`.
///
/// Topic: modular universal proof generation
fn wrap_if_branch_val(cb: &SymBool, branch_val: SymVal, is_true: bool, hcond: &str) -> SymVal {
    let suffix = if is_true { "true" } else { "false" };
    match branch_val {
        SymVal::Num(mut n) => {
            n.eval = format!(
                "num_choose_{suffix} (({hcond}) ▸ ({})) ({})",
                cb.eval, n.eval
            );
            SymVal::Num(n)
        }
        SymVal::Bool(mut b) => {
            b.eval = format!(
                "bool_choose_{suffix} (({hcond}) ▸ ({})) ({})",
                cb.eval, b.eval
            );
            SymVal::Bool(b)
        }
    }
}

/// Prove an executable `if cond { yes } else { no }` with path-sensitive guard
/// learning; called by `prove_expr`.
///
/// Topic: modular universal proof generation
fn prove_if(
    branches: (&IrExpr, &IrExpr, &IrExpr),
    span: Span,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: ProofState,
    indent: &str,
    out: &mut String,
    cont: &ExprCont<'_>,
) -> Result<(), Diagnostic> {
    let (cond, yes, no) = branches;
    prove_expr(
        cond,
        helpers,
        state,
        indent,
        out,
        &|mut st, cv, ind, buf| {
            let SymVal::Bool(cb) = cv else {
                return Err(scope(span, "if condition requires Bool"));
            };
            if let Some((known_b, p)) = cb.known.clone().or_else(|| st.known_bool(&cb.term)) {
                let branch = if known_b { yes } else { no };
                return prove_expr(branch, helpers, st, ind, buf, &|st2, bv, ind2, buf2| {
                    cont(st2, wrap_if_branch_val(&cb, bv, known_b, &p), ind2, buf2)
                });
            }
            if st.splits_remaining == 0 {
                return Err(scope(span, "conditional branch split limit exceeded"));
            }
            st.splits_remaining -= 1;
            let hbr = st.fresh("hbr");
            buf.push_str(&format!("{ind}cases bool_cases_eq ({}) with\n", cb.term));
            let sub = format!("{ind}  ");
            for (is_true, tag, branch) in [(false, "inl", no), (true, "inr", yes)] {
                buf.push_str(&format!("{ind}| {tag} {hbr} =>\n"));
                let mut bstate = st.clone();
                bstate.learn_pred(&cb.pred, is_true, &hbr, &sub, buf);
                if let Some(contra) = bstate.contradiction_proof() {
                    buf.push_str(&format!("{sub}exact False.elim ({contra})\n"));
                } else {
                    prove_expr(
                        branch,
                        helpers,
                        bstate,
                        &sub,
                        buf,
                        &|st2, bv, ind2, buf2| {
                            cont(st2, wrap_if_branch_val(&cb, bv, is_true, &hbr), ind2, buf2)
                        },
                    )?;
                }
            }
            Ok(())
        },
    )
}

/// Prove an executable `let` binding by extending the de Bruijn environment and
/// wrapping the body result with `num_let_from_eq`/`bool_let_from_eq`;
/// called by `prove_expr`.
///
/// Topic: modular universal proof generation
fn prove_let(
    value: &IrExpr,
    body: &IrExpr,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: ProofState,
    indent: &str,
    out: &mut String,
    cont: &ExprCont<'_>,
) -> Result<(), Diagnostic> {
    prove_expr(
        value,
        helpers,
        state,
        indent,
        out,
        &|mut st, bound_val, ind, buf| {
            let outer_venv = st.venv_name.clone();
            let next_venv = st.fresh("venv");
            let hval_eq = st.fresh("hlet");
            let pushed_val = match bound_val {
                SymVal::Num(n) => {
                    let n = st.refresh_num(&n);
                    let hlt = st.fresh("hlt");
                    buf.push_str(&format!(
                        "{ind}obtain ⟨{hlt}, {hval_eq}⟩ := ({})\n\
                         {ind}let {next_venv} : List Value := .num ⟨{}, {hlt}⟩ :: {outer_venv}\n",
                        n.eval, n.term
                    ));
                    SymVal::Num(n)
                }
                SymVal::Bool(b) => {
                    buf.push_str(&format!(
                        "{ind}have {hval_eq} : BoolEval {outer_venv} _ ({}) := ({})\n\
                         {ind}let {next_venv} : List Value := .boolean ({}) :: {outer_venv}\n",
                        b.term, b.eval, b.term
                    ));
                    SymVal::Bool(b)
                }
            };
            let saved_env = st.env.clone();
            st.venv_name = next_venv;
            st.env.insert(0, pushed_val);
            prove_expr(
                body,
                helpers,
                st,
                ind,
                buf,
                &|mut st2, res_val, ind2, buf2| {
                    st2.venv_name = outer_venv.clone();
                    st2.env = saved_env.clone();
                    let wrapped = match res_val {
                        SymVal::Num(mut n) => {
                            n.eval = format!("num_let_from_eq {hval_eq} ({})", n.eval);
                            SymVal::Num(n)
                        }
                        SymVal::Bool(mut b) => {
                            b.eval = format!("bool_let_from_eq {hval_eq} ({})", b.eval);
                            SymVal::Bool(b)
                        }
                    };
                    cont(st2, wrapped, ind2, buf2)
                },
            )
        },
    )
}

/// Build a symbolic constant proof term for a `U64` literal; called by `prove_expr`.
///
/// Topic: modular universal proof generation
fn prove_u64_const(n: u64, venv_name: &str) -> SymVal {
    let bn = BigNat::from_u64(n);
    SymVal::Num(SymNum {
        term: n.to_string(),
        bounds: Bounds {
            lo: bn.clone(),
            hi: bn.clone(),
            lo_proof: format!("Nat.le_refl {n}"),
            hi_proof: format!("Nat.le_refl {n}"),
        },
        eval: format!("num_const {venv_name} {n} (by decide)"),
        shape: NumShape::Const(bn),
    })
}

/// Prove a modular call expression by evaluating its arguments left-to-right
/// and invoking `emit_modular_call`; called by `prove_expr`.
///
/// Topic: modular universal proof generation
fn prove_call(
    callee: usize,
    args: &[IrExpr],
    span: Span,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: ProofState,
    emit: (&str, &mut String),
    cont: &ExprCont<'_>,
) -> Result<(), Diagnostic> {
    let helper = helpers
        .get(callee)
        .and_then(|h| h.as_ref())
        .ok_or_else(|| {
            scope(
                span,
                "modular call must target an earlier universally verified helper",
            )
        })?;
    let call_ctx = CallArgsCtx { args, helpers };
    prove_call_args(
        &call_ctx,
        0,
        Vec::new(),
        state,
        emit.0,
        emit.1,
        &|mut st, av, ind, buf| emit_modular_call(helper, av, span, &mut st, ind, buf, cont),
    )
}

/// Continuation-passing symbolic proof builder over an executable `IrExpr`.
/// Splits path-sensitively on `If`, short-circuit `And`/`Or`, steps through `Let`,
/// and applies `guard_modular_num`/`guard_modular_bool` on modular `Call` sites.
///
/// Topic: modular universal proof generation
pub(super) fn prove_expr(
    expr: &IrExpr,
    helpers: &[Option<VerifiedHelper<'_>>],
    state: ProofState,
    indent: &str,
    out: &mut String,
    cont: &ExprCont<'_>,
) -> Result<(), Diagnostic> {
    match &expr.kind {
        IrExprKind::U64(n) => {
            let val = prove_u64_const(*n, &state.venv_name);
            cont(state, val, indent, out)
        }
        IrExprKind::Bool(b) => {
            let val = SymVal::Bool(SymBool {
                term: b.to_string(),
                eval: format!("bool_const {} {b}", state.venv_name),
                known: Some((*b, "rfl".into())),
                pred: PredShape::Const(*b),
            });
            cont(state, val, indent, out)
        }
        IrExprKind::Var(idx) => {
            let val = prove_var(*idx, expr.span, &state)?;
            cont(state, val, indent, out)
        }
        IrExprKind::Not(inner) => {
            prove_expr(inner, helpers, state, indent, out, &|st, v, ind, buf| {
                let SymVal::Bool(b) = v else {
                    return Err(scope(expr.span, "negation requires Bool"));
                };
                let known = b
                    .known
                    .map(|(bv, p)| (!bv, format!("congrArg (fun x => !x) ({p})")));
                let res = SymVal::Bool(SymBool {
                    term: format!("(!({}))", b.term),
                    eval: format!("bool_not ({})", b.eval),
                    known,
                    pred: PredShape::Not(Box::new(b.pred)),
                });
                cont(st, res, ind, buf)
            })
        }
        IrExprKind::Binary(op @ (Op::And | Op::Or), left, right) => prove_short_circuit(
            *op,
            (left, right),
            expr.span,
            helpers,
            state,
            (indent, out),
            cont,
        ),
        IrExprKind::Binary(op, left, right) => {
            prove_expr(left, helpers, state, indent, out, &|st1, lv, ind1, buf1| {
                prove_expr(right, helpers, st1, ind1, buf1, &|st2, rv, ind2, buf2| {
                    let res = eval_exec_binary_vals(*op, lv.clone(), rv, expr.span, &st2)?;
                    cont(st2, res, ind2, buf2)
                })
            })
        }
        IrExprKind::If(cond, yes, no) => prove_if(
            (cond, yes, no),
            expr.span,
            helpers,
            state,
            indent,
            out,
            cont,
        ),
        IrExprKind::Let { value, body } => {
            prove_let(value, body, helpers, state, indent, out, cont)
        }
        IrExprKind::Call { callee, args } => prove_call(
            *callee,
            args,
            expr.span,
            helpers,
            state,
            (indent, out),
            cont,
        ),
    }
}

/// Evaluate a list of call arguments left-to-right in CPS style; called by `prove_expr`.
///
/// Topic: modular universal proof generation
fn prove_call_args(
    ctx: &CallArgsCtx<'_>,
    idx: usize,
    acc: Vec<SymVal>,
    state: ProofState,
    indent: &str,
    out: &mut String,
    cont: &ArgsCont<'_>,
) -> Result<(), Diagnostic> {
    if idx >= ctx.args.len() {
        return cont(state, acc, indent, out);
    }
    prove_expr(
        &ctx.args[idx],
        ctx.helpers,
        state,
        indent,
        out,
        &|st, v, ind, buf| {
            let mut next = acc.clone();
            next.push(v);
            prove_call_args(ctx, idx + 1, next, st, ind, buf, cont)
        },
    )
}

/// Emit Lean bindings for all evaluated call arguments with `num_eval_shift`/`bool_eval_shift`;
/// called by `emit_modular_call`.
///
/// Topic: modular universal proof generation
fn emit_call_arg_bindings(
    arg_vals: &[SymVal],
    state: &mut ProofState,
    indent: &str,
    out: &mut String,
) -> PreparedCallArgs {
    let mut arg_fin_names = Vec::with_capacity(arg_vals.len());
    let mut arg_val_terms = Vec::with_capacity(arg_vals.len());
    let mut arg_spec_terms = Vec::with_capacity(arg_vals.len());
    let mut arg_eq_names = Vec::with_capacity(arg_vals.len());

    for (j, val) in arg_vals.iter().enumerate() {
        let heq = state.fresh("harg");
        let mid = arg_val_terms
            .iter()
            .rev()
            .cloned()
            .collect::<Vec<_>>()
            .join(", ");
        match val {
            SymVal::Num(n) => {
                let n = state.refresh_num(n);
                let hlt = state.fresh("harglt");
                let fin_name = state.fresh("carg");
                let eval_term = if j == 0 {
                    n.eval.clone()
                } else {
                    format!("num_eval_shift (mid := [{mid}]) ({})", n.eval)
                };
                out.push_str(&format!(
                    "{indent}obtain ⟨{hlt}, {heq}⟩ := ({eval_term})\n\
                     {indent}let {fin_name} : Fin limit := ⟨{}, {hlt}⟩\n",
                    n.term
                ));
                arg_fin_names.push(fin_name.clone());
                arg_val_terms.push(format!("Value.num {fin_name}"));
                arg_spec_terms.push(format!("SpecValue.num ({})", n.term));
            }
            SymVal::Bool(b) => {
                let eval_term = if j == 0 {
                    b.eval.clone()
                } else {
                    format!("bool_eval_shift (mid := [{mid}]) ({})", b.eval)
                };
                out.push_str(&format!(
                    "{indent}have {heq} : evalIn _ _ = .ok (.boolean ({})) := ({eval_term})\n",
                    b.term
                ));
                arg_fin_names.push(format!("({})", b.term));
                arg_val_terms.push(format!("Value.boolean ({})", b.term));
                arg_spec_terms.push(format!("SpecValue.boolean ({})", b.term));
            }
        }
        arg_eq_names.push(heq);
    }

    PreparedCallArgs {
        rev_senv_vals: arg_vals.iter().rev().cloned().collect(),
        rev_val_list: arg_val_terms
            .iter()
            .rev()
            .cloned()
            .collect::<Vec<_>>()
            .join(", "),
        rev_spec_list: arg_spec_terms
            .iter()
            .rev()
            .cloned()
            .collect::<Vec<_>>()
            .join(", "),
        rev_call_args: arg_fin_names
            .iter()
            .rev()
            .cloned()
            .collect::<Vec<_>>()
            .join(" "),
        arg_eq_names,
    }
}

/// Bind the symbolic result of a modular call, learn facts from its verified
/// postcondition, and return the refreshed `SymVal`; called by `emit_modular_call`.
///
/// Topic: modular universal proof generation
fn bind_call_result_and_post(
    helper: &VerifiedHelper<'_>,
    call_out: (String, String, &str, &str),
    rev_senv_vals: Vec<SymVal>,
    state: &mut ProofState,
    emit: (&str, &mut String),
) -> SymVal {
    let (res_name, wrapped_eval, csenv, hpost_name) = call_out;
    let (indent, out) = emit;
    let cpost_senv = state.fresh("cpost");
    let res_sym = match helper.func.result {
        Type::U64 => {
            let term = format!("{res_name}.val");
            let slot_id = state.slots.len();
            let bounds = Bounds {
                lo: BigNat::zero(),
                hi: u64_max(),
                lo_proof: format!("Nat.zero_le {term}"),
                hi_proof: format!("Nat.le_of_lt_succ {res_name}.isLt"),
            };
            state.slots.push(VarSlot {
                term: term.clone(),
                bounds: bounds.clone(),
            });
            out.push_str(&format!(
                "{indent}let {cpost_senv} : List SpecValue := .num {term} :: {csenv}\n"
            ));
            SymVal::Num(SymNum {
                term,
                bounds,
                eval: wrapped_eval,
                shape: NumShape::Slot(slot_id),
            })
        }
        Type::Bool => {
            out.push_str(&format!(
                "{indent}let {cpost_senv} : List SpecValue := .boolean {res_name} :: {csenv}\n"
            ));
            SymVal::Bool(SymBool {
                term: res_name.clone(),
                eval: wrapped_eval,
                known: None,
                pred: PredShape::BoolTerm(res_name),
            })
        }
    };

    let mut post_vals = Vec::with_capacity(rev_senv_vals.len() + 1);
    post_vals.push(res_sym.clone());
    post_vals.extend(rev_senv_vals);
    if let Ok(SymVal::Bool(post_b)) =
        eval_spec_expr(&helper.func.ensures, &cpost_senv, &post_vals, state)
    {
        let hpt = state.fresh("hcpt");
        out.push_str(&format!(
            "{indent}have {hpt} : {} = true := pre_true ({}) {hpost_name}\n",
            post_b.term, post_b.eval
        ));
        state.learn_pred(&post_b.pred, true, &hpt, indent, out);
    }

    match res_sym {
        SymVal::Num(n) => SymVal::Num(state.refresh_num(&n)),
        SymVal::Bool(b) => {
            let known = state.known_bool(&b.term);
            SymVal::Bool(SymBool { known, ..b })
        }
    }
}

/// Emit a modular callee invocation using `guard_modular_num` / `guard_modular_bool`:
/// proves the callee precondition, invokes only the callee's verified theorem
/// (`helper{c}_ok`), extracts callee postcondition facts about the fresh call result,
/// and wraps the call's argument `letIn` chain with `evalIn_shift`.
///
/// Topic: modular universal proof generation
fn emit_modular_call(
    helper: &VerifiedHelper<'_>,
    arg_vals: Vec<SymVal>,
    span: Span,
    state: &mut ProofState,
    indent: &str,
    out: &mut String,
    cont: &ExprCont<'_>,
) -> Result<(), Diagnostic> {
    let caller_venv = state.venv_name.clone();
    let prepared = emit_call_arg_bindings(&arg_vals, state, indent, out);
    let csenv = state.fresh("csenv");
    out.push_str(&format!(
        "{indent}let {csenv} : List SpecValue := [{}]\n",
        prepared.rev_spec_list
    ));
    let (pre_eval, pre_truth) = prove_spec_true(
        &helper.func.requires,
        &csenv,
        &prepared.rev_senv_vals,
        state,
    )
    .map_err(|e| {
        range(
            span,
            format!(
                "cannot prove precondition of callee '{}': {}",
                helper.func.name, e.message
            ),
        )
    })?;
    let hpre = state.fresh("hcpre");
    out.push_str(&format!(
        "{indent}have {hpre} : specEval {csenv} helper{}_pre = .ok (.boolean true) := spec_true ({pre_eval}) ({pre_truth})\n",
        helper.helper_index
    ));
    let callee_spec_app = if prepared.rev_call_args.is_empty() {
        format!("helper{}_ok", helper.helper_index)
    } else {
        format!(
            "(helper{}_ok {})",
            helper.helper_index, prepared.rev_call_args
        )
    };
    let hspec = state.fresh("hcspec");
    let res_name = state.fresh("cres");
    let heval_name = state.fresh("hceval");
    let hpost_name = state.fresh("hcpost");
    let (guard_lemma, let_lemma) = match helper.func.result {
        Type::U64 => ("guard_modular_num", "num_let_from_eq"),
        Type::Bool => ("guard_modular_bool", "bool_let_from_eq"),
    };
    out.push_str(&format!(
        "{indent}have {hspec} := {callee_spec_app}\n\
         {indent}obtain ⟨{res_name}, {heval_name}, {hpost_name}⟩ := {guard_lemma} \
         (args := [{}]) (caller := {caller_venv}) \
         {hspec}.1 {hspec}.2.1 {hspec}.2.2.1 {hpre} {hspec}.2.2.2.2\n",
        prepared.rev_val_list
    ));
    let mut wrapped_eval = heval_name;
    for heq in prepared.arg_eq_names.iter().rev() {
        wrapped_eval = format!("{let_lemma} {heq} ({wrapped_eval})");
    }
    let final_res = bind_call_result_and_post(
        helper,
        (res_name, wrapped_eval, &csenv, &hpost_name),
        prepared.rev_senv_vals,
        state,
        (indent, out),
    );
    cont(state.clone(), final_res, indent, out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    /// Build a minimal empty `ProofState` for executable proof-builder tests.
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

    /// Construct a constant `SymNum` for testing binary evaluators.
    ///
    /// Topic: tests
    fn sym_num(v: u64) -> SymVal {
        let bn = BigNat::from_u64(v);
        SymVal::Num(SymNum {
            term: v.to_string(),
            bounds: Bounds {
                lo: bn.clone(),
                hi: bn.clone(),
                lo_proof: format!("Nat.le_refl {v}"),
                hi_proof: format!("Nat.le_refl {v}"),
            },
            eval: format!("hnum_{v}"),
            shape: NumShape::Const(bn),
        })
    }

    /// Construct a symbolic `SymBool` for testing equality and branch wrappers.
    ///
    /// Topic: tests
    fn sym_bool(term: &str) -> SymBool {
        SymBool {
            term: term.into(),
            eval: format!("hbool_{term}"),
            known: None,
            pred: PredShape::BoolTerm(term.into()),
        }
    }

    /// Verify `prove_var`, `eval_exec_binary_vals`, and `wrap_if_branch_val`
    /// emit expected proof terms and reject out-of-bounds or mismatched types.
    ///
    /// Topic: tests
    #[test]
    fn prove_var_binary_and_if_wrapper() {
        let sp = Span { start: 0, end: 0 };
        let mut st = empty_state();
        st.env.push(sym_num(5));
        st.env.push(SymVal::Bool(sym_bool("flag")));
        assert!(matches!(prove_var(0, sp, &st).unwrap(), SymVal::Num(_)));
        assert!(matches!(prove_var(1, sp, &st).unwrap(), SymVal::Bool(_)));
        assert_eq!(
            prove_var(2, sp, &st).err().unwrap().code,
            "E_UNIVERSAL_SCOPE"
        );

        let ord = eval_exec_binary_vals(Op::Lt, sym_num(2), sym_num(3), sp, &st).unwrap();
        assert!(matches!(ord, SymVal::Bool(b) if b.eval.starts_with("bool_lt")));
        let beq = eval_exec_binary_vals(
            Op::Eq,
            SymVal::Bool(sym_bool("p")),
            SymVal::Bool(sym_bool("q")),
            sp,
            &st,
        )
        .unwrap();
        assert!(matches!(beq, SymVal::Bool(b) if b.eval.starts_with("bool_eq_bool")));
        assert_eq!(
            eval_exec_binary_vals(Op::Eq, sym_num(1), SymVal::Bool(sym_bool("p")), sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_SCOPE"
        );
        assert_eq!(
            eval_exec_binary_vals(Op::And, sym_num(1), sym_num(2), sp, &st)
                .err()
                .unwrap()
                .code,
            "E_UNIVERSAL_SCOPE"
        );

        let wrapped = wrap_if_branch_val(&sym_bool("c"), sym_num(7), true, "hc");
        assert!(matches!(wrapped, SymVal::Num(n) if n.eval.starts_with("num_choose_true")));
        let wrapped_b =
            wrap_if_branch_val(&sym_bool("c"), SymVal::Bool(sym_bool("r")), false, "hc");
        assert!(matches!(wrapped_b, SymVal::Bool(b) if b.eval.starts_with("bool_choose_false")));
    }

    /// Verify `prove_expr` handles short-circuit `false && (1 / 0 == 0)`, `let`
    /// bindings, and rejects calls targeting unverified helpers.
    ///
    /// Topic: tests
    #[test]
    fn prove_expr_short_circuits_and_rejects_unverified_call() {
        let sp = Span { start: 0, end: 0 };
        let sc = IrExpr {
            kind: IrExprKind::Binary(
                Op::And,
                Box::new(IrExpr {
                    kind: IrExprKind::Bool(false),
                    ty: Type::Bool,
                    span: sp,
                }),
                Box::new(IrExpr {
                    kind: IrExprKind::Binary(
                        Op::Eq,
                        Box::new(IrExpr {
                            kind: IrExprKind::Binary(
                                Op::Div,
                                Box::new(IrExpr {
                                    kind: IrExprKind::U64(1),
                                    ty: Type::U64,
                                    span: sp,
                                }),
                                Box::new(IrExpr {
                                    kind: IrExprKind::U64(0),
                                    ty: Type::U64,
                                    span: sp,
                                }),
                            ),
                            ty: Type::U64,
                            span: sp,
                        }),
                        Box::new(IrExpr {
                            kind: IrExprKind::U64(0),
                            ty: Type::U64,
                            span: sp,
                        }),
                    ),
                    ty: Type::Bool,
                    span: sp,
                }),
            ),
            ty: Type::Bool,
            span: sp,
        };
        let seen = RefCell::new(None);
        let mut out = String::new();
        prove_expr(&sc, &[], empty_state(), "  ", &mut out, &|_, val, _, _| {
            *seen.borrow_mut() = Some(matches!(val, SymVal::Bool(b) if b.term == "false"));
            Ok(())
        })
        .unwrap();
        assert_eq!(*seen.borrow(), Some(true));

        let bad_call = IrExpr {
            kind: IrExprKind::Call {
                callee: 0,
                args: Vec::new(),
            },
            ty: Type::U64,
            span: sp,
        };
        let err = prove_expr(
            &bad_call,
            &[],
            empty_state(),
            "  ",
            &mut out,
            &|_, _, _, _| Ok(()),
        )
        .unwrap_err();
        assert_eq!(err.code, "E_UNIVERSAL_SCOPE");
    }
}
