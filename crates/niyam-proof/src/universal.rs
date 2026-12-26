//! A conservative, axiom-free interval proof generator for numeric helpers.
//! It does not accept a Rust-calculated range as proof: every bound is rebuilt
//! as a Lean proof term using the model's checked-evaluation lemmas.
use niyam_syntax::{Diagnostic, Expr, ExprKind, Function, Op, Type};

#[derive(Clone)]
struct Bounds {
    lo: u64,
    hi: u64,
    lo_proof: String,
    hi_proof: String,
}
#[derive(Clone)]
struct Numeric {
    term: String,
    bounds: Bounds,
    evaluation: String,
}
struct Predicate {
    term: String,
    evaluation: String,
    truth: String,
}

fn scope(e: &Expr, message: &str) -> Diagnostic {
    Diagnostic::new("E_UNIVERSAL_SCOPE", e.span, message)
}
fn range(e: &Expr, message: &str) -> Diagnostic {
    Diagnostic::new("E_UNIVERSAL_RANGE", e.span, message)
}
fn relation(op: Op) -> Option<(&'static str, &'static str)> {
    match op {
        Op::Lt => Some(("<", "spec_lt")),
        Op::Le => Some(("≤", "spec_le")),
        Op::Gt => Some((">", "spec_gt")),
        Op::Ge => Some(("≥", "spec_ge")),
        Op::Eq => Some(("=", "spec_eq")),
        _ => None,
    }
}

struct PreBuilder<'a> {
    names: &'a [String],
    bounds: Vec<Bounds>,
    assumptions: String,
    next: usize,
}
impl PreBuilder<'_> {
    fn predicate(&mut self, e: &Expr, truth: &str) -> Result<(String, String), Diagnostic> {
        match &e.kind {
            ExprKind::Bool(true) => Ok(("true".into(), "spec_bool_const senv true".into())),
            ExprKind::Binary(Op::And, left, right) => {
                let (l, lp) = self.predicate(left, &format!("and_left ({truth})"))?;
                let (r, rp) = self.predicate(right, &format!("and_right ({truth})"))?;
                Ok((format!("({l} && {r})"), format!("spec_and ({lp}) ({rp})")))
            }
            ExprKind::Binary(op, left, right) => {
                let Some((symbol, lemma)) = relation(*op) else {
                    return Err(scope(
                        e,
                        "precondition supports only conjunctions of parameter/literal bounds",
                    ));
                };
                let (ExprKind::Name(name), ExprKind::Number(k)) = (&left.kind, &right.kind) else {
                    return Err(scope(
                        e,
                        "precondition bound must be parameter compared with a U64 literal",
                    ));
                };
                let index = self
                    .names
                    .iter()
                    .position(|n| n == name)
                    .ok_or_else(|| scope(e, "unknown parameter"))?;
                let term = format!("a{index}.val");
                let proposition = format!("{term} {symbol} {k}");
                let h = format!("bound{}", self.next);
                self.next += 1;
                self.assumptions.push_str(&format!(
                    "  have {h} : {proposition} := of_decide_eq_true ({truth})\n"
                ));
                let b = &mut self.bounds[index];
                let (lo, hi) = match op {
                    Op::Lt => (
                        None,
                        Some((
                            k.checked_sub(1)
                                .ok_or_else(|| range(e, "unsatisfiable upper bound"))?,
                            format!("Nat.le_of_lt_succ {h}"),
                        )),
                    ),
                    Op::Le => (None, Some((*k, h.clone()))),
                    Op::Gt => (
                        Some((
                            k.checked_add(1)
                                .ok_or_else(|| range(e, "unsatisfiable lower bound"))?,
                            format!("Nat.succ_le_of_lt {h}"),
                        )),
                        None,
                    ),
                    Op::Ge => (Some((*k, h.clone())), None),
                    Op::Eq => (
                        Some((*k, format!("Nat.le_of_eq {h}.symm"))),
                        Some((*k, format!("Nat.le_of_eq {h}"))),
                    ),
                    _ => return Err(scope(e, "unsupported bound comparison")),
                };
                if let Some((value, proof)) = lo.filter(|(value, _)| *value > b.lo) {
                    b.lo = value;
                    b.lo_proof = proof;
                }
                if let Some((value, proof)) = hi.filter(|(value, _)| *value < b.hi) {
                    b.hi = value;
                    b.hi_proof = proof;
                }
                if b.lo > b.hi {
                    return Err(range(e, "contradictory parameter bounds"));
                }
                Ok((
                    format!("(decide ({proposition}))"),
                    format!(
                        "{lemma} (spec_num_var senv {index} {term} rfl) (spec_num_const senv {k})"
                    ),
                ))
            }
            _ => Err(scope(e, "unsupported or false universal precondition")),
        }
    }
}

fn constant(n: u64, spec: bool) -> Numeric {
    Numeric {
        term: n.to_string(),
        bounds: Bounds {
            lo: n,
            hi: n,
            lo_proof: format!("Nat.le_refl {n}"),
            hi_proof: format!("Nat.le_refl {n}"),
        },
        evaluation: if spec {
            format!("spec_num_const postenv {n}")
        } else {
            format!("num_const venv {n} (by decide)")
        },
    }
}

fn numeric(
    e: &Expr,
    names: &[String],
    values: &[Numeric],
    spec: bool,
) -> Result<Numeric, Diagnostic> {
    match &e.kind {
        ExprKind::Number(n) => Ok(constant(*n, spec)),
        ExprKind::Name(name) => {
            let index = names
                .iter()
                .position(|n| n == name)
                .ok_or_else(|| scope(e, "unknown numeric binding"))?;
            Ok(values[index].clone())
        }
        ExprKind::Binary(op @ (Op::Add | Op::Sub | Op::Mul), a, b) => {
            let a = numeric(a, names, values, spec)?;
            let b = numeric(b, names, values, spec)?;
            let (x, y) = (&a.bounds, &b.bounds);
            let (symbol, lemma, lo, hi, lp, hp, sub) = match op {
                Op::Add => (
                    "+",
                    "add",
                    x.lo.checked_add(y.lo),
                    x.hi.checked_add(y.hi),
                    format!("Nat.add_le_add ({}) ({})", x.lo_proof, y.lo_proof),
                    format!("Nat.add_le_add ({}) ({})", x.hi_proof, y.hi_proof),
                    None,
                ),
                Op::Mul => (
                    "*",
                    "mul",
                    x.lo.checked_mul(y.lo),
                    x.hi.checked_mul(y.hi),
                    format!("Nat.mul_le_mul ({}) ({})", x.lo_proof, y.lo_proof),
                    format!("Nat.mul_le_mul ({}) ({})", x.hi_proof, y.hi_proof),
                    None,
                ),
                Op::Sub => {
                    if y.hi > x.lo {
                        return Err(range(
                            e,
                            "cannot prove subtraction nonnegative for all permitted inputs",
                        ));
                    }
                    let nonnegative = format!(
                        "Nat.le_trans ({}) (Nat.le_trans (by decide : {} ≤ {}) ({}))",
                        y.hi_proof, y.hi, x.lo, x.lo_proof
                    );
                    (
                        "-",
                        "sub",
                        Some(0),
                        Some(x.hi),
                        format!("Nat.zero_le ({} - {})", a.term, b.term),
                        format!(
                            "Nat.le_trans (Nat.sub_le {} {}) ({})",
                            a.term, b.term, x.hi_proof
                        ),
                        Some(nonnegative),
                    )
                }
                _ => return Err(scope(e, "unsupported numeric operator")),
            };
            let lo = lo.ok_or_else(|| range(e, "numeric interval exceeds supported U64 bound"))?;
            let hi = hi.ok_or_else(|| {
                range(
                    e,
                    "cannot prove arithmetic fits U64 for all permitted inputs",
                )
            })?;
            let term = format!("({} {symbol} {})", a.term, b.term);
            let mut evaluation = format!(
                "{}_{lemma} ({}) ({})",
                if spec { "spec" } else { "num" },
                a.evaluation,
                b.evaluation
            );
            if let Some(sub) = sub {
                evaluation.push_str(&format!(" ({sub})"));
            }
            if !spec {
                evaluation.push_str(&format!(
                    " (Nat.lt_of_le_of_lt ({hp}) (by decide : {hi} < limit))"
                ));
            }
            Ok(Numeric {
                term,
                bounds: Bounds {
                    lo,
                    hi,
                    lo_proof: lp,
                    hi_proof: hp,
                },
                evaluation,
            })
        }
        _ => Err(scope(
            e,
            "universal helper body/post arithmetic supports only literals, parameters, +, -, *",
        )),
    }
}

fn comparison_proof(e: &Expr, op: Op, a: &Numeric, b: &Numeric) -> Result<String, Diagnostic> {
    let le = |a: &Numeric, b: &Numeric, strict| {
        let (x, y) = (&a.bounds, &b.bounds);
        if strict {
            if x.hi >= y.lo {
                return None;
            }
            Some(format!(
                "Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt ({}) (by decide : {} < {})) ({})",
                x.hi_proof, x.hi, y.lo, y.lo_proof
            ))
        } else {
            if x.hi > y.lo {
                return None;
            }
            Some(format!(
                "Nat.le_trans ({}) (Nat.le_trans (by decide : {} ≤ {}) ({}))",
                x.hi_proof, x.hi, y.lo, y.lo_proof
            ))
        }
    };
    let proof = match op {
        Op::Eq if a.term == b.term => Some(format!("(rfl : {} = {})", a.term, b.term)),
        Op::Eq => match (le(a, b, false), le(b, a, false)) {
            (Some(p), Some(q)) => Some(format!("Nat.le_antisymm ({p}) ({q})")),
            _ => None,
        },
        Op::Lt => le(a, b, true),
        Op::Le => le(a, b, false),
        Op::Gt => le(b, a, true),
        Op::Ge => le(b, a, false),
        _ => None,
    };
    proof.ok_or_else(|| {
        range(
            e,
            "postcondition not established by the supported universal proof fragment",
        )
    })
}

fn post_predicate(e: &Expr, names: &[String], values: &[Numeric]) -> Result<Predicate, Diagnostic> {
    match &e.kind {
        ExprKind::Bool(true) => Ok(Predicate {
            term: "true".into(),
            evaluation: "spec_bool_const postenv true".into(),
            truth: "rfl".into(),
        }),
        ExprKind::Binary(Op::And, a, b) => {
            let a = post_predicate(a, names, values)?;
            let b = post_predicate(b, names, values)?;
            Ok(Predicate {
                term: format!("({} && {})", a.term, b.term),
                evaluation: format!("spec_and ({}) ({})", a.evaluation, b.evaluation),
                truth: format!("and_intro ({}) ({})", a.truth, b.truth),
            })
        }
        ExprKind::Binary(op, a, b) => {
            let (symbol, lemma) =
                relation(*op).ok_or_else(|| scope(e, "unsupported postcondition comparison"))?;
            let a = numeric(a, names, values, true)?;
            let b = numeric(b, names, values, true)?;
            let proposition = format!("{} {symbol} {}", a.term, b.term);
            let h = comparison_proof(e, *op, &a, &b)?;
            Ok(Predicate {
                term: format!("(decide ({proposition}))"),
                evaluation: format!("{lemma} ({}) ({})", a.evaluation, b.evaluation),
                truth: format!("decide_eq_true (show {proposition} from {h})"),
            })
        }
        _ => Err(scope(e, "unsupported or false universal postcondition")),
    }
}

/// Generate a closed Lean theorem quantifying over every Fin (2^64) input.
/// No proof search result or host numeric comparison is trusted as evidence.
pub(super) fn generate(f: &Function, index: usize) -> Result<String, Diagnostic> {
    if f.params.is_empty()
        || f.params.iter().any(|(_, _, t)| *t != Type::U64)
        || f.result != Type::U64
        || !f.body.bindings.is_empty()
    {
        return Err(scope(
            &f.body.result,
            "universal helper requires one or more U64 parameters, U64 result, arithmetic-only expression body",
        ));
    }
    let names: Vec<_> = f.params.iter().rev().map(|(n, _, _)| n.clone()).collect();
    let mut pb = PreBuilder {
        names: &names,
        bounds: names
            .iter()
            .enumerate()
            .map(|(i, _)| Bounds {
                lo: 0,
                hi: u64::MAX,
                lo_proof: format!("Nat.zero_le a{i}.val"),
                hi_proof: format!("Nat.le_of_lt_succ a{i}.isLt"),
            })
            .collect(),
        assumptions: String::new(),
        next: 0,
    };
    let (pre_term, pre_eval) = if let Some(pre) = &f.requires {
        pb.predicate(pre, "pre_h")?
    } else {
        ("true".into(), "spec_bool_const senv true".into())
    };
    let values: Vec<_> = pb
        .bounds
        .iter()
        .enumerate()
        .map(|(i, b)| Numeric {
            term: format!("a{i}.val"),
            bounds: b.clone(),
            evaluation: format!("num_var venv {i} a{i} rfl"),
        })
        .collect();
    let body = numeric(&f.body.result, &names, &values, false)?;
    let mut post_names = vec!["result".to_owned()];
    post_names.extend(names.clone());
    let mut post_values = vec![Numeric {
        term: body.term.clone(),
        bounds: body.bounds.clone(),
        evaluation: format!("spec_num_var postenv 0 {} rfl", body.term),
    }];
    post_values.extend(values.iter().enumerate().map(|(i, n)| Numeric {
        term: n.term.clone(),
        bounds: n.bounds.clone(),
        evaluation: format!("spec_num_var postenv {} {} rfl", i + 1, n.term),
    }));
    let post = if let Some(post) = &f.ensures {
        post_predicate(post, &post_names, &post_values)?
    } else {
        Predicate {
            term: "true".into(),
            evaluation: "spec_bool_const postenv true".into(),
            truth: "rfl".into(),
        }
    };
    let lowerbody = super::lower_block(&f.body, &names)?;
    let default = "(Expr.boolean true)".to_owned();
    let lowerpre = f
        .requires
        .as_ref()
        .map(|x| super::lower(x, &names))
        .transpose()?
        .unwrap_or_else(|| default.clone());
    let lowerpost = f
        .ensures
        .as_ref()
        .map(|x| super::lower(x, &post_names))
        .transpose()?
        .unwrap_or(default);
    let binders = (0..names.len())
        .map(|i| format!("(a{i} : Fin limit)"))
        .collect::<Vec<_>>()
        .join(" ");
    let intro = (0..names.len())
        .map(|i| format!("a{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    let vals = (0..names.len())
        .map(|i| format!("Value.num a{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let specs = (0..names.len())
        .map(|i| format!("SpecValue.num a{i}.val"))
        .collect::<Vec<_>>()
        .join(", ");
    let types = vec!["Ty.num"; names.len()].join(", ");
    let mut posttypes = vec!["Ty.num"];
    posttypes.extend(vec!["Ty.num"; names.len()]);
    let posttypes = posttypes.join(", ");
    let body_n = &body.term;
    let body_eval = &body.evaluation;
    let assumptions = &pb.assumptions;
    let post_term = &post.term;
    let post_eval = &post.evaluation;
    let post_truth = &post.truth;
    let pre_h = if pb.next == 0 {
        String::new()
    } else {
        "    have pre_h := pre_true pre_eq hpre\n".to_owned()
    };
    // Types and expression evaluation refer to the very AST used at calls.
    Ok(format!(
        r#"
def helper{index}_body : Expr := {lowerbody}
def helper{index}_pre : Expr := {lowerpre}
def helper{index}_post : Expr := {lowerpost}
def helper{index}_spec : Prop :=
  ∀ {binders},
    typeOf [{types}] helper{index}_body = some Ty.num ∧
    typeOf [{types}] helper{index}_pre = some Ty.boolean ∧
    typeOf [{posttypes}] helper{index}_post = some Ty.boolean ∧
    (∃ b : Bool, specEval [{specs}] helper{index}_pre = .ok (.boolean b)) ∧
    (specEval [{specs}] helper{index}_pre = .ok (.boolean true) →
      ∃ n : Fin limit, evalIn [{vals}] helper{index}_body = .ok (.num n) ∧
      specEval (.num n.val :: [{specs}]) helper{index}_post = .ok (.boolean true))
theorem helper{index}_ok : helper{index}_spec := by
  intro {intro}
  let venv : List Value := [{vals}]
  let senv : List SpecValue := [{specs}]
  have pre_eq : SpecBool senv helper{index}_pre {pre_term} := {pre_eval}
  refine ⟨rfl, rfl, rfl, ⟨_, pre_eq⟩, ?_⟩
  intro hpre
{pre_h}{assumptions}  have result_ok : NumEval venv helper{index}_body {body_n} := {body_eval}
  obtain ⟨hr, hresult⟩ := result_ok
  let postenv : List SpecValue := .num {body_n} :: senv
  have post_eq : SpecBool postenv helper{index}_post {post_term} := {post_eval}
  exact ⟨⟨{body_n}, hr⟩, hresult, spec_true post_eq ({post_truth})⟩
"#
    )
    .replace("    have pre_h", "  have pre_h"))
}
