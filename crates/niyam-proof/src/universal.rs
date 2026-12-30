//! Constructive, axiom-free universal proof generator over canonical typed IR.
//!
//! Every interval bound, relational fact, branch guard, short-circuit guard,
//! modular callee obligation, and postcondition is emitted as an explicit Lean 4
//! proof term checked independently by the pinned Lean kernel. Host interval
//! computation only proposes proof terms and is never trusted as evidence.
mod arith;
mod prove;
mod spec;
mod state;

use niyam_core::{IrFunction, IrProgram};
use niyam_eval::BigNat;
use niyam_syntax::{Diagnostic, Op, Span, Type};

use spec::{emit_guarded_pre_and_body, emit_pre_defined, prove_body_and_post};

/// Maximum nested path-sensitive branch splits admitted in one helper proof to
/// keep generated proof size and Lean checker work strictly bounded.
///
/// Topic: modular universal proof generation
const MAX_BRANCH_SPLITS: usize = 6;

/// Inclusive natural-number interval `[lo, hi]` with explicit Lean 4 proof terms
/// justifying `lo ≤ term` and `term ≤ hi`.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct Bounds {
    lo: BigNat,
    hi: BigNat,
    lo_proof: String,
    hi_proof: String,
}

/// Structural shape of a symbolic `Nat` term for lightweight axiom-free algebraic
/// and relational reasoning (e.g., `a / b ≤ a`, `a - b ≤ a`, `(x + c1) + c2 = x + (c1 + c2)`).
///
/// Topic: modular universal proof generation
#[derive(Clone)]
enum NumShape {
    Const(BigNat),
    /// Reference to a tracked variable slot (`slot_id`) in `ProofState::slots`.
    Slot(usize),
    AddConst {
        base_slot: Option<usize>,
        base_term: String,
        offset: BigNat,
        /// Optional proof equating `term` to `base_term + offset`.
        eq_proof: Option<String>,
    },
    DivOf {
        num_term: String,
        den_term: String,
    },
    SubOf {
        lhs_term: String,
        rhs_term: String,
    },
    Other,
}

/// Symbolic `Nat` value carrying its Lean term, proven interval bounds,
/// evaluation proof (`NumEval` or `SpecNum`), and optional structural shape.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct SymNum {
    term: String,
    bounds: Bounds,
    eval: String,
    shape: NumShape,
}

/// Lightweight logical structure tracked on a symbolic `Bool` value so branch
/// guards, short-circuit operators, preconditions, and callee postconditions
/// can refine bounds and relational facts.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
enum PredShape {
    Const(bool),
    BoolTerm(String),
    NumCmp {
        op: Op,
        lhs: Box<SymNum>,
        rhs: Box<SymNum>,
    },
    BoolEq {
        op: Op,
        lhs_term: String,
        rhs_term: String,
    },
    Not(Box<PredShape>),
    And(Box<PredShape>, Box<PredShape>),
    Or(Box<PredShape>, Box<PredShape>),
}

/// Symbolic `Bool` value carrying its Lean term, evaluation proof (`BoolEval` or
/// `SpecBool`), optional statically known value, and predicate structure.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct SymBool {
    term: String,
    eval: String,
    known: Option<(bool, String)>,
    pred: PredShape,
}

/// Symbolic value bound in a de Bruijn proof environment.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
enum SymVal {
    Num(SymNum),
    Bool(SymBool),
}

/// Recorded relational `Nat` fact (`lhs op rhs`) with its Lean proof identifier.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct RelFact {
    lhs: String,
    op: Op,
    rhs: String,
    proof: String,
}

/// Recorded equality alias `alias_term = target_term` (e.g., from a callee
/// postcondition `ensures result == x + 1`).
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct EqAlias {
    alias: String,
    target: String,
    proof: String,
    target_shape: NumShape,
}

/// Proven Boolean truth assignment (`term = value`) with its Lean proof term.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct BoolFact {
    term: String,
    value: bool,
    proof: String,
}

/// Tracked variable slot inside `ProofState` whose interval bounds can be tightened
/// by preconditions, branch guards, and callee postconditions.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct VarSlot {
    term: String,
    bounds: Bounds,
}

/// Context passed along each symbolic execution path inside a helper proof.
///
/// Topic: modular universal proof generation
#[derive(Clone)]
struct ProofState {
    venv_name: String,
    /// Current lexical de Bruijn environment (`env[0]` is innermost binding).
    env: Vec<SymVal>,
    /// Original parameter bindings in de Bruijn order (`senv0`).
    param_senv: Vec<SymVal>,
    /// Tracked numeric variable slots (parameters, let locals, call results).
    slots: Vec<VarSlot>,
    rel_facts: Vec<RelFact>,
    eq_aliases: Vec<EqAlias>,
    bool_facts: Vec<BoolFact>,
    next_id: usize,
    splits_remaining: usize,
}

/// Continuation type for path-sensitive symbolic proof generation.
///
/// Topic: modular universal proof generation
type ExprCont<'a> = dyn Fn(ProofState, SymVal, &str, &mut String) -> Result<(), Diagnostic> + 'a;

/// Continuation type for evaluating a slice of call arguments left-to-right.
///
/// Topic: modular universal proof generation
type ArgsCont<'a> =
    dyn Fn(ProofState, Vec<SymVal>, &str, &mut String) -> Result<(), Diagnostic> + 'a;

/// Metadata describing an already-verified callee helper for modular call proofs.
///
/// Topic: modular universal proof generation
pub(super) struct VerifiedHelper<'a> {
    pub func: &'a IrFunction,
    pub helper_index: usize,
}

/// Lean signature fragments for a helper function's universally quantified parameters;
/// produced by `init_helper_state`.
///
/// Topic: modular universal proof generation
struct HelperBinders {
    binders: Vec<String>,
    intros: Vec<String>,
    vals: Vec<String>,
    specs: Vec<String>,
    types: Vec<&'static str>,
}

/// Construct an `E_UNIVERSAL_SCOPE` diagnostic at `span`; called across prover helpers.
///
/// Topic: modular universal proof generation
fn scope(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new("E_UNIVERSAL_SCOPE", span, message)
}

/// Construct an `E_UNIVERSAL_RANGE` diagnostic at `span`; called across prover helpers.
///
/// Topic: modular universal proof generation
fn range(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new("E_UNIVERSAL_RANGE", span, message)
}

/// Return `u64::MAX` as a `BigNat` (`2^64 - 1`).
///
/// Topic: modular universal proof generation
fn u64_max() -> BigNat {
    BigNat::from_u64(u64::MAX)
}

/// Return `1` as a `BigNat`.
///
/// Topic: modular universal proof generation
fn big_one() -> BigNat {
    BigNat::from_u64(1)
}

/// Map a numeric comparison operator to its Lean relation symbol and spec lemma name.
///
/// Topic: modular universal proof generation
fn spec_num_rel(op: Op) -> Option<(&'static str, &'static str)> {
    match op {
        Op::Lt => Some(("<", "spec_lt")),
        Op::Le => Some(("≤", "spec_le")),
        Op::Gt => Some((">", "spec_gt")),
        Op::Ge => Some(("≥", "spec_ge")),
        Op::Eq => Some(("=", "spec_eq")),
        Op::Ne => Some(("≠", "spec_ne")),
        _ => None,
    }
}

/// Map a numeric comparison operator to its Lean relation symbol and executable lemma name.
///
/// Topic: modular universal proof generation
fn exec_num_rel(op: Op) -> Option<(&'static str, &'static str)> {
    match op {
        Op::Lt => Some(("<", "bool_lt")),
        Op::Le => Some(("≤", "bool_le")),
        Op::Gt => Some((">", "bool_gt")),
        Op::Ge => Some(("≥", "bool_ge")),
        Op::Eq => Some(("=", "bool_eq_num")),
        Op::Ne => Some(("≠", "bool_ne_num")),
        _ => None,
    }
}

/// Format a Lean `Ty` constructor for `ty`; called by `init_helper_state` and `format_helper_theorem`.
///
/// Topic: modular universal proof generation
fn lean_ty(ty: Type) -> &'static str {
    match ty {
        Type::U64 => "Ty.num",
        Type::Bool => "Ty.boolean",
    }
}

/// Initialize the symbolic `ProofState` and Lean quantifier binders for a helper's
/// reversed de Bruijn parameter list; called by `generate`.
///
/// Topic: modular universal proof generation
fn init_helper_state(rev_params: &[Type]) -> (ProofState, HelperBinders) {
    let mut state = ProofState {
        venv_name: "venv0".into(),
        env: Vec::with_capacity(rev_params.len()),
        param_senv: Vec::with_capacity(rev_params.len()),
        slots: Vec::new(),
        rel_facts: Vec::new(),
        eq_aliases: Vec::new(),
        bool_facts: Vec::new(),
        next_id: 0,
        splits_remaining: MAX_BRANCH_SPLITS,
    };
    let mut hb = HelperBinders {
        binders: Vec::with_capacity(rev_params.len()),
        intros: Vec::with_capacity(rev_params.len()),
        vals: Vec::with_capacity(rev_params.len()),
        specs: Vec::with_capacity(rev_params.len()),
        types: Vec::with_capacity(rev_params.len()),
    };

    for (i, ty) in rev_params.iter().enumerate() {
        hb.intros.push(format!("a{i}"));
        hb.types.push(lean_ty(*ty));
        let sym = match ty {
            Type::U64 => {
                hb.binders.push(format!("(a{i} : Fin limit)"));
                hb.vals.push(format!("Value.num a{i}"));
                hb.specs.push(format!("SpecValue.num a{i}.val"));
                let slot_id = state.slots.len();
                let bounds = Bounds {
                    lo: BigNat::zero(),
                    hi: u64_max(),
                    lo_proof: format!("Nat.zero_le a{i}.val"),
                    hi_proof: format!("Nat.le_of_lt_succ a{i}.isLt"),
                };
                state.slots.push(VarSlot {
                    term: format!("a{i}.val"),
                    bounds: bounds.clone(),
                });
                SymVal::Num(SymNum {
                    term: format!("a{i}.val"),
                    bounds,
                    eval: format!("num_var venv0 {i} a{i} rfl"),
                    shape: NumShape::Slot(slot_id),
                })
            }
            Type::Bool => {
                hb.binders.push(format!("(a{i} : Bool)"));
                hb.vals.push(format!("Value.boolean a{i}"));
                hb.specs.push(format!("SpecValue.boolean a{i}"));
                SymVal::Bool(SymBool {
                    term: format!("a{i}"),
                    eval: format!("bool_var venv0 {i} a{i} rfl"),
                    known: None,
                    pred: PredShape::BoolTerm(format!("a{i}")),
                })
            }
        };
        state.env.push(sym.clone());
        state.param_senv.push(sym);
    }
    (state, hb)
}

/// Format the complete Lean helper definition and theorem block; called by `generate`.
///
/// Topic: modular universal proof generation
fn format_helper_theorem(
    func: &IrFunction,
    helper_index: usize,
    lowered: (&str, &str, &str),
    hb: &HelperBinders,
    pre_def_lines: &str,
    body_lines: &str,
) -> String {
    let (lower_pre, lower_body, lower_post) = lowered;
    let ret_ty = lean_ty(func.result);
    let types_str = hb.types.join(", ");
    let mut post_types = vec![ret_ty];
    post_types.extend(hb.types.iter().copied());
    let post_types_str = post_types.join(", ");
    let vals_str = hb.vals.join(", ");
    let specs_str = hb.specs.join(", ");
    let forall_prefix = if hb.binders.is_empty() {
        String::new()
    } else {
        format!("∀ {},\n    ", hb.binders.join(" "))
    };
    let intro_line = if hb.intros.is_empty() {
        String::new()
    } else {
        format!("  intro {}\n", hb.intros.join(" "))
    };
    let pre_defined_witness = if pre_def_lines.contains("have pre_defined") {
        "pre_defined"
    } else {
        "⟨_, pre_eq⟩"
    };
    let res_clause = match func.result {
        Type::U64 => format!(
            "∃ n : Fin limit, evalIn [{vals_str}] helper{helper_index}_body = .ok (.num n) ∧\n      \
             specEval (.num n.val :: [{specs_str}]) helper{helper_index}_post = .ok (.boolean true)"
        ),
        Type::Bool => format!(
            "∃ r : Bool, evalIn [{vals_str}] helper{helper_index}_body = .ok (.boolean r) ∧\n      \
             specEval (.boolean r :: [{specs_str}]) helper{helper_index}_post = .ok (.boolean true)"
        ),
    };

    format!(
        r#"
def helper{helper_index}_body : Expr := {lower_body}
def helper{helper_index}_pre : Expr := {lower_pre}
def helper{helper_index}_post : Expr := {lower_post}
def helper{helper_index}_spec : Prop :=
  {forall_prefix}typeOf [{types_str}] helper{helper_index}_body = some {ret_ty} ∧
    specTypeOf [{types_str}] helper{helper_index}_pre = some Ty.boolean ∧
    specTypeOf [{post_types_str}] helper{helper_index}_post = some Ty.boolean ∧
    (∃ b : Bool, specEval [{specs_str}] helper{helper_index}_pre = .ok (.boolean b)) ∧
    (specEval [{specs_str}] helper{helper_index}_pre = .ok (.boolean true) →
      {res_clause})
theorem helper{helper_index}_ok : helper{helper_index}_spec := by
{intro_line}  let venv0 : List Value := [{vals_str}]
  let senv0 : List SpecValue := [{specs_str}]
{pre_def_lines}  refine ⟨rfl, rfl, rfl, {pre_defined_witness}, ?_⟩
  intro hpre
{body_lines}"#
    )
}

/// Generate the Lean 4 definitions (`helper{h}_pre`, `helper{h}_body`, `helper{h}_post`,
/// `helper{h}_spec`, and axiom-free theorem `helper{h}_ok`) for one canonical IR helper
/// function, verifying it modularly against earlier verified helpers.
///
/// Topic: modular universal proof generation
pub(super) fn generate(
    func: &IrFunction,
    helper_index: usize,
    program: &IrProgram,
    func_def_names: &[(String, String, String)],
    verified_helpers: &[Option<VerifiedHelper<'_>>],
) -> Result<String, Diagnostic> {
    let _ = program;
    let rev_params: Vec<Type> = func.params.iter().rev().copied().collect();
    let lower_body = super::lower_ir_expr_to_core(&func.body, func_def_names)?;
    let lower_pre = super::lower_ir_spec_to_core(&func.requires);
    let lower_post = super::lower_ir_spec_to_core(&func.ensures);
    let (mut state, hb) = init_helper_state(&rev_params);

    let mut pre_def_lines = String::new();
    let direct_pre = emit_pre_defined(&func.requires, &mut state, "  ", &mut pre_def_lines)?;
    let pre_def_lines =
        pre_def_lines.replace("helper_pre_ref", &format!("helper{helper_index}_pre"));

    let mut body_lines = String::new();
    if let Some(pre_b) = direct_pre {
        if pre_b.term != "true" {
            body_lines.push_str("  have pre_h := pre_true pre_eq hpre\n");
            state.learn_pred(&pre_b.pred, true, "pre_h", "  ", &mut body_lines);
            if state.contradiction_proof().is_some() {
                return Err(range(
                    func.requires.span,
                    "contradictory or unsatisfiable precondition",
                ));
            }
        }
        prove_body_and_post(
            func,
            helper_index,
            verified_helpers,
            state,
            "  ",
            &mut body_lines,
        )?;
    } else {
        emit_guarded_pre_and_body(
            func,
            helper_index,
            verified_helpers,
            &mut state,
            "  ",
            &mut body_lines,
        )?;
    }

    Ok(format_helper_theorem(
        func,
        helper_index,
        (&lower_pre, &lower_body, &lower_post),
        &hb,
        &pre_def_lines,
        &body_lines,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify helper metadata mappers (`lean_ty`, `spec_num_rel`, `exec_num_rel`),
    /// constants, and diagnostic constructors.
    ///
    /// Topic: tests
    #[test]
    fn metadata_mappers_and_constants_match_contract() {
        assert_eq!(lean_ty(Type::U64), "Ty.num");
        assert_eq!(lean_ty(Type::Bool), "Ty.boolean");
        assert_eq!(spec_num_rel(Op::Le), Some(("≤", "spec_le")));
        assert_eq!(exec_num_rel(Op::Ne), Some(("≠", "bool_ne_num")));
        assert!(spec_num_rel(Op::Add).is_none());
        assert!(exec_num_rel(Op::And).is_none());
        assert_eq!(u64_max(), BigNat::from_u64(u64::MAX));
        assert_eq!(big_one(), BigNat::from_u64(1));
        let sp = Span { start: 1, end: 2 };
        assert_eq!(scope(sp, "s").code, "E_UNIVERSAL_SCOPE");
        assert_eq!(range(sp, "r").code, "E_UNIVERSAL_RANGE");
    }

    /// Verify `init_helper_state` builds matching binders, tracked slots, and
    /// initial de Bruijn environment for mixed `U64`/`Bool` parameters.
    ///
    /// Topic: tests
    #[test]
    fn init_helper_state_builds_mixed_parameter_binders() {
        let (st, hb) = init_helper_state(&[Type::U64, Type::Bool]);
        assert_eq!(st.env.len(), 2);
        assert_eq!(st.param_senv.len(), 2);
        assert_eq!(st.slots.len(), 1);
        assert_eq!(hb.binders, vec!["(a0 : Fin limit)", "(a1 : Bool)"]);
        assert_eq!(hb.types, vec!["Ty.num", "Ty.boolean"]);
        assert_eq!(hb.intros, vec!["a0", "a1"]);
    }

    /// Verify `generate` emits valid theorem blocks for `U64` and `Bool` helpers
    /// and rejects contradictory preconditions with `E_UNIVERSAL_RANGE`.
    ///
    /// Topic: tests
    #[test]
    fn generate_emits_helper_theorems_and_rejects_contradictions() {
        let src = "fn add1(x: U64) -> U64 requires x < 10 ensures result == x + 1 { x + 1 }
                   fn flip(p: Bool) -> Bool ensures result == !p { !p }
                   fn main() -> U64 { add1(1) }";
        let checked = niyam_core::check(niyam_syntax::parse(src).unwrap(), true).unwrap();
        let ir = checked.ir();
        let names = vec![
            (
                "helper0_pre".into(),
                "helper0_body".into(),
                "helper0_post".into(),
            ),
            (
                "helper1_pre".into(),
                "helper1_body".into(),
                "helper1_post".into(),
            ),
            ("pre".into(), "body".into(), "post".into()),
        ];
        let h0 = generate(&ir.functions[0], 0, ir, &names, &[None, None, None]).unwrap();
        assert!(h0.contains("theorem helper0_ok : helper0_spec"));
        assert!(h0.contains("def helper0_post"));
        let h1 = generate(&ir.functions[1], 1, ir, &names, &[None, None, None]).unwrap();
        assert!(h1.contains("theorem helper1_ok : helper1_spec"));
        assert!(h1.contains("∃ r : Bool"));

        let bad_src = "fn bad(x: U64) -> U64 requires false { x } fn main() -> U64 { 0 }";
        let bad_checked = niyam_core::check(niyam_syntax::parse(bad_src).unwrap(), true).unwrap();
        let bad_ir = bad_checked.ir();
        let bad_err = generate(&bad_ir.functions[0], 0, bad_ir, &names[..1], &[None]).unwrap_err();
        assert_eq!(bad_err.code, "E_UNIVERSAL_RANGE");
    }
}
