//! M8.7/M8.8: bounded dynamic native mappings, arbitrary checked indexing,
//! M2 linear ownership/borrow enforcement, conditional and loop branching
//! cleanup, and source-bound Lean 4 proof certificates.
use super::{AXIOM_REPORT, check_reports, check_text, custom_loop, env, normalize_lf};
use niyam_core::{IrSpecExprKind, check_contract_expr};
use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Op, Span, Type};
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// Embedded M8.7/M8.8 Lean heap-machine model (`proofs/HeapMachine.lean`).
///
/// Topic: heap-machine certificate generation
const MODEL: &str = include_str!("../../../proofs/HeapMachine.lean");

/// Embedded M2 Lean ownership and control-flow cleanup model (`proofs/Memory.lean`).
///
/// Topic: heap-machine certificate generation
const MEMORY_MODEL: &str = include_str!("../../../proofs/Memory.lean");

/// Constructive proof term for decidable arithmetic obligations in Lean 4.
///
/// Topic: heap-machine certificate generation
const DECIDE: &str = "(of_decide_eq_true rfl)";

/// Maximum aggregate live 64-bit word count across all dynamic mappings (8 MiB).
///
/// Topic: heap-machine certificate generation
const MAX_WORDS: u64 = 1_048_576;

/// Maximum total live payload byte budget matching `MAX_WORDS * 8`.
///
/// Topic: heap-machine certificate generation
const MAX_BYTES: u64 = MAX_WORDS * 8;

/// Bounds-checked word index admitted in M8.8 multi-mapping conditional arms.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum HeapIndex {
    /// Constant word offset `c` (`0 <= c <= 15`).
    Const(u8),
    /// Input-relative word offset `n + c` (`0 <= c <= 15`).
    InputPlus(u8),
}
impl HeapIndex {
    /// Evaluate the index at a concrete runtime input `n`.
    ///
    /// Topic: heap-machine certificate generation
    pub fn eval(self, n: u64) -> Option<u64> {
        match self {
            Self::Const(c) => Some(u64::from(c)),
            Self::InputPlus(c) => n.checked_add(u64::from(c)),
        }
    }

    /// Serialize this index into Lean `NiyamHeapMachine.HeapIdx` syntax.
    ///
    /// Topic: heap-machine certificate generation
    fn lean(self) -> String {
        match self {
            Self::Const(c) => format!("(.const {c})"),
            Self::InputPlus(c) => format!("(.inputPlus {c})"),
        }
    }
}

/// Verified per-branch two-mapping access plan (`m0[idx0] = n + k0`,
/// `m1[idx1] = n + k1`, returning `m0[idx0] + m1[idx1]`).
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchArmPlan {
    pub idx0: HeapIndex,
    pub k0: u8,
    pub idx1: HeapIndex,
    pub k1: u8,
}
impl BranchArmPlan {
    /// Serialize this arm into Lean `NiyamHeapMachine.BranchArm` syntax.
    ///
    /// Topic: heap-machine certificate generation
    fn lean(self) -> String {
        format!(
            "⟨{}, {}, {}, {}⟩",
            self.idx0.lean(),
            self.k0,
            self.idx1.lean(),
            self.k1
        )
    }

    /// Compute the exact scalar result of this arm at runtime input `n`.
    ///
    /// Topic: heap-machine certificate generation
    pub fn eval(self, n: u64) -> Option<u64> {
        let a = n.checked_add(u64::from(self.k0))?;
        let b = n.checked_add(u64::from(self.k1))?;
        a.checked_add(b)
    }
}

/// Verified M8.8 two-mapping conditional branching plan with symmetric cleanup.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MultiBranchPlan {
    pub pad0: u8,
    pub pad1: u8,
    pub pivot: u32,
    pub then_arm: BranchArmPlan,
    pub else_arm: BranchArmPlan,
}
impl MultiBranchPlan {
    /// Serialize this plan into Lean `NiyamHeapMachine.MultiBranchPlan` syntax.
    ///
    /// Topic: heap-machine certificate generation
    fn lean(self) -> String {
        format!(
            "⟨{}, {}, {}, {}, {}⟩",
            self.pad0,
            self.pad1,
            self.pivot,
            self.then_arm.lean(),
            self.else_arm.lean()
        )
    }

    /// Evaluate the exact mathematical scalar result at input `n`.
    ///
    /// Topic: heap-machine certificate generation
    pub fn eval(self, n: u64) -> Option<u64> {
        if n < u64::from(self.pivot) {
            self.then_arm.eval(n)
        } else {
            self.else_arm.eval(n)
        }
    }
}

/// Verified M8.8 two-mapping bounded loop plan with interval-checked indexing.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MultiLoopPlan {
    pub pad0: u8,
    pub pad1: u8,
    pub seed: u8,
    pub lo: u8,
    pub hi: u8,
    pub pivot: u8,
    pub inc: u8,
    pub dec: u8,
    pub k0: u8,
    pub k1: u8,
}
impl MultiLoopPlan {
    /// Serialize this plan into Lean `NiyamHeapMachine.MultiLoopPlan` syntax.
    ///
    /// Topic: heap-machine certificate generation
    fn lean(self) -> String {
        format!(
            "⟨{}, {}, {}, {}, {}, {}, {}, {}, {}, {}⟩",
            self.pad0,
            self.pad1,
            self.seed,
            self.lo,
            self.hi,
            self.pivot,
            self.inc,
            self.dec,
            self.k0,
            self.k1
        )
    }

    /// Evaluate the exact mathematical scalar result at input `n`.
    ///
    /// Topic: heap-machine certificate generation
    pub fn eval(self, n: u64) -> Option<u64> {
        let mut s = u64::from(self.seed);
        for _ in 0..n {
            s = if s < u64::from(self.pivot) {
                s.checked_add(u64::from(self.inc))?
            } else {
                s.checked_sub(u64::from(self.dec))?
            };
        }
        let a = s.checked_add(u64::from(self.k0))?;
        let b = n.checked_add(u64::from(self.k1))?;
        a.checked_add(b)
    }
}

/// Admitted native heap-machine lowering plan consumed by `compact::heap_image`
/// and `CheckedHeap::certify`.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapPlan {
    /// M8.7 single dynamic mapping with last-word write/read and release.
    Single { increment: u32 },
    /// M8.8 two dynamic mappings with arbitrary checked indexing and branch cleanup.
    MultiBranch(MultiBranchPlan),
    /// M8.8 two dynamic mappings with interval-verified loop indexing and cleanup.
    MultiLoop(MultiLoopPlan),
}

/// Checked heap-machine program carrying its source, M8.7/M8.8 Lean obligation
/// text, M2 ownership/cleanup Lean certificate text, input bound, and lowering plan.
///
/// Topic: heap-machine certificate generation
#[derive(Debug)]
pub struct CheckedHeap {
    source: String,
    text: String,
    memory_text: String,
    limit: u64,
    plan: HeapPlan,
}
impl CheckedHeap {
    /// Return the validated source code for bundle publication.
    ///
    /// Topic: heap-machine certificate generation
    pub fn source(&self) -> &str {
        &self.source
    }

    /// Return the checked upper bound on runtime input `n`.
    ///
    /// Topic: heap-machine certificate generation
    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// Return the M8.7 single-mapping increment (or `0` for M8.8 multi-mapping plans).
    ///
    /// Topic: heap-machine certificate generation
    pub fn increment(&self) -> u32 {
        match self.plan {
            HeapPlan::Single { increment } => increment,
            HeapPlan::MultiBranch(_) | HeapPlan::MultiLoop(_) => 0,
        }
    }

    /// Return the lowered heap-machine execution plan for compact ELF emission.
    ///
    /// Topic: heap-machine certificate generation
    pub fn plan(&self) -> HeapPlan {
        self.plan
    }

    /// Return the canonical LF M2 ownership/cleanup certificate text verified in
    /// `check_heap`; exposed for regression and tamper tests.
    ///
    /// Topic: heap-machine certificate generation
    pub fn memory_certificate(&self) -> &str {
        &self.memory_text
    }

    /// Bind emitted M8.7 single-mapping core bytes to `decodeCore` theorems.
    ///
    /// Topic: heap-machine certificate generation
    fn certify_single(
        &self,
        list: &str,
        k: u32,
        lean: &std::ffi::OsStr,
    ) -> Result<String, Diagnostic> {
        let l = self.limit;
        let text = normalize_lf(&format!(
            r#"{}
namespace NiyamGenerated
open NiyamHeapMachine
def heapBytes : List Nat := [{list}]
theorem exact_heap_decode : decodeCore heapBytes=some {k} := rfl
theorem heap_success (n base : Nat) (hn : n≤{l}) (hm : Mapping n base) :
    decodedRun heapBytes n base 0=some (Outcome.success (n+{k}),none) ∧
    base+offset n+8=base+bytes n ∧ base+offset n+8<wordLimit := by
  exact decoded_success heapBytes n {k} base exact_heap_decode hm (program_ok n hn).2.2.1
theorem heap_alloc_error (n raw u : Nat) (h : errorFloor≤raw) :
    decodedRun heapBytes n raw u=some (Outcome.allocError,none) :=
  decoded_alloc_error heapBytes n {k} raw u exact_heap_decode h
theorem heap_release_error (n base raw : Nat) (hn : n≤{l}) (hm : Mapping n base) (hr : raw≠0) :
    decodedRun heapBytes n base raw=some (Outcome.releaseError,some ⟨base,words n,2,some (n+{k})⟩) := by
  exact decoded_release_error heapBytes n {k} base raw exact_heap_decode hm (program_ok n hn).2.2.1 hr
#print axioms exact_heap_decode
#print axioms heap_success
#print axioms heap_alloc_error
#print axioms heap_release_error
end NiyamGenerated
"#,
            self.text
        ));
        check_reports(
            &text,
            lean,
            &[
                AXIOM_REPORT,
                "'NiyamGenerated.exact_heap_decode' does not depend on any axioms",
                "'NiyamGenerated.heap_success' does not depend on any axioms",
                "'NiyamGenerated.heap_alloc_error' does not depend on any axioms",
                "'NiyamGenerated.heap_release_error' does not depend on any axioms",
            ],
        )?;
        Ok(text)
    }

    /// Bind emitted M8.8 two-mapping branch core bytes to `decodeMultiBranchCore`
    /// and verify success, alloc0 error, alloc1 partial unwind, and release error.
    ///
    /// Topic: heap-machine certificate generation
    fn certify_multi_branch(
        &self,
        list: &str,
        p: MultiBranchPlan,
        lean: &std::ffi::OsStr,
    ) -> Result<String, Diagnostic> {
        let l = self.limit;
        let p_lean = p.lean();
        let text = normalize_lf(&format!(
            r#"{}
namespace NiyamGenerated
open NiyamHeapMachine
def heapBytes : List Nat := [{list}]
def heapPlan : MultiBranchPlan := {p_lean}
theorem exact_heap_decode : decodeMultiBranchCore heapBytes = some heapPlan := rfl
theorem heap_success (n base0 base1 : Nat) (hn : n ≤ {l})
    (hm0 : ValidMapping (n + heapPlan.pad0) base0)
    (hm1 : ValidMapping (n + heapPlan.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + heapPlan.pad1) base0 (n + heapPlan.pad0)) :
    ∃ final, decodedMultiBranchRun heapBytes n base0 base1 0 0 =
        some (Outcome.success (branchExpected heapPlan n), final) ∧
      allClean final.regions = true ∧ liveWords final.regions = 0 := by
  have hp := program_ok n hn
  exact decoded_multi_branch_success heapBytes heapPlan n base0 base1
    exact_heap_decode hm0 hm1 hdisj hp.2.1 hp.2.2.1
theorem heap_alloc0_error (n raw0 raw1 u1 u0 : Nat) (hn : n ≤ {l}) (herr : errorFloor ≤ raw0) :
    decodedMultiBranchRun heapBytes n raw0 raw1 u1 u0 = some (Outcome.allocError, emptyMultiHeap) ∧
    allClean emptyMultiHeap.regions = true := by
  have hp := program_ok n hn
  exact decoded_multi_branch_alloc0_error heapBytes heapPlan n raw0 raw1 u1 u0
    exact_heap_decode hp.1 (Nat.le_trans (Nat.le_add_right _ _) hp.2.1) herr
theorem heap_alloc1_unwind (n base0 raw1 u1 u0 : Nat) (hn : n ≤ {l})
    (hm0 : ValidMapping (n + heapPlan.pad0) base0) (herr1 : errorFloor ≤ raw1) :
    ∃ final, decodedMultiBranchRun heapBytes n base0 raw1 u1 u0 =
        some (if u0 = 0 then Outcome.allocError else Outcome.releaseError, final) ∧
      (u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  have hp := program_ok n hn
  exact decoded_multi_branch_alloc1_unwind heapBytes heapPlan n base0 raw1 u1 u0
    exact_heap_decode hm0 (Nat.lt_of_lt_of_le (by decide : 0 < heapPlan.pad1) (Nat.le_add_left _ _))
    hp.2.1 herr1
theorem heap_release_error (n base0 base1 u1 u0 : Nat) (hn : n ≤ {l})
    (hm0 : ValidMapping (n + heapPlan.pad0) base0)
    (hm1 : ValidMapping (n + heapPlan.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + heapPlan.pad1) base0 (n + heapPlan.pad0))
    (hfail : u1 ≠ 0 ∨ u0 ≠ 0) :
    ∃ final, decodedMultiBranchRun heapBytes n base0 base1 u1 u0 = some (Outcome.releaseError, final) := by
  have hp := program_ok n hn
  exact decoded_multi_branch_release_error heapBytes heapPlan n base0 base1 u1 u0
    exact_heap_decode hm0 hm1 hdisj hp.2.1 hp.2.2.1 hfail
#print axioms exact_heap_decode
#print axioms heap_success
#print axioms heap_alloc0_error
#print axioms heap_alloc1_unwind
#print axioms heap_release_error
end NiyamGenerated
"#,
            self.text
        ));
        check_reports(
            &text,
            lean,
            &[
                AXIOM_REPORT,
                "'NiyamGenerated.exact_heap_decode' does not depend on any axioms",
                "'NiyamGenerated.heap_success' does not depend on any axioms",
                "'NiyamGenerated.heap_alloc0_error' does not depend on any axioms",
                "'NiyamGenerated.heap_alloc1_unwind' does not depend on any axioms",
                "'NiyamGenerated.heap_release_error' does not depend on any axioms",
            ],
        )?;
        Ok(text)
    }

    /// Bind emitted M8.8 two-mapping loop core bytes to `decodeMultiLoopCore`
    /// and verify success, alloc0 error, alloc1 partial unwind, and release error.
    ///
    /// Topic: heap-machine certificate generation
    fn certify_multi_loop(
        &self,
        list: &str,
        p: MultiLoopPlan,
        lean: &std::ffi::OsStr,
    ) -> Result<String, Diagnostic> {
        let l = self.limit;
        let p_lean = p.lean();
        let lo = p.lo;
        let hi = p.hi;
        let text = normalize_lf(&format!(
            r#"{}
namespace NiyamGenerated
open NiyamHeapMachine
def heapBytes : List Nat := [{list}]
def heapPlan : MultiLoopPlan := {p_lean}
theorem exact_heap_decode : decodeMultiLoopCore {lo} {hi} heapBytes = some heapPlan := rfl
theorem heap_success (n base0 base1 : Nat) (hn : n ≤ {l})
    (hm0 : ValidMapping (n + heapPlan.pad0) base0)
    (hm1 : ValidMapping (n + heapPlan.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + heapPlan.pad1) base0 (n + heapPlan.pad0)) :
    ∃ final, decodedMultiLoopRun {lo} {hi} heapBytes n base0 base1 0 0 =
        some (Outcome.success (loopExpected heapPlan n), final) ∧
      allClean final.regions = true ∧ liveWords final.regions = 0 := by
  have hp := program_ok n hn
  exact decoded_multi_loop_success {lo} {hi} heapBytes heapPlan n base0 base1
    exact_heap_decode hm0 hm1 hdisj hp.2.1 hp.2.2.1
theorem heap_alloc0_error (n raw0 raw1 u1 u0 : Nat) (hn : n ≤ {l}) (herr : errorFloor ≤ raw0) :
    decodedMultiLoopRun {lo} {hi} heapBytes n raw0 raw1 u1 u0 = some (Outcome.allocError, emptyMultiHeap) ∧
    allClean emptyMultiHeap.regions = true := by
  have hp := program_ok n hn
  exact decoded_multi_loop_alloc0_error {lo} {hi} heapBytes heapPlan n raw0 raw1 u1 u0
    exact_heap_decode hp.1 (Nat.le_trans (Nat.le_add_right _ _) hp.2.1) herr
theorem heap_alloc1_unwind (n base0 raw1 u1 u0 : Nat) (hn : n ≤ {l})
    (hm0 : ValidMapping (n + heapPlan.pad0) base0) (herr1 : errorFloor ≤ raw1) :
    ∃ final, decodedMultiLoopRun {lo} {hi} heapBytes n base0 raw1 u1 u0 =
        some (if u0 = 0 then Outcome.allocError else Outcome.releaseError, final) ∧
      (u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  have hp := program_ok n hn
  exact decoded_multi_loop_alloc1_unwind {lo} {hi} heapBytes heapPlan n base0 raw1 u1 u0
    exact_heap_decode hm0 (Nat.lt_of_lt_of_le (by decide : 0 < heapPlan.pad1) (Nat.le_add_left _ _))
    hp.2.1 herr1
theorem heap_release_error (n base0 base1 u1 u0 : Nat) (hn : n ≤ {l})
    (hm0 : ValidMapping (n + heapPlan.pad0) base0)
    (hm1 : ValidMapping (n + heapPlan.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + heapPlan.pad1) base0 (n + heapPlan.pad0))
    (hfail : u1 ≠ 0 ∨ u0 ≠ 0) :
    ∃ final, decodedMultiLoopRun {lo} {hi} heapBytes n base0 base1 u1 u0 = some (Outcome.releaseError, final) := by
  have hp := program_ok n hn
  exact decoded_multi_loop_release_error {lo} {hi} heapBytes heapPlan n base0 base1 u1 u0
    exact_heap_decode hm0 hm1 hdisj hp.2.1 hp.2.2.1 hfail
#print axioms exact_heap_decode
#print axioms heap_success
#print axioms heap_alloc0_error
#print axioms heap_alloc1_unwind
#print axioms heap_release_error
end NiyamGenerated
"#,
            self.text
        ));
        check_reports(
            &text,
            lean,
            &[
                AXIOM_REPORT,
                "'NiyamGenerated.exact_heap_decode' does not depend on any axioms",
                "'NiyamGenerated.heap_success' does not depend on any axioms",
                "'NiyamGenerated.heap_alloc0_error' does not depend on any axioms",
                "'NiyamGenerated.heap_alloc1_unwind' does not depend on any axioms",
                "'NiyamGenerated.heap_release_error' does not depend on any axioms",
            ],
        )?;
        Ok(text)
    }

    /// Bind emitted heap-ABI core bytes to the checked source obligation in
    /// canonical LF form so certificates match across Windows and Unix.
    ///
    /// Topic: heap-machine certificate generation
    pub fn certify(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        if bytes.len() > 256 {
            return Err(span_err(
                "E_HEAP_SCOPE",
                Span { start: 0, end: 0 },
                "emitted heap core exceeds 256-byte certificate limit",
            ));
        }
        let list = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        match self.plan {
            HeapPlan::Single { increment } => self.certify_single(&list, increment, &lean),
            HeapPlan::MultiBranch(plan) => self.certify_multi_branch(&list, plan, &lean),
            HeapPlan::MultiLoop(plan) => self.certify_multi_loop(&list, plan, &lean),
        }
    }
}

/// Construct a span-annotated diagnostic; used across heap-machine admission.
///
/// Topic: heap-machine certificate generation
fn span_err(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, span, message)
}

/// Construct a scope diagnostic anchored to `span`.
///
/// Topic: heap-machine certificate generation
fn scope_at(span: Span) -> Diagnostic {
    span_err(
        "E_HEAP_SCOPE",
        span,
        "expected unary U64 main with admitted M8.7 single-mapping or M8.8 multi-mapping branch/loop heap form",
    )
}

/// Return true iff `e` is the identifier `name`.
///
/// Topic: heap-machine certificate generation
fn named(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(s) if s == name)
}

/// Parse `<name> <op> <literal>` and return the numeric literal.
///
/// Topic: heap-machine certificate generation
fn binary_lit(e: &Expr, op: Op, name: &str) -> Result<u64, Diagnostic> {
    if let ExprKind::Binary(o, a, b) = &e.kind
        && *o == op
        && named(a, name)
        && let ExprKind::Number(k) = b.kind
    {
        return Ok(k);
    }
    Err(scope_at(e.span))
}

/// Match a function call `fun(args...)` and return its argument slice.
///
/// Topic: heap-machine certificate generation
fn call_args<'a>(e: &'a Expr, fun: &str) -> Result<&'a [Expr], Diagnostic> {
    if let ExprKind::Call(f, args) = &e.kind
        && f == fun
    {
        Ok(args)
    } else {
        Err(scope_at(e.span))
    }
}

/// Extract `Var(0) <= literal` from a canonical M1 `IrSpecExpr` contract.
///
/// Topic: heap-machine certificate generation
fn extract_upper_bound(spec: &niyam_core::IrSpecExpr) -> Result<u64, Diagnostic> {
    let IrSpecExprKind::Binary(Op::Le, lhs, rhs) = &spec.kind else {
        return Err(scope_at(spec.span));
    };
    let (IrSpecExprKind::Var(0), IrSpecExprKind::Nat(digits)) = (&lhs.kind, &rhs.kind) else {
        return Err(scope_at(spec.span));
    };
    digits
        .parse::<u64>()
        .map_err(|_| span_err("E_HEAP_LIMIT", rhs.span, "contract bound exceeds U64"))
}

/// Validate the restricted `main(n: U64)` signature and M1 typed IR contracts
/// (`requires n <= limit`, `ensures result <= post`) via `niyam_core::check_contract_expr`.
///
/// Topic: heap-machine certificate generation
fn parse_heap_header(f: &Function) -> Result<(&str, u64, u64), Diagnostic> {
    let [(param, param_span, Type::U64)] = f.params.as_slice() else {
        return Err(scope_at(f.span));
    };
    if f.name != "main" || f.result != Type::U64 || param == "result" || param == "state" {
        return Err(scope_at(*param_span));
    }
    let pre_expr = f.requires.as_ref().ok_or_else(|| scope_at(f.span))?;
    let post_expr = f.ensures.as_ref().ok_or_else(|| scope_at(f.span))?;
    let params = vec![(param.clone(), Type::U64)];
    let pre_ir = check_contract_expr(pre_expr, &params, None)?;
    let post_ir = check_contract_expr(post_expr, &params, Some(Type::U64))?;
    let limit = extract_upper_bound(&pre_ir)?;
    let post = extract_upper_bound(&post_ir)?;
    if limit >= MAX_WORDS {
        return Err(span_err(
            "E_HEAP_LIMIT",
            pre_expr.span,
            "requested mapping may exceed 8 MiB",
        ));
    }
    Ok((param.as_str(), limit, post))
}

// ============================================================================
// M8.7 Single-Mapping Admission (preserved with spanned diagnostics + M2 trace)
// ============================================================================

/// Verify the M8.7 `alloc_words(n + 1)` extent and linear `move(block)` step.
///
/// Topic: heap-machine certificate generation
fn check_single_alloc_and_move(
    a: &Expr,
    b: &Expr,
    param: &str,
    block: &str,
) -> Result<(), Diagnostic> {
    let [count] = call_args(a, "alloc_words")? else {
        return Err(scope_at(a.span));
    };
    if binary_lit(count, Op::Add, param)? != 1 {
        return Err(span_err(
            "E_HEAP_BOUNDS",
            count.span,
            "mapping extent must be input plus one word",
        ));
    }
    let [old] = call_args(b, "move")? else {
        return Err(scope_at(b.span));
    };
    if !named(old, block) {
        return Err(span_err(
            "E_HEAP_LIFETIME",
            old.span,
            "move requires current owner",
        ));
    }
    Ok(())
}

/// Verify the M8.7 `write_word` ownership transfer and return the nonnegative
/// signed32 immediate increment.
///
/// Topic: heap-machine certificate generation
fn check_single_write(c: &Expr, param: &str, owner: &str) -> Result<u64, Diagnostic> {
    let [w, index, val] = call_args(c, "write_word")? else {
        return Err(scope_at(c.span));
    };
    if !named(w, owner) {
        return Err(span_err(
            "E_HEAP_LIFETIME",
            w.span,
            "write requires live owner",
        ));
    }
    if !named(index, param) {
        return Err(span_err(
            "E_HEAP_BOUNDS",
            index.span,
            "single-mapping write requires admitted last-word index",
        ));
    }
    let k = binary_lit(val, Op::Add, param)?;
    if k >= 2_147_483_648 {
        return Err(span_err(
            "E_HEAP_IMMEDIATE",
            val.span,
            "add literal must fit nonnegative signed32",
        ));
    }
    Ok(k)
}

/// Verify the M8.7 `read_word`, `free`, and returned scalar ownership rules.
///
/// Topic: heap-machine certificate generation
fn check_single_read_and_free(
    d: &Expr,
    e: &Expr,
    result: &Expr,
    param: &str,
    written: &str,
    value: &str,
) -> Result<(), Diagnostic> {
    let [r, idx] = call_args(d, "read_word")? else {
        return Err(scope_at(d.span));
    };
    if !named(r, written) || !named(idx, param) {
        return Err(span_err(
            "E_HEAP_LIFETIME",
            d.span,
            "read requires initialized last word and current owner",
        ));
    }
    let [free_arg] = call_args(e, "free")? else {
        return Err(scope_at(e.span));
    };
    if !named(free_arg, written) {
        return Err(span_err(
            "E_HEAP_LIFETIME",
            free_arg.span,
            "release current owner once",
        ));
    }
    if !named(result, value) {
        return Err(span_err(
            "E_HEAP_LEAK",
            result.span,
            "must return copied scalar after releasing mapping",
        ));
    }
    Ok(())
}

/// Build the canonical LF M2 `NiyamMemory` trace certificate for an M8.7
/// single-mapping program at worst-case byte extent `8 * (limit + 1)`.
///
/// Topic: heap-machine certificate generation
fn build_single_memory_cert(limit: u64) -> String {
    let bytes = (limit + 1) * 8;
    let last_off = limit * 8;
    normalize_lf(&format!(
        r#"{MEMORY_MODEL}
namespace NiyamGenerated
open NiyamMemory
def memBudget : Nat := {MAX_BYTES}
def memTrace : List Command := [.alloc {bytes}, .move 0 0, .write 0 1 {last_off} 8, .move 0 1, .read 0 2 {last_off} 8, .release 0 2]
def memFinal : State := (run memBudget initial memTrace).getD initial
theorem memory_ok :
    run memBudget initial memTrace = some memFinal ∧
    WellFormed memFinal ∧
    boundedTrace memBudget initial memTrace ∧
    clean memFinal.slots = true ∧
    liveBytes memFinal.slots = 0 ∧
    allocatedBytes memFinal.slots = releasedBytes memFinal.slots := by
  have ok : run memBudget initial memTrace = some memFinal := rfl
  have closed : clean memFinal.slots = true := rfl
  exact ⟨ok, run_preserves_wellFormed _ _ _ _ wellFormed_initial ok,
    run_bounded _ _ _ _ (Nat.zero_le _) ok,
    closed, clean_live_zero _ closed, clean_accounted _ closed⟩
#print axioms memory_ok
end NiyamGenerated
"#
    ))
}

/// Try to lower an M8.7 single-mapping 5-binding program into `CheckedHeap`.
///
/// Topic: heap-machine certificate generation
fn prepare_single(
    source: &str,
    f: &Function,
    param: &str,
    limit: u64,
    post: u64,
) -> Result<CheckedHeap, Diagnostic> {
    let [
        (block, _, a),
        (owner, _, b),
        (written, _, c),
        (value, _, d),
        (released, _, e),
    ] = f.body.bindings.as_slice()
    else {
        return Err(scope_at(f.span));
    };
    let names = HashSet::from([
        param,
        "result",
        block.as_str(),
        owner.as_str(),
        written.as_str(),
        value.as_str(),
        released.as_str(),
    ]);
    if names.len() != 7 {
        return Err(span_err(
            "E_HEAP_LIFETIME",
            f.span,
            "binding names must be unique",
        ));
    }
    check_single_alloc_and_move(a, b, param, block)?;
    let k = check_single_write(c, param, owner)?;
    check_single_read_and_free(d, e, &f.body.result, param, written, value)?;
    if limit.checked_add(k).is_none_or(|max| post < max) {
        return Err(span_err(
            "E_HEAP_POST",
            f.ensures.as_ref().map_or(f.span, |x| x.span),
            "result upper bound too narrow",
        ));
    }
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamHeapMachine
theorem program_ok (n : Nat) (hn : n≤{limit}) :
    8≤bytes n ∧ bytes n≤8388608 ∧ n+{k}<wordLimit ∧ n+{k}≤{post} := by
  have h := size_ok n (Nat.lt_of_le_of_lt hn {DECIDE})
  have a := Nat.add_le_add_right hn {k}
  exact ⟨h.1,h.2,Nat.lt_of_le_of_lt a {DECIDE},Nat.le_trans a {DECIDE}⟩
#print axioms program_ok
end NiyamGenerated
"#
    ));
    let memory_text = build_single_memory_cert(limit);
    Ok(CheckedHeap {
        source: source.to_owned(),
        text,
        memory_text,
        limit,
        plan: HeapPlan::Single {
            increment: k as u32,
        },
    })
}

mod multi;

/// Validate an M8.7 single-mapping or M8.8 multi-mapping branch/loop heap
/// program and assemble its canonical LF Lean proof obligation texts.
///
/// Topic: heap-machine certificate generation
pub(crate) fn prepare(source: &str) -> Result<CheckedHeap, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope_at(Span {
            start: 0,
            end: source.len(),
        }));
    };
    let (param, limit, post) = parse_heap_header(f)?;
    let has_multi_shape = f.body.bindings.iter().any(|(_, _, e)| {
        matches!(&e.kind, ExprKind::If(_, _, _))
            || matches!(&e.kind, ExprKind::Call(name, _) if name == "repeat_verified")
    }) || f
        .body
        .bindings
        .iter()
        .filter(|(_, _, e)| matches!(&e.kind, ExprKind::Call(name, _) if name == "alloc_words"))
        .count()
        > 1;
    if has_multi_shape {
        multi::prepare_multi(source, f, param, limit, post)
    } else {
        prepare_single(source, f, param, limit, post)
    }
}

/// Validate a heap-machine source program and check BOTH its M2 ownership/cleanup
/// certificate (`proofs/Memory.lean`) and its M8.7/M8.8 heap bounds certificate
/// (`proofs/HeapMachine.lean`) with pinned Lean 4.19.0.
///
/// Topic: heap-machine certificate generation
pub fn check_heap(source: &str) -> Result<CheckedHeap, Diagnostic> {
    let p = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &p.memory_text,
        &lean,
        &["'NiyamGenerated.memory_ok' does not depend on any axioms"],
    )?;
    check_text(&p.text, &lean)?;
    Ok(p)
}

#[cfg(test)]
mod tests;
