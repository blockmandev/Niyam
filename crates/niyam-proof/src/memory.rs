//! Opt-in source-model checker for closed resource traces, not native execution.
use super::{check_text, env, normalize_lf};
use niyam_syntax::Diagnostic;

const MODEL: &str = include_str!("../../../proofs/Memory.lean");

/// Return the normalized trace-level prefix of `proofs/Memory.lean` up to
/// `/-! ## Constructive list`, closed with `end NiyamMemory`, so closed-trace
/// checks omit downstream branch-cleanup helper lemmas.
///
/// Topic: ownership trace certificate generation
fn memory_trace_model() -> String {
    let full = normalize_lf(MODEL);
    if let Some((head, _)) = full.split_once("\n/-! ## Constructive list") {
        format!("{head}\nend NiyamMemory\n")
    } else {
        full
    }
}

/// Parse an ownership resource trace and assemble its canonical LF Lean
/// transition, budget, and cleanup certificate text.
///
/// Topic: ownership trace certificate generation
fn prepare(source: &str) -> Result<String, Diagnostic> {
    let trace = niyam_ownership::parse(source)?;
    let model = memory_trace_model();
    Ok(normalize_lf(&format!(
        r#"{model}
namespace NiyamGenerated
open NiyamMemory
def budget : Nat := {}
def commands : List Command := {}
def finalState : State := (run budget initial commands).getD initial
theorem program_ok :
    run budget initial commands = some finalState ∧
    boundedTrace budget initial commands ∧
    clean finalState.slots = true ∧
    liveBytes finalState.slots = 0 ∧
    allocatedBytes finalState.slots = releasedBytes finalState.slots := by
  have ok : run budget initial commands = some finalState := rfl
  have closed : clean finalState.slots = true := rfl
  exact ⟨ok, run_bounded _ _ _ _ (Nat.zero_le _) ok,
    closed, clean_live_zero _ closed, clean_accounted _ closed⟩
#print axioms program_ok
end NiyamGenerated
"#,
        trace.budget(),
        trace.lean_commands()
    )))
}

/// Succeeds only if Lean proves every transition, the prefix budget, and final cleanup.
pub fn check_memory_source(source: &str) -> Result<(), Diagnostic> {
    let text = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&text, &lean)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn checker_unavailable_fails_closed() {
        let text = prepare("budget 1\nalloc a 1\nrelease a").unwrap();
        assert!(!text.contains("/-! ## Constructive list"));
        assert!(text.contains("end NiyamMemory\n"));
        assert!(text.len() < normalize_lf(MODEL).len());
        assert!(check_text(&text, std::ffi::OsStr::new("/no/such/niyam-lean")).is_err());
    }
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn valid_traces() {
        for source in [
            "budget 0",
            include_str!("../../../examples/ownership.nymem"),
            "budget 8\nalloc a 8\nborrow_mut a m\nwrite m 7 1\nread m 0 8\nend m\nrelease a",
            "budget 8\nalloc a 4\nalloc b 4\nrelease a\nrelease b\nalloc c 8\nrelease c",
            "budget 18446744073709551615\nalloc a 18446744073709551615\nread a 18446744073709551614 1\nrelease a",
        ] {
            assert!(
                check_memory_source(source).is_ok(),
                "{source}: {:?}",
                check_memory_source(source)
            );
        }
    }
    /// Assert that every invalid ownership trace command sequence is rejected
    /// by the pinned Lean kernel with `E_PROOF_REJECTED`.
    ///
    /// Topic: tests
    fn assert_invalid_traces_rejected(cases: &[&str]) {
        for commands in cases {
            let source = format!("budget 8\n{commands}");
            let error = check_memory_source(&source).expect_err(commands);
            assert_eq!(error.code, "E_PROOF_REJECTED", "{commands}: {error}");
        }
    }
    /// Verify kernel rejection of leak, double-free, use-after-free, move, and
    /// move-while-borrowed traces (part 1 of 4).
    ///
    /// Topic: tests
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn invalid_traces_rejected_by_kernel_part1() {
        assert_invalid_traces_rejected(&[
            "alloc a 8",
            "alloc a 8\nrelease a\nrelease a",
            "alloc a 8\nrelease a\nread a 0 1",
            "alloc a 8\nmove a b\nread a 0 1\nrelease b",
            "alloc a 8\nborrow_shared a r\nmove a b\nend r\nrelease b",
        ]);
    }
    /// Verify kernel rejection of release-while-borrowed, conflicting borrows,
    /// and writes through or against shared borrows (part 2 of 4).
    ///
    /// Topic: tests
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn invalid_traces_rejected_by_kernel_part2() {
        assert_invalid_traces_rejected(&[
            "alloc a 8\nborrow_shared a r\nrelease a\nend r",
            "alloc a 8\nborrow_mut a m\nborrow_mut a n\nend n\nend m\nrelease a",
            "alloc a 8\nborrow_shared a r\nborrow_mut a m\nend m\nend r\nrelease a",
            "alloc a 8\nborrow_shared a r\nwrite r 0 1\nend r\nrelease a",
            "alloc a 8\nborrow_shared a r\nwrite a 0 1\nend r\nrelease a",
        ]);
    }
    /// Verify kernel rejection of owner read under mutable borrow, double-end,
    /// use-after-end, stale handle after reuse, and partial OOB read (part 3 of 4).
    ///
    /// Topic: tests
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn invalid_traces_rejected_by_kernel_part3() {
        assert_invalid_traces_rejected(&[
            "alloc a 8\nborrow_mut a m\nread a 0 1\nend m\nrelease a",
            "alloc a 8\nborrow_mut a m\nend m\nend m\nrelease a",
            "alloc a 8\nborrow_shared a r\nend r\nread r 0 1\nrelease a",
            "alloc a 8\nrelease a\nalloc b 8\nread a 0 1\nrelease b",
            "alloc a 8\nread a 7 2\nrelease a",
        ]);
    }
    /// Verify kernel rejection of overflowing offset, zero-length write,
    /// zero-byte allocation, budget overflow, and releasing a borrow (part 4 of 4).
    ///
    /// Topic: tests
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn invalid_traces_rejected_by_kernel_part4() {
        assert_invalid_traces_rejected(&[
            "alloc a 8\nread a 18446744073709551615 2\nrelease a",
            "alloc a 8\nwrite a 0 0\nrelease a",
            "alloc a 0\nrelease a",
            "alloc a 8\nalloc b 1\nrelease b\nrelease a",
            "alloc a 8\nborrow_shared a r\nrelease r\nend r\nrelease a",
        ]);
    }
}
