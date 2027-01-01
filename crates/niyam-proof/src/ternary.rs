//! Experimental AI1 arithmetic certificate. Not strict native ISA verification.
use super::{AXIOM_REPORT, check_reports, env, err, normalize_lf};
use niyam_syntax::Diagnostic;
/// Embedded AI1 `proofs/TernaryKernel.lean` formal arithmetic model.
///
/// Topic: ternary certificate generation
const MODEL: &str = include_str!("../../../proofs/TernaryKernel.lean");

/// Exact pinned `#print axioms` reports expected from `proofs/TernaryKernel.lean`
/// plus the axiom-free concrete `NiyamGenerated.program_ok` shape theorem.
/// Reused by `check_ternary_shape` and `tests::check_ternary_shape_replays_pinned_lean`.
///
/// Topic: ternary certificate generation
const TERNARY_KERNEL_REPORTS: [&str; 9] = [
    AXIOM_REPORT,
    "'NiyamTernary.contribution_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'NiyamTernary.dot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'NiyamTernary.dot_append' depends on axioms: [propext]",
    "'NiyamTernary.pair_safe' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'NiyamTernary.pair_correction' depends on axioms: [propext, Quot.sound]",
    "'NiyamTernary.corrected_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'NiyamTernary.row_word_safe' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'NiyamTernary.tiled_column' depends on axioms: [propext, Quot.sound]",
];

/// Validate AI1 ternary kernel dimensions and check its canonical LF Lean
/// arithmetic shape certificate under the pinned axiom policy.
///
/// Topic: ternary certificate generation
pub fn check_ternary_shape(
    rows: u32,
    cols: u32,
    repeats: u32,
    mode: u32,
) -> Result<String, Diagnostic> {
    if !(1..=8192).contains(&rows)
        || !(128..=8192).contains(&cols)
        || cols % 128 != 0
        || !(1..=128).contains(&repeats)
        || mode > 2
    {
        return Err(err(
            "E_AI_SHAPE",
            "rows 1..8192, cols 128..8192 multiple of 128, repeats 1..128, mode 0..2",
        ));
    }
    let packed = rows * cols / 4;
    let input = packed + cols;
    let output = rows * 4;
    let total = input + output;
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
theorem program_ok :
  0 < ({rows}:Nat) ∧ {rows} ≤ 8192 ∧
  0 < ({cols}:Nat) ∧ {cols} ≤ 8192 ∧ {cols} % 128 = 0 ∧
  0 < ({repeats}:Nat) ∧ {repeats} ≤ 128 ∧ ({mode}:Nat) ≤ 2 ∧
  {packed} = ({rows}:Nat)*{cols}/4 ∧ {input} = {packed}+{cols} ∧
  {output} = ({rows}:Nat)*4 ∧ {total} = {input}+{output} ∧
  ({total}:Nat) < 2^32 ∧ ({cols}:Nat)*128 < 2^31 :=
  of_decide_eq_true rfl
#print axioms program_ok
end NiyamGenerated
"#
    ));
    // The generic Int arithmetic model currently relies on Lean's standard
    // axioms. Explicitly pin the exact reports; never permit sorryAx.
    check_reports(
        &text,
        &env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into()),
        &TERNARY_KERNEL_REPORTS,
    )?;
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify `check_ternary_shape` rejects invalid dimensions, alignment,
    /// repeat counts, and modes with `E_AI_SHAPE`.
    ///
    /// Topic: tests
    #[test]
    fn check_ternary_shape_rejects_invalid_shapes() {
        for (rows, cols, repeats, mode) in [
            (0, 128, 1, 0),
            (8193, 128, 1, 0),
            (1, 0, 1, 0),
            (1, 64, 1, 0),
            (1, 130, 1, 0),
            (1, 8320, 1, 0),
            (1, 128, 0, 0),
            (1, 128, 129, 0),
            (1, 128, 1, 3),
        ] {
            let err = check_ternary_shape(rows, cols, repeats, mode).unwrap_err();
            assert_eq!(err.code, "E_AI_SHAPE", "({rows},{cols},{repeats},{mode})");
        }
    }

    /// Verify boundary valid shapes pass validation and fail closed only at
    /// the Lean checker stage when unavailable or rejected.
    ///
    /// Topic: tests
    #[test]
    fn check_ternary_shape_accepts_boundary_dimensions_for_checking() {
        for (rows, cols, repeats, mode) in [(1, 128, 1, 0), (8192, 8192, 128, 2)] {
            if let Err(err) = check_ternary_shape(rows, cols, repeats, mode) {
                assert_ne!(err.code, "E_AI_SHAPE");
            }
        }
    }

    /// Replay `check_ternary_shape` against the pinned Lean 4.19.0 checker
    /// configured via `NIYAM_LEAN`, verifying exact pinned axiom report matching
    /// and fail-closed rejection on tampered certificates or missing Lean binary.
    ///
    /// Topic: tests
    #[test]
    #[ignore = "requires pinned Lean via NIYAM_LEAN; run explicitly in proof CI"]
    fn check_ternary_shape_replays_pinned_lean() {
        let cert = check_ternary_shape(3, 8192, 2, 2)
            .expect("pinned Lean 4.19.0 must accept AI1 ternary shape certificate");
        assert!(!cert.contains('\r'));
        assert!(cert.contains("theorem program_ok"));
        assert!(cert.contains("#print axioms program_ok"));

        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        // Replacing the concrete proof with `sorry` must fail closed under `E_PROOF_REJECTED`.
        let forged_sorry = cert.replacen("of_decide_eq_true rfl", "by sorry", 1);
        assert_ne!(cert, forged_sorry);
        let rejected = check_reports(&forged_sorry, &lean, &TERNARY_KERNEL_REPORTS).unwrap_err();
        assert_eq!(rejected.code, "E_PROOF_REJECTED");

        // Missing Lean binary must fail closed with `E_PROOF_TOOL`.
        let missing = check_reports(
            &cert,
            std::ffi::OsStr::new("/no/such/niyam-lean"),
            &TERNARY_KERNEL_REPORTS,
        )
        .unwrap_err();
        assert_eq!(missing.code, "E_PROOF_TOOL");
    }
}
