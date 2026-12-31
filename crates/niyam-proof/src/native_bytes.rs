//! Concrete and structural lowering validation of executable bytes against an
//! independent Lean decoder. The calculation region (both branch paths) and
//! direct ELF64 header are modeled; ELF loading and the output adapter remain
//! in the trusted base.
use super::{
    AXIOM_REPORT, CheckedProof, check_reports, env, err, normalize_lf, runtime::prepare_runtime,
    validate_direct_elf64,
};
use niyam_syntax::Diagnostic;

const MODEL: &str = include_str!("../../../proofs/Native.lean");
const RUNTIME_REPORT: &str = "'NiyamGenerated.runtime_ok' does not depend on any axioms";
const NATIVE_REPORT: &str = "'NiyamGenerated.native_ok' does not depend on any axioms";
/// Expected axiom-free report for the generated structural byte-match theorem
/// binding `runtimeCode` across both branch arms to decoded x86-64 bytes.
///
/// Topic: native-bytes certificate generation
const NATIVE_LOWER_EXACT_REPORT: &str =
    "'NiyamGenerated.native_lower_exact' does not depend on any axioms";
/// Expected axiom-free report for the generated end-to-end lowering theorem
/// combining ELF64 header validation, both-branch byte correspondence, and `runtimeCode`.
///
/// Topic: native-bytes certificate generation
const NATIVE_LOWERING_REPORT: &str =
    "'NiyamGenerated.native_lowering_ok' does not depend on any axioms";

/// Validate actual file bytes. The bounded calculation region starts at file
/// offset 176; stop is the emitter's declared output-adapter boundary.
/// Checks independent ELF64 layout invariants, emits canonical LF certificate
/// text binding `runtimeCode` across both branch paths to decoded bytes, and
/// rejects arbitrary user Lean source or unpinned checkers.
///
/// Topic: native-bytes certificate generation
pub fn check_native_bytes(
    proof: &CheckedProof,
    bytes: &[u8],
    stop: usize,
) -> Result<String, Diagnostic> {
    let fault = bytes
        .len()
        .checked_sub(12)
        .ok_or_else(|| err("E_NATIVE_SCOPE", "missing fault stub"))?;
    if bytes.len() > 512 || stop <= 176 || stop >= fault {
        return Err(err("E_NATIVE_SCOPE", "invalid bounded calculation region"));
    }
    validate_direct_elf64(bytes, 512)?;
    let (_, runtime) = prepare_runtime(proof)?;
    let list = bytes
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let text = normalize_lf(&format!(
        r#"{runtime}
{MODEL}
namespace NiyamGenerated
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def nativeBytes : List Nat := [{list}]
def nativeStop : Nat := {stop}
def nativeFault : Nat := {fault}
def nativeWitness : Nat := match witness with
  | .num n => n.val
  | .boolean b => NiyamNative.boolWord b
theorem native_ok :
    NiyamNative.check nativeBytes nativeStop nativeFault = some [nativeWitness] := by
  rfl
theorem native_lower_exact :
    NiyamNative.lowerMatches nativeBytes nativeStop nativeFault runtimeCode = true := by
  rfl
theorem native_lowering_ok :
    NiyamNative.validElfHeader nativeBytes = true ∧
    NiyamNative.controlFlow nativeBytes nativeStop nativeFault = true ∧
    ∃ s', NiyamNative.Steps nativeBytes nativeFault {{ pc := 176 }} s' ∧
      s'.pc = nativeStop ∧ s'.stack = [NiyamNative.encodeValue witness] :=
  NiyamNative.check_lowered_program nativeBytes nativeStop nativeFault
    runtimeCode witness native_lower_exact runtime_ok
#print axioms native_ok
#print axioms native_lower_exact
#print axioms native_lowering_ok
end NiyamGenerated
"#
    ));
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &text,
        &lean,
        &[
            AXIOM_REPORT,
            RUNTIME_REPORT,
            NATIVE_REPORT,
            NATIVE_LOWER_EXACT_REPORT,
            NATIVE_LOWERING_REPORT,
            "'NiyamNative.join_existing' does not depend on any axioms",
            "'NiyamNative.bool_not' does not depend on any axioms",
            "'NiyamNative.add_agrees' does not depend on any axioms",
            "'NiyamNative.sub_agrees' does not depend on any axioms",
            "'NiyamNative.mul_agrees' does not depend on any axioms",
            "'NiyamNative.add_no_wrap' does not depend on any axioms",
            "'NiyamNative.sub_no_borrow' does not depend on any axioms",
            "'NiyamNative.mul_no_wrap' does not depend on any axioms",
            "'NiyamNative.add_carry' does not depend on any axioms",
            "'NiyamNative.sub_borrow' does not depend on any axioms",
            "'NiyamNative.mul_carry' does not depend on any axioms",
            "'NiyamNative.deterministic' does not depend on any axioms",
            "'NiyamNative.div_agrees' does not depend on any axioms",
            "'NiyamNative.rem_agrees' does not depend on any axioms",
            "'NiyamNative.cmp_agrees' does not depend on any axioms",
            "'NiyamNative.Steps.trans' does not depend on any axioms",
            "'NiyamNative.matchLower_corresponds' does not depend on any axioms",
            "'NiyamNative.lower_branch_both_paths' does not depend on any axioms",
            "'NiyamNative.check_lowered_program' does not depend on any axioms",
        ],
    )?;
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a `CheckedProof` fixture without invoking Lean so boundary checks
    /// and runtime certificate reuse can be exercised directly.
    ///
    /// Topic: tests
    fn fixture_proof(source: &str) -> CheckedProof {
        let (text, value) = crate::prepare(source).unwrap();
        CheckedProof {
            source: source.to_owned(),
            text,
            ir_artifact: String::new(),
            ir_hash: String::new(),
            value,
        }
    }

    /// Verify `check_native_bytes` enforces fault-stub, size, ELF64 layout, and
    /// calculation boundary checks and fails closed on unverified bytes without panicking.
    ///
    /// Topic: tests
    #[test]
    fn check_native_bytes_enforces_bounds_and_fails_closed() {
        let proof = fixture_proof("fn main() -> U64 { 20 + 22 }");
        for (bytes, stop) in [
            (vec![0u8; 11], 5),
            (vec![0u8; 513], 200),
            (vec![0u8; 220], 176),
            (vec![0u8; 220], 208),
        ] {
            let err = check_native_bytes(&proof, &bytes, stop).unwrap_err();
            assert_eq!(err.code, "E_NATIVE_SCOPE");
        }
        let (_, runtime_text) = prepare_runtime(&proof).unwrap();
        assert!(runtime_text.contains("theorem runtime_ok"));
        assert!(runtime_text.contains("def runtimeCode"));
        let err = check_native_bytes(&proof, &vec![0u8; 220], 190).unwrap_err();
        assert_eq!(err.code, "E_ELF_LAYOUT");
    }
}
