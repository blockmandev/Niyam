//! Concrete validation of executable bytes against an independent Lean decoder.
//! The calculation region is modeled, not ELF loading or the output adapter.
use super::{
    AXIOM_REPORT, CheckedProof, check_reports, env, err, normalize_lf, runtime::prepare_runtime,
};
use niyam_syntax::Diagnostic;

const MODEL: &str = include_str!("../../../proofs/Native.lean");
const RUNTIME_REPORT: &str = "'NiyamGenerated.runtime_ok' does not depend on any axioms";
const NATIVE_REPORT: &str = "'NiyamGenerated.native_ok' does not depend on any axioms";

/// Validate actual file bytes. The bounded calculation region starts at file
/// offset 176; stop is the emitter's declared output-adapter boundary.
/// Emits canonical LF certificate text and rejects arbitrary user Lean source.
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
#print axioms native_ok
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

    /// Verify `check_native_bytes` enforces fault-stub, size, and calculation
    /// boundary checks and fails closed on unverified bytes without panicking.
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
        assert_ne!(err.code, "E_NATIVE_SCOPE");
    }
}
