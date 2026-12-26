//! Concrete validation of executable bytes against an independent Lean decoder.
//! The calculation region is modeled, not ELF loading or the output adapter.
use super::{AXIOM_REPORT, CheckedProof, check_reports, env, err, runtime::check_runtime};
use niyam_eval::Value;
use niyam_syntax::Diagnostic;

const MODEL: &str = include_str!("../../../proofs/Native.lean");
const RUNTIME_REPORT: &str = "'NiyamGenerated.runtime_ok' does not depend on any axioms";
const NATIVE_REPORT: &str = "'NiyamGenerated.native_ok' does not depend on any axioms";

/// Validate actual file bytes. The bounded calculation region starts at file
/// offset 176; stop is the emitter's declared output-adapter boundary.
/// No arbitrary user-supplied Lean source is accepted.
pub fn check_native_bytes(
    proof: &CheckedProof,
    bytes: &[u8],
    stop: usize,
) -> Result<String, Diagnostic> {
    if !matches!(proof.value(), Value::U64(_)) {
        return Err(err(
            "E_NATIVE_SCOPE",
            "native-byte profile requires a U64 main result",
        ));
    }
    let fault = bytes
        .len()
        .checked_sub(12)
        .ok_or_else(|| err("E_NATIVE_SCOPE", "missing fault stub"))?;
    if bytes.len() > 512 || stop <= 176 || stop >= fault {
        return Err(err("E_NATIVE_SCOPE", "invalid bounded calculation region"));
    }
    let (_, runtime) = check_runtime(proof)?;
    let list = bytes
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let text = format!(
        r#"{runtime}
{MODEL}
namespace NiyamGenerated
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def nativeBytes : List Nat := [{list}]
def nativeStop : Nat := {stop}
def nativeFault : Nat := {fault}
def nativeWitness : Option Nat := match witness with
  | .num n => some n.val
  | .boolean _ => none
theorem native_ok :
    NiyamNative.check nativeBytes nativeStop nativeFault =
      nativeWitness.map (fun n => [n]) ∧
    (nativeWitness.isSome = true) := by
  exact ⟨rfl, rfl⟩
#print axioms native_ok
end NiyamGenerated
"#
    );
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &text,
        &lean,
        &[
            AXIOM_REPORT,
            RUNTIME_REPORT,
            NATIVE_REPORT,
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
