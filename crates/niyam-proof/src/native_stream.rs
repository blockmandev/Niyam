//! E3: source-bound register-only first-square stream and independent
//! fixed native block decoder. No runtime collection or heap is admitted.
use super::{AXIOM_REPORT, check_reports, check_text, env, err, normalize_lf};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};

const MODEL: &str = include_str!("../../../proofs/NativeStream.lean");
const DECIDE: &str = "(of_decide_eq_true rfl)";
const MAX_ROOT: u64 = u32::MAX as u64;

pub struct CheckedNativeStream {
    source: String,
    text: String,
    limit: u32,
    divisor: u64,
}
impl CheckedNativeStream {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn limit(&self) -> u32 {
        self.limit
    }
    pub fn divisor(&self) -> u64 {
        self.divisor
    }

    /// Bind emitted stream-scan core bytes to the checked obligation using
    /// canonical LF text across Windows and Unix checkouts.
    ///
    /// Topic: native-stream certificate generation
    pub fn certify(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        if bytes.len() != 73 {
            return Err(err("E_STREAM_CORE", "expected 73-byte block"));
        }
        let list = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let l = self.limit;
        let d = self.divisor;
        let mut text = normalize_lf(&format!(
            r#"{}
namespace NiyamGenerated
open NiyamNativeStream
def streamBytes : List Nat := [{list}]
theorem exact_stream_decode : decodeCore streamBytes=some ({l},{d}) := rfl
theorem stream_admitted (n : Nat) (hn : n≤{l}) :
    decodedRun streamBytes n=some (scan {d} 1 n) ∧ Spec {d} 1 n (scan {d} 1 n) :=
  decoded_admitted streamBytes {l} {d} n exact_stream_decode hn
theorem stream_rejected (n : Nat) (hn : {l}<n) :
    decodedRun streamBytes n=none := decoded_rejected streamBytes {l} {d} n exact_stream_decode hn
theorem stream_word_safe (n i : Nat) (hn : n≤{l}) (hi : i<n) :
    i+1≤n ∧ i+1<wordLimit ∧ (i+1)*(i+1)<wordLimit ∧ 0<{d} ∧ {d}<wordLimit :=
  safe_iteration n i {d} (Nat.le_trans hn {DECIDE}) hi {DECIDE} {DECIDE}
#print axioms exact_stream_decode
#print axioms stream_admitted
#print axioms stream_rejected
#print axioms stream_word_safe
"#,
            self.text
        ));
        let mut reports = vec![
            AXIOM_REPORT,
            "'NiyamGenerated.exact_stream_decode' does not depend on any axioms",
            "'NiyamGenerated.stream_admitted' does not depend on any axioms",
            "'NiyamGenerated.stream_rejected' does not depend on any axioms",
            "'NiyamGenerated.stream_word_safe' does not depend on any axioms",
        ];
        if u64::from(l) * u64::from(l) < d {
            text.push_str(&normalize_lf(&format!(
                r#"
theorem stream_full_scan (n : Nat) (hn : n≤{l}) :
    decodedRun streamBytes n=some (Search.miss n) := by
  have h : n*n<{d} := Nat.lt_of_le_of_lt (Nat.mul_le_mul hn hn) {DECIDE}
  rw [(stream_admitted n hn).1,full_scan n {d} h]
#print axioms stream_full_scan
"#
            )));
            reports.push("'NiyamGenerated.stream_full_scan' does not depend on any axioms");
        }
        text.push_str("end NiyamGenerated\n");
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        check_reports(&text, &lean, &reports)?;
        Ok(text)
    }

    /// Certify both the 73-byte single-worker native stream core and the
    /// bounded `NiyamScalableStream` multi-worker/distributed envelope for
    /// `workers` (`1..=64`).
    ///
    /// Topic: native-stream certificate generation
    pub fn certify_scalable(&self, bytes: &[u8], workers: usize) -> Result<String, Diagnostic> {
        let mut combined = self.certify(bytes)?;
        let scalable =
            super::verify_scalable_stream_certificate(self.limit, self.divisor, workers)?;
        combined.push('\n');
        combined.push_str(&scalable);
        Ok(combined)
    }
}
fn scope() -> Diagnostic {
    err(
        "E_STREAM_SCOPE",
        "expected fn main(n: U64) -> U64 requires n <= limit ensures result <= bound { stream_first_square(n, divisor) }",
    )
}
fn named(e: &Expr, n: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(s) if s==n)
}
fn le_literal(e: &Expr, name: &str) -> Result<u64, Diagnostic> {
    if let ExprKind::Binary(Op::Le, a, b) = &e.kind
        && named(a, name)
        && let ExprKind::Number(k) = b.kind
    {
        Ok(k)
    } else {
        Err(scope())
    }
}
/// Validate a bounded native-stream program and assemble its canonical LF
/// Lean proof obligation text.
///
/// Topic: native-stream certificate generation
fn prepare(source: &str) -> Result<CheckedNativeStream, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope());
    };
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(scope());
    };
    if f.name != "main" || f.result != Type::U64 || param == "result" || !f.body.bindings.is_empty()
    {
        return Err(scope());
    }
    let limit = le_literal(f.requires.as_ref().ok_or_else(scope)?, param)?;
    let post = le_literal(f.ensures.as_ref().ok_or_else(scope)?, "result")?;
    if limit > MAX_ROOT {
        return Err(err("E_STREAM_BOUNDS", "root exceeds U64 square bound"));
    }
    let ExprKind::Call(name, args) = &f.body.result.kind else {
        return Err(scope());
    };
    let [input, literal] = args.as_slice() else {
        return Err(scope());
    };
    if name != "stream_first_square" || !named(input, param) {
        return Err(scope());
    }
    let ExprKind::Number(divisor) = literal.kind else {
        return Err(scope());
    };
    if divisor == 0 {
        return Err(err("E_STREAM_DIVISOR", "divisor must be positive"));
    }
    if post < limit * limit {
        return Err(err(
            "E_STREAM_POST",
            "result bound must cover limit squared",
        ));
    }
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamNativeStream
theorem program_ok (n : Nat) (hn : n≤{limit}) :
    output (scan {divisor} 1 n)≤{post} ∧ n≤maxRoot ∧ 0<{divisor} ∧ {divisor}<wordLimit := by
  exact ⟨Nat.le_trans (result_bound n {divisor} {limit} hn) {DECIDE},
    Nat.le_trans hn {DECIDE}, {DECIDE}, {DECIDE}⟩
#print axioms program_ok
end NiyamGenerated
"#
    ));
    Ok(CheckedNativeStream {
        source: source.to_owned(),
        text,
        limit: limit as u32,
        divisor,
    })
}
pub fn check_native_stream(source: &str) -> Result<CheckedNativeStream, Diagnostic> {
    let proof = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&proof.text, &lean)?;
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/native_stream.nym");
    #[test]
    fn admission_and_boundary() {
        assert!(prepare(GOOD).is_ok());
        for bad in [
            GOOD.replace("9999", "0"),
            GOOD.replace("9999", "n"),
            GOOD.replace("1000000000", "4294967296"),
            GOOD.replace("1000000000000000000", "999"),
            GOOD.replace("stream_first_square(n", "stream_first_square(1"),
            GOOD.replace("stream_first_square", "stream_find_any"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
        assert!(prepare(include_str!("../../../examples/native_stream_full.nym")).is_ok());
        assert!(prepare(include_str!("../../../examples/native_stream_boundary.nym")).is_ok());
    }

    /// Verify `certify_scalable` rejects truncated core bytes and out-of-range
    /// worker counts fail-closed before launching Lean.
    ///
    /// Topic: tests
    #[test]
    fn certify_scalable_rejects_bad_core_and_workers() {
        let proof = prepare(GOOD).unwrap();
        assert_eq!(
            proof.certify_scalable(&[0u8; 72], 4).unwrap_err().code,
            "E_STREAM_CORE"
        );
        // Zero/excess worker checks fail before Lean when testing the scalable envelope directly.
        assert_eq!(
            super::super::verify_scalable_stream_certificate(proof.limit(), proof.divisor(), 0)
                .unwrap_err()
                .code,
            "E_EXEC_BOUNDS"
        );
        assert_eq!(
            super::super::verify_scalable_stream_certificate(proof.limit(), proof.divisor(), 65)
                .unwrap_err()
                .code,
            "E_EXEC_BOUNDS"
        );
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn exact_decoder_and_tamper() {
        let p = check_native_stream(GOOD).unwrap();
        // Independent expected block, including 1e9 limit and 9999 divisor.
        let bytes = [
            72, 137, 199, 65, 186, 0, 202, 154, 59, 76, 57, 215, 119, 47, 72, 185, 15, 39, 0, 0, 0,
            0, 0, 0, 69, 49, 192, 73, 57, 248, 115, 25, 73, 255, 192, 76, 137, 192, 73, 247, 224,
            73, 137, 193, 72, 247, 241, 72, 133, 210, 117, 231, 76, 137, 200, 235, 16, 49, 192,
            235, 12, 191, 2, 0, 0, 0, 184, 60, 0, 0, 0, 15, 5,
        ];
        assert!(p.certify(&bytes).is_ok());
        for pos in [5, 13, 16, 28, 33, 39, 45, 50, 51, 55, 60, 66] {
            let mut changed = bytes;
            changed[pos] ^= 1;
            assert!(p.certify(&changed).is_err(), "changed byte {pos}");
        }
    }
}
