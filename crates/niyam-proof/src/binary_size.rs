//! Exact finite byte-list size certificate. Not an instruction-semantics proof.
use super::{check_text, env, err};
use niyam_syntax::Diagnostic;

/// Check a literal byte list against an explicit file-size budget, then return
/// the exact Lean certificate text. Serialization to/from disk remains trusted.
///
/// Topic: binary-size certificate generation
pub fn check_binary_size(bytes: &[u8], budget: u64) -> Result<String, Diagnostic> {
    if bytes.len() > 512 {
        return Err(err(
            "E_BINARY_LIMIT",
            "byte certificate limited to 512 bytes",
        ));
    }
    if bytes.len() as u64 > budget {
        return Err(err(
            "E_BINARY_BUDGET",
            "executable exceeds declared byte budget",
        ));
    }
    let list = bytes
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let text = format!(
        "set_option maxRecDepth 4096\nnamespace NiyamGenerated\ndef bytes : List Nat := [{list}]\n\
         theorem program_ok : bytes.length = {} ∧ bytes.length ≤ {budget} := by\n  \
         exact ⟨rfl, of_decide_eq_true rfl⟩\n#print axioms program_ok\nend NiyamGenerated\n",
        bytes.len()
    );
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&text, &lean)?;
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn budget_and_certificate_bound() {
        assert_eq!(
            check_binary_size(&[0; 2], 1).unwrap_err().code,
            "E_BINARY_BUDGET"
        );
        assert_eq!(
            check_binary_size(&[0; 513], 999).unwrap_err().code,
            "E_BINARY_LIMIT"
        );
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn exact_size_certificate() {
        let text = check_binary_size(&[0, 255, 42], 3).unwrap();
        assert!(text.contains("[0, 255, 42]"));
        let invalid = text.replace("bytes.length ≤ 3", "bytes.length ≤ 2");
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&invalid, &lean).is_err());
    }
}
