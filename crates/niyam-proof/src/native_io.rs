//! Independent proof replay for compact U64 argv/decimal-output adapters.
//! The model includes decoded instruction/branch layout and checked block
//! semantics. It does not claim general x86 or kernel ABI verification.
use super::{check_reports, env, err};
use niyam_syntax::Diagnostic;

const MODEL: &str = include_str!("../../../proofs/NativeIO.lean");

/// Certifies the actual complete emitted ELF, including header, prefix and
/// suffix. The middle calculation remains the responsibility of its profile.
pub fn check_compact_io(bytes: &[u8]) -> Result<String, Diagnostic> {
    if !(317..=512).contains(&bytes.len()) {
        return Err(err("E_IO_MODEL", "invalid compact ELF extent"));
    }
    let list = bytes
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(",");
    let text = format!(
        r#"{MODEL}
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace NiyamIOGenerated
open NiyamNativeIO
def actualImage : List Nat := [{list}]
theorem exact_io_decode : admittedImage actualImage := rfl
theorem parser_ok (argc : Nat) (arg : List Nat) :
    decodedParse actualImage argc arg=some (parseSpec argc arg) :=
  decoded_parser actualImage exact_io_decode argc arg
theorem printer_ok (n : Nat) (hn : n<word) :
    ∃ xs, decodedPrint actualImage n=some (xs++[10]) ∧ valid xs ∧
       0<xs.length ∧ xs.length≤20 ∧ 11≤31-xs.length ∧ xs.length+1≤21 ∧
       canonical n xs ∧ decodedParse actualImage 2 xs=some (some n) :=
  decoded_printer actualImage exact_io_decode n hn
theorem printer_instruction_trace (n d : Nat) (hn : n<word) (z : Bool) :
    ∃ xs r, decodedPrint actualImage n=some (xs++[10]) ∧
      PrintReach printerCode ⟨18,n,d,31,[10],z⟩ r ∧
      r.pc=36 ∧ r.a=0 ∧ r.bytes=xs++[10] := by
  obtain ⟨xs,hp,_,_,_,_,_,_,_⟩ := printer_roundtrip n hn
  obtain ⟨r,hr,hpc,ha,hb,_⟩ := printer_execution 20 n d 31 [10] (xs++[10]) z
    (by decide) (Nat.le_refl _) hp
  refine ⟨xs,r,?_,hr,hpc,ha,hb⟩
  unfold decodedPrint
  rw [if_pos exact_io_decode]
  exact hp
theorem parser_reads (arg : List Nat) : readCount 0 0 arg≤21 := by
  exact read_bound 0 0 arg (Nat.zero_le _)
theorem output_status (requested returned : Nat) :
    writeStatus requested returned=0 ↔ returned=requested := write_status_ok requested returned
#print axioms printer_instruction_trace
#print axioms parser_reads
#print axioms output_status
#print axioms exact_io_decode
#print axioms parser_ok
#print axioms printer_ok
end NiyamIOGenerated
"#
    );
    // Every theorem named in the embedded model must be axiom-free,
    // as must the six generated theorems.
    let mut reports: Vec<String> = MODEL
        .lines()
        .filter_map(|line| line.strip_prefix("#print axioms "))
        .map(|name| format!("'NiyamNativeIO.{name}' does not depend on any axioms"))
        .collect();
    if reports.len() != 33 {
        return Err(err("E_IO_MODEL", "unexpected adapter theorem count"));
    }
    for name in [
        "exact_io_decode",
        "parser_ok",
        "printer_ok",
        "parser_reads",
        "output_status",
        "printer_instruction_trace",
    ] {
        reports.push(format!(
            "'NiyamIOGenerated.{name}' does not depend on any axioms"
        ));
    }
    let refs: Vec<_> = reports.iter().map(String::as_str).collect();
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&text, &lean, &refs)?;
    Ok(text)
}
