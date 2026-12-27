//! M8.7: single dynamic mapping and linear lease, source-bound ABI block proof.
use super::{AXIOM_REPORT, check_reports, check_text, env, err};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};
use std::collections::HashSet;

const MODEL: &str = include_str!("../../../proofs/HeapMachine.lean");
const DECIDE: &str = "(of_decide_eq_true rfl)";
pub struct CheckedHeap {
    source: String,
    text: String,
    limit: u64,
    increment: u32,
}
impl CheckedHeap {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn limit(&self) -> u64 {
        self.limit
    }
    pub fn increment(&self) -> u32 {
        self.increment
    }
    pub fn certify(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        if bytes.len() > 256 {
            return Err(scope());
        }
        let list = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let k = self.increment;
        let l = self.limit;
        let text = format!(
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
        );
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        check_reports(
            &text,
            &lean,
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
}
fn scope() -> Diagnostic {
    err(
        "E_HEAP_SCOPE",
        "expected one alloc_words(n + 1), move, write_word(owner,n,n + literal), read_word, free, then return scalar",
    )
}
fn named(e: &Expr, n: &str) -> bool {
    matches!(&e.kind,ExprKind::Name(s) if s==n)
}
fn binary(e: &Expr, op: Op, n: &str) -> Result<u64, Diagnostic> {
    if let ExprKind::Binary(o, a, b) = &e.kind
        && *o == op
        && named(a, n)
        && let ExprKind::Number(k) = b.kind
    {
        return Ok(k);
    }
    Err(scope())
}
fn call<'a>(e: &'a Expr, fun: &str) -> Result<&'a [Expr], Diagnostic> {
    if let ExprKind::Call(f, args) = &e.kind
        && f == fun
    {
        Ok(args)
    } else {
        Err(scope())
    }
}
fn prepare(source: &str) -> Result<CheckedHeap, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope());
    };
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(scope());
    };
    if f.name != "main" || f.result != Type::U64 || param == "result" {
        return Err(scope());
    }
    let limit = binary(f.requires.as_ref().ok_or_else(scope)?, Op::Le, param)?;
    let post = binary(f.ensures.as_ref().ok_or_else(scope)?, Op::Le, "result")?;
    if limit >= 1048576 {
        return Err(err("E_HEAP_LIMIT", "requested mapping may exceed 8 MiB"));
    }
    let [
        (block, _, a),
        (owner, _, b),
        (written, _, c),
        (value, _, d),
        (released, _, e),
    ] = f.body.bindings.as_slice()
    else {
        return Err(scope());
    };
    let names = HashSet::from([
        param.as_str(),
        "result",
        block.as_str(),
        owner.as_str(),
        written.as_str(),
        value.as_str(),
        released.as_str(),
    ]);
    if names.len() != 7 {
        return Err(err("E_HEAP_LIFETIME", "binding names must be unique"));
    }
    let [count] = call(a, "alloc_words")? else {
        return Err(scope());
    };
    if binary(count, Op::Add, param)? != 1 {
        return Err(err(
            "E_HEAP_BOUNDS",
            "mapping extent must be input plus one word",
        ));
    }
    let [old] = call(b, "move")? else {
        return Err(scope());
    };
    if !named(old, block) {
        return Err(err("E_HEAP_LIFETIME", "move requires current owner"));
    }
    let [w, index, val] = call(c, "write_word")? else {
        return Err(scope());
    };
    if !named(w, owner) || !named(index, param) {
        return Err(err(
            "E_HEAP_LIFETIME",
            "write requires live owner and admitted last-word index",
        ));
    }
    let k = binary(val, Op::Add, param)?;
    if k >= 2147483648 {
        return Err(err(
            "E_HEAP_IMMEDIATE",
            "add literal must fit nonnegative signed32",
        ));
    }
    let [r, idx] = call(d, "read_word")? else {
        return Err(scope());
    };
    if !named(r, written) || !named(idx, param) {
        return Err(err(
            "E_HEAP_LIFETIME",
            "read requires initialized last word and current owner",
        ));
    }
    let [free] = call(e, "free")? else {
        return Err(scope());
    };
    if !named(free, written) || !named(&f.body.result, value) {
        return Err(err(
            "E_HEAP_LIFETIME",
            "release current owner once and return copied scalar",
        ));
    }
    if limit.checked_add(k).is_none_or(|max| post < max) {
        return Err(err("E_HEAP_POST", "result upper bound too narrow"));
    }
    let text = format!(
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
    );
    Ok(CheckedHeap {
        source: source.to_owned(),
        text,
        limit,
        increment: k as u32,
    })
}
pub fn check_heap(source: &str) -> Result<CheckedHeap, Diagnostic> {
    let p = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&p.text, &lean)?;
    Ok(p)
}
#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/heap_word.nym");
    #[test]
    fn heap_admission_and_lifetimes() {
        assert!(prepare(GOOD).is_ok());
        for bad in [
            GOOD.replace("1048575", "1048576"),
            GOOD.replace("n + 1", "n + 0"),
            GOOD.replace("write_word(owner", "write_word(block"),
            GOOD.replace("read_word(written", "read_word(owner"),
            GOOD.replace("free(written)", "free(owner)"),
            GOOD.replace("n + 7", "n + 2147483648"),
            GOOD.replace("1048582", "1048581"),
            GOOD.replace("    value\n", "    written\n"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn heap_decode_and_error_theorems() {
        let p = check_heap(GOOD).unwrap();
        let bytes = [
            73, 137, 196, 77, 137, 229, 73, 255, 197, 73, 193, 229, 3, 49, 255, 76, 137, 238, 186,
            3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255, 69, 49, 201, 184,
            9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 115, 51, 73, 137, 198, 77, 137, 231, 73,
            193, 231, 3, 77, 1, 247, 76, 137, 224, 72, 5, 7, 0, 0, 0, 73, 137, 7, 77, 139, 39, 76,
            137, 247, 76, 137, 238, 184, 11, 0, 0, 0, 15, 5, 72, 133, 192, 117, 13, 76, 137, 224,
            235, 16, 106, 3, 95, 106, 60, 88, 15, 5, 106, 4, 95, 106, 60, 88, 15, 5,
        ];
        assert!(p.certify(&bytes).is_ok());
        for pos in [11, 25, 40, 53, 65, 72, 80, 89, 99, 105, 113] {
            let mut changed = bytes;
            changed[pos] ^= 1;
            assert!(p.certify(&changed).is_err(), "changed ABI byte {pos}");
        }
    }
}
