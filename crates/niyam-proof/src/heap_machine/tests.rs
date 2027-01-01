//! Unit and Lean 4.19.0 kernel replay tests for M8.7/M8.8 heap machines.

use super::*;

/// Canonical M8.7 single-mapping fixture (`examples/heap_word.nym`).
///
/// Topic: tests
const GOOD_SINGLE: &str = include_str!("../../../../examples/heap_word.nym");

/// Canonical M8.8 multi-mapping conditional branch fixture with scoped borrows.
///
/// Topic: tests
const GOOD_MULTI_BRANCH: &str = r#"fn main(n: U64) -> U64
    requires n <= 1023
    ensures result <= 2068
{
    let a0 = alloc_words(n + 2);
    let b0 = alloc_words(n + 2);
    let a1 = move(a0);
    let b1 = move(b0);
    let out = if n < 16 {
        let a2 = write_word(a1, 0, n + 5);
        let b2 = write_word(b1, n, n + 9);
        let ba = borrow_shared(a2);
        let va = read_word(ba, 0);
        let ea = end_borrow(ba);
        let vb = read_word(b2, n);
        let fa = free(a2);
        let fb = free(b2);
        va + vb
    } else {
        let a2 = write_word(a1, n, n + 3);
        let b2 = write_word(b1, 1, n + 11);
        let bm = borrow_mut(b2);
        let wm = write_word(bm, 1, n + 12);
        let vb = read_word(bm, 1);
        let eb = end_borrow(bm);
        let va = read_word(a2, n);
        let fa = free(a2);
        let fb = free(b2);
        va + vb
    };
    out
}
"#;

/// Canonical M8.8 multi-mapping bounded loop fixture with interval-checked index.
///
/// Topic: tests
const GOOD_MULTI_LOOP: &str = r#"fn main(n: U64) -> U64
    requires n <= 1023
    ensures result <= 1050
{
    let a0 = alloc_words(n + 16);
    let b0 = alloc_words(n + 2);
    let a1 = move(a0);
    let b1 = move(b0);
    let idx = repeat_verified(n, 0, state >= 0 && state <= 15, if state < 8 { state + 1 } else { state - 1 });
    let a2 = write_word(a1, idx, idx + 5);
    let b2 = write_word(b1, n, n + 7);
    let ba = borrow_shared(a2);
    let va = read_word(ba, idx);
    let ea = end_borrow(ba);
    let vb = read_word(b2, n);
    let fa = free(a2);
    let fb = free(b2);
    va + vb
}
"#;

/// Verify M8.7 heap-machine admission, lifetime rejections, and canonical LF
/// parity identically across LF and CRLF fixture inputs.
///
/// Topic: tests
#[test]
fn heap_admission_and_lifetimes() {
    let good_lf = normalize_lf(GOOD_SINGLE);
    let good_crlf = good_lf.replace('\n', "\r\n");
    let checked_lf = prepare(&good_lf).unwrap();
    let checked_crlf = prepare(&good_crlf).unwrap();
    assert_eq!(checked_lf.text, checked_crlf.text);
    assert_eq!(checked_lf.memory_text, checked_crlf.memory_text);
    assert!(!checked_lf.text.contains('\r'));
    for bad in [
        good_lf.replace("1048575", "1048576"),
        good_lf.replace("n + 1", "n + 0"),
        good_lf.replace("write_word(owner", "write_word(block"),
        good_lf.replace("read_word(written", "read_word(owner"),
        good_lf.replace("free(written)", "free(owner)"),
        good_lf.replace("n + 7", "n + 2147483648"),
        good_lf.replace("1048582", "1048581"),
        good_lf.replace("    value\n", "    written\n"),
        good_crlf.replace("    value\r\n", "    written\r\n"),
    ] {
        let err = prepare(&bad).expect_err(&bad);
        assert!(
            err.span.end > err.span.start || err.span.start > 0,
            "expected spanned diagnostic: {err}"
        );
    }
}

/// Assert that each `(source, expected_code)` fixture fails closed in
/// `prepare` with the exact diagnostic code and a non-zero source span.
///
/// Topic: tests
fn assert_adversarial_rejected(cases: &[(String, &str)]) {
    for (bad, expected_code) in cases {
        let err = prepare(bad).expect_err(&format!("expected {expected_code} for:\n{bad}"));
        assert_eq!(
            err.code, *expected_code,
            "wrong diagnostic code for:\n{bad}\ngot: {err}"
        );
        assert!(
            err.span.end > err.span.start || err.span.start > 0,
            "expected non-zero source span for {expected_code}: {err}"
        );
    }
}

/// Verify M8.8 multi-mapping conditional branch and loop admission and
/// canonical LF/CRLF certificate parity.
///
/// Topic: tests
#[test]
fn multi_mapping_branch_loop_admission_and_lf_parity() {
    let br_lf = prepare(GOOD_MULTI_BRANCH).unwrap();
    let br_crlf = prepare(&GOOD_MULTI_BRANCH.replace('\n', "\r\n")).unwrap();
    assert_eq!(br_lf.text, br_crlf.text);
    assert_eq!(br_lf.memory_text, br_crlf.memory_text);
    assert!(matches!(br_lf.plan(), HeapPlan::MultiBranch(_)));

    let lp_lf = prepare(GOOD_MULTI_LOOP).unwrap();
    let lp_crlf = prepare(&GOOD_MULTI_LOOP.replace('\n', "\r\n")).unwrap();
    assert_eq!(lp_lf.text, lp_crlf.text);
    assert_eq!(lp_lf.memory_text, lp_crlf.memory_text);
    assert!(matches!(lp_lf.plan(), HeapPlan::MultiLoop(_)));
}

/// Verify fail-closed spanned diagnostics for bounds, uninitialized reads,
/// invalid mapping IDs, moved handles, double free, and use-after-free.
///
/// Topic: tests
#[test]
fn multi_mapping_adversarial_bounds_and_lifetimes() {
    let cases = [
        (
            GOOD_MULTI_BRANCH.replace("write_word(a1, 0, n + 5)", "write_word(a1, 2, n + 5)"),
            "E_HEAP_BOUNDS",
        ),
        (
            GOOD_MULTI_BRANCH
                .replace("write_word(b1, n, n + 9)", "write_word(b1, n + 2, n + 9)"),
            "E_HEAP_BOUNDS",
        ),
        (
            GOOD_MULTI_BRANCH.replace("read_word(ba, 0)", "read_word(ba, 1)"),
            "E_HEAP_UNINIT",
        ),
        (
            GOOD_MULTI_BRANCH
                .replace("write_word(a1, 0, n + 5)", "write_word(ghost, 0, n + 5)"),
            "E_HEAP_INVALID_ID",
        ),
        (
            GOOD_MULTI_BRANCH.replace("read_word(b2, n)", "read_word(n, 0)"),
            "E_HEAP_INVALID_ID",
        ),
        (
            GOOD_MULTI_BRANCH.replace("write_word(a1, 0, n + 5)", "write_word(a0, 0, n + 5)"),
            "E_HEAP_LIFETIME",
        ),
        (
            GOOD_MULTI_BRANCH.replace(
                "        let fa = free(a2);",
                "        let fa = free(a2);\n        let fa2 = free(a2);",
            ),
            "E_HEAP_DOUBLE_FREE",
        ),
        (
            GOOD_MULTI_BRANCH.replace(
                "        let fa = free(a2);\n        let fb = free(b2);",
                "        let fa = free(a2);\n        let bad = read_word(a2, 0);\n        let fb = free(b2);",
            ),
            "E_HEAP_USE_AFTER_FREE",
        ),
        (
            GOOD_MULTI_BRANCH
                .replace("n <= 1023", "n <= 524287")
                .replace("result <= 2068", "result <= 2000000"),
            "E_HEAP_LIMIT",
        ),
    ];
    assert_adversarial_rejected(&cases);
}

/// Verify fail-closed spanned diagnostics for M2 borrow conflicts, asymmetric
/// branch cleanup, branch-local leaks, loop-bound violations, and loop leaks.
///
/// Topic: tests
#[test]
fn multi_mapping_adversarial_borrows_and_control_flow() {
    let cases = [
        (
            GOOD_MULTI_BRANCH.replace(
                "        let fb = free(b2);\n        va + vb\n    };",
                "        va + vb\n    };",
            ),
            "E_HEAP_BRANCH_CLEANUP",
        ),
        (
            GOOD_MULTI_BRANCH.replace(
                "        let a2 = write_word(a1, 0, n + 5);",
                "        let leak = alloc_words(n + 1);\n        let a2 = write_word(a1, 0, n + 5);",
            ),
            "E_HEAP_BRANCH_CLEANUP",
        ),
        (
            GOOD_MULTI_BRANCH.replace(
                "        let va = read_word(ba, 0);",
                "        let bad = write_word(ba, 0, n + 1);\n        let va = read_word(ba, 0);",
            ),
            "E_HEAP_BORROW",
        ),
        (
            GOOD_MULTI_BRANCH.replace(
                "        let vb = read_word(bm, 1);",
                "        let bad = read_word(b2, 1);\n        let vb = read_word(bm, 1);",
            ),
            "E_HEAP_BORROW",
        ),
        (
            GOOD_MULTI_BRANCH.replace(
                "        let va = read_word(ba, 0);",
                "        let bad = borrow_mut(a2);\n        let va = read_word(ba, 0);",
            ),
            "E_HEAP_BORROW",
        ),
        (
            GOOD_MULTI_BRANCH.replace("        let ea = end_borrow(ba);\n", ""),
            "E_HEAP_BORROW",
        ),
        (
            GOOD_MULTI_BRANCH.replace(
                "        let ea = end_borrow(ba);",
                "        let ea = end_borrow(ba);\n        let ea2 = end_borrow(ba);",
            ),
            "E_HEAP_BORROW",
        ),
        (
            GOOD_MULTI_LOOP
                .replace("state <= 15", "state <= 16")
                .replace("result <= 1050", "result <= 1100"),
            "E_HEAP_BOUNDS",
        ),
        (
            GOOD_MULTI_LOOP.replace("state + 1", "state + 10"),
            "E_CUSTOM_LOOP_INVARIANT",
        ),
        (
            GOOD_MULTI_LOOP.replace("state + 1", "free(a1)"),
            "E_HEAP_LOOP_CLEANUP",
        ),
        (
            GOOD_MULTI_LOOP.replace("    let fb = free(b2);\n", ""),
            "E_HEAP_LEAK",
        ),
    ];
    assert_adversarial_rejected(&cases);
}

/// Exercise pinned Lean 4.19.0 kernel verification for M8.7 single-mapping
/// certificates, M2 memory certificates, and ABI-byte mutation rejection.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn heap_decode_and_error_theorems() {
    let p = check_heap(GOOD_SINGLE).unwrap();
    let bytes = [
        73, 137, 196, 77, 137, 229, 73, 255, 197, 73, 193, 229, 3, 49, 255, 76, 137, 238, 186, 3,
        0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255, 69, 49, 201, 184, 9, 0, 0,
        0, 15, 5, 72, 61, 1, 240, 255, 255, 115, 51, 73, 137, 198, 77, 137, 231, 73, 193, 231, 3,
        77, 1, 247, 76, 137, 224, 72, 5, 7, 0, 0, 0, 73, 137, 7, 77, 139, 39, 76, 137, 247, 76,
        137, 238, 184, 11, 0, 0, 0, 15, 5, 72, 133, 192, 117, 13, 76, 137, 224, 235, 16, 106, 3,
        95, 106, 60, 88, 15, 5, 106, 4, 95, 106, 60, 88, 15, 5,
    ];
    assert!(p.certify(&bytes).is_ok());
    for pos in [11, 25, 40, 53, 65, 72, 80, 89, 99, 105, 113] {
        let mut changed = bytes;
        changed[pos] ^= 1;
        assert!(p.certify(&changed).is_err(), "changed ABI byte {pos}");
    }
}

/// Exercise pinned Lean 4.19.0 kernel verification for M8.8 multi-mapping
/// conditional branch and loop programs (both `proofs/Memory.lean` and
/// `proofs/HeapMachine.lean`) and verify tampered certificates fail closed.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn multi_mapping_branch_and_loop_lean_replay() {
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    let br = check_heap(GOOD_MULTI_BRANCH).unwrap();
    let bad_mem = br.memory_certificate().replace(
        "clean thenFinal.slots = true := rfl",
        "clean preState.slots = true := rfl",
    );
    assert_ne!(bad_mem, br.memory_certificate());
    assert!(check_text(&bad_mem, &lean).is_err());

    let lp = check_heap(GOOD_MULTI_LOOP).unwrap();
    let bad_lp = lp.memory_certificate().replace(
        "clean memFinal.slots = true := rfl",
        "clean memFinal.slots = false := rfl",
    );
    assert_ne!(bad_lp, lp.memory_certificate());
    assert!(check_text(&bad_lp, &lean).is_err());
}
