#![forbid(unsafe_code)]

use std::process::Command;

/// Format a bundle manifest with caller-supplied version, model, and hashed artifact bytes.
///
/// Called by `m1_verify_rejects_malformed_and_stale_bundles` to construct valid and mutated
/// manifests for negative bundle admission tests.
///
/// Topic: tests
fn build_test_manifest(
    ver: &str,
    model: &str,
    src: &str,
    ir_bytes: &[u8],
    proof: &str,
    rust_src: &str,
    fake_bin: &[u8],
) -> String {
    format!(
        "{ver}\n\
         model={model}\n\
         verification=canonical-ir-modular-contracts-and-exact-rebuild\n\
         rust=1.101.0\n\
         lean=4.19.0-6caaee842e94\n\
         target=x86_64-unknown-linux-gnu\n\
         program.nym={}\n\
         program.nyir={}\n\
         proof.lean={}\n\
         native.rs={}\n\
         program={}\n",
        niyam_core::sha256_hex(src.as_bytes()),
        niyam_core::sha256_hex(ir_bytes),
        niyam_core::sha256_hex(proof.as_bytes()),
        niyam_core::sha256_hex(rust_src.as_bytes()),
        niyam_core::sha256_hex(fake_bin),
    )
}

/// Exercise `niyam eval` across M1 acceptance fixtures (valid U64/Bool, guarded
/// division, short-circuiting, numeric boundaries) and negative diagnostic rejections.
///
/// Topic: tests
#[test]
fn m1_eval_parity_and_negative_diagnostics() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-m1-eval").unwrap();
    let cli = env!("CARGO_BIN_EXE_niyam");

    for (name, src, expected) in [
        (
            "square.nym",
            "fn square(x: U64) -> U64 { x * x } fn main() -> U64 { square(5) }",
            "25",
        ),
        (
            "add1.nym",
            "fn add1(x: U64) -> U64 { x + 1 } fn main() -> U64 { add1(41) }",
            "42",
        ),
        ("bool.nym", "fn main() -> Bool { true && !false }", "true"),
        (
            "guarded_div.nym",
            "fn safe_div(a: U64, b: U64) -> U64 { if b == 0 { 0 } else { a / b } }
             fn main() -> U64 { safe_div(20, 0) + safe_div(20, 4) }",
            "5",
        ),
        (
            "short_circuit.nym",
            "fn main() -> Bool { false && (1 / 0 == 0) }",
            "false",
        ),
        (
            "boundary_max.nym",
            "fn main() -> U64 { 18446744073709551615 - 0 }",
            "18446744073709551615",
        ),
    ] {
        let file = temp.path().join(name);
        std::fs::write(&file, src).unwrap();
        let out = Command::new(cli)
            .args(["eval", file.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
        assert!(String::from_utf8_lossy(&out.stderr).contains("UNVERIFIED"));
    }

    for (name, src, code) in [
        ("bad_type.nym", "fn main() -> U64 { true }", "E_TYPE"),
        (
            "dup.nym",
            "fn main() -> U64 { let x = 1; let x = 2; x }",
            "E_DUPLICATE",
        ),
        ("missing.nym", "fn main() -> U64 { nope(1) }", "E_NAME"),
        (
            "cycle.nym",
            "fn a() -> U64 { b() } fn b() -> U64 { a() } fn main() -> U64 { a() }",
            "E_RECURSION",
        ),
        (
            "overflow.nym",
            "fn main() -> U64 { 18446744073709551615 + 1 }",
            "E_ARITH",
        ),
        ("underflow.nym", "fn main() -> U64 { 0 - 1 }", "E_ARITH"),
        ("divzero.nym", "fn main() -> U64 { 7 / 0 }", "E_DIV_ZERO"),
        ("remzero.nym", "fn main() -> U64 { 7 % 0 }", "E_DIV_ZERO"),
        (
            "big_exec.nym",
            "fn main() -> U64 { 18446744073709551616 }",
            "E_LITERAL",
        ),
        ("bad_main.nym", "fn main(x: U64) -> U64 { x }", "E_MAIN"),
        ("chain.nym", "fn main() -> Bool { 1 < 2 < 3 }", "E_PARSE"),
    ] {
        let file = temp.path().join(name);
        std::fs::write(&file, src).unwrap();
        let out = Command::new(cli)
            .args(["eval", file.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{name} should fail");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(code),
            "{name}: expected {code}, got {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Verify `niyam verify` fails closed with stable diagnostic codes on stale bundle
/// versions, model mismatches, hash mismatches, and malformed/forged `program.nyir`.
///
/// Topic: tests
#[test]
fn m1_verify_rejects_malformed_and_stale_bundles() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-m1-verify").unwrap();
    let dir = temp.path();
    let cli = env!("CARGO_BIN_EXE_niyam");

    let src = "fn main() -> U64 { 42 }\n";
    let checked = niyam_core::check(niyam_syntax::parse(src).unwrap(), true).unwrap();
    let ir_art = checked.ir().encode_artifact();
    let proof = "-- unverified placeholder\n";
    let rust_src = "fn main() { println!(\"{}\", 42u64); }\n";
    let fake_bin = b"fake-binary";

    std::fs::write(dir.join("program.nym"), src).unwrap();
    std::fs::write(dir.join("program.nyir"), &ir_art).unwrap();
    std::fs::write(dir.join("proof.lean"), proof).unwrap();
    std::fs::write(dir.join("native.rs"), rust_src).unwrap();
    std::fs::write(dir.join("program"), fake_bin).unwrap();

    let tampered_ir = ir_art.replace("(u64 42)", "(u64 43)");
    let cases: [(&str, &str, &str, &[u8], &str); 4] = [
        (
            "niyam-bundle-v3",
            "core-model-v1",
            &ir_art,
            ir_art.as_bytes(),
            "E_MANIFEST",
        ),
        (
            "niyam-bundle-v4",
            "core-model-v0",
            &ir_art,
            ir_art.as_bytes(),
            "E_MANIFEST",
        ),
        (
            "niyam-bundle-v4",
            "core-model-v1",
            &tampered_ir,
            ir_art.as_bytes(),
            "E_BUNDLE",
        ),
        (
            "niyam-bundle-v4",
            "core-model-v1",
            &tampered_ir,
            tampered_ir.as_bytes(),
            "E_IR_HASH",
        ),
    ];

    for (ver, model, disk_ir, manifest_ir, expected_code) in cases {
        std::fs::write(dir.join("program.nyir"), disk_ir).unwrap();
        let manifest = build_test_manifest(ver, model, src, manifest_ir, proof, rust_src, fake_bin);
        std::fs::write(dir.join("manifest.txt"), manifest).unwrap();
        let out = Command::new(cli)
            .args(["verify", dir.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(expected_code),
            "expected {expected_code}, got {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Exercise `niyam check` end-to-end under pinned Lean 4.19.0 for modular M1
/// executables, library mode (no `main`), and negative contract/safety rejections.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean via NIYAM_LEAN"]
fn m1_cli_check_modular_and_library_gate() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-m1-check").unwrap();
    let cli = env!("CARGO_BIN_EXE_niyam");

    let mod_src = "fn add1(x: U64) -> U64 requires x < 18446744073709551615 ensures result == x + 1 { x + 1 }
                   fn add2(y: U64) -> U64 requires y < 18446744073709551614 ensures result == y + 2 { let t = add1(y); add1(t) }
                   fn safe_div(a: U64, b: U64) -> U64 ensures result <= a { if b == 0 { 0 } else { a / b } }
                   fn main() -> U64 ensures result == 47 { add2(40) + safe_div(20, 4) + safe_div(20, 0) }";
    let mod_file = temp.path().join("modular.nym");
    std::fs::write(&mod_file, mod_src).unwrap();
    let out = Command::new(cli)
        .args(["check", mod_file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "47");
    assert!(String::from_utf8_lossy(&out.stderr).contains("PASS"));

    // Library module (no main) checks cleanly via `niyam check`.
    let lib_src = "fn safe_div(a: U64, b: U64) -> U64 ensures result <= a { if b == 0 { 0 } else { a / b } }
                   fn big(x: U64) -> U64 requires x + 1 < 18446744073709551616 ensures result == x + 1 { x + 1 }";
    let lib_file = temp.path().join("lib.nym");
    std::fs::write(&lib_file, lib_src).unwrap();
    let out = Command::new(cli)
        .args(["check", lib_file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "OK");

    // Negative rejections fail closed with empty stdout and non-zero exit.
    for (name, bad) in [
        (
            "false_post.nym",
            "fn main() -> U64 ensures result == 43 { 42 }",
        ),
        (
            "bad_call_pre.nym",
            "fn add1(x: U64) -> U64 requires x < 18446744073709551615 { x + 1 }
             fn main() -> U64 { add1(18446744073709551615) }",
        ),
        (
            "false_main_pre.nym",
            "fn main() -> U64 requires false { 42 }",
        ),
    ] {
        let f = temp.path().join(name);
        std::fs::write(&f, bad).unwrap();
        let out = Command::new(cli)
            .args(["check", f.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{name} must be rejected");
        assert!(out.stdout.is_empty());
    }
}
