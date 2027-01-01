//! Bundle-verification, tamper-injection, and Linux ELF execution helpers
//! extracted from `crates/niyam-cli/tests/cli.rs` to keep every integration test
//! concise and avoid duplicated manifest-forgery code.

use crate::common::{assert_manifest_rejected, run_cli};
use std::{fs, path::Path};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::process::Command;

/// Compute lowercase hex SHA-256 of a file using pure safe Rust
/// (`niyam_core::Sha256`) so cross-platform tamper tests do not depend on POSIX
/// `sha256sum`; called by `forge_manifest_entry`.
///
/// Topic: tests
pub fn sha256_file(path: &Path) -> String {
    let mut hasher = niyam_core::Sha256::new();
    hasher.update(&fs::read(path).unwrap());
    hasher.finalize_hex()
}

/// Build a bundle using `cmd`, assert exit 0, and return the trimmed relative
/// bundle path; called across `tests/cli.rs` and `tests/cli_helpers`.
///
/// Topic: tests
pub fn build_bundle(cwd: &Path, cmd: &str, src: &str, budget: &str) -> String {
    let built = run_cli(cwd, &[cmd, src, budget]);
    assert!(
        built.status.success(),
        "{cmd} {src}: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    String::from_utf8(built.stdout).unwrap().trim().to_string()
}

/// Rewrite one `<key>=<sha256>` entry in a recorded `manifest.txt` to match the
/// current bytes of `path`; called by `assert_forged_file_rejected`.
///
/// Topic: tests
pub fn forge_manifest_entry(recorded: &str, key: &str, path: &Path) -> String {
    let hash = sha256_file(path);
    let prefix = format!("{key}=");
    recorded
        .lines()
        .map(|line| {
            if line.starts_with(&prefix) {
                format!("{key}={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect()
}

/// Overwrite `file` in `bundle` with `mutated`, recompute its SHA-256 in
/// `manifest.txt`, assert `verify_cmd` fails closed with `expected_err`, and
/// restore both original files; returns captured stderr for extra assertions.
///
/// Topic: tests
pub fn assert_forged_file_rejected(
    cwd: &Path,
    verify_cmd: &str,
    bundle: &str,
    budget: &str,
    file: &str,
    mutated: &[u8],
    expected_err: &str,
) -> String {
    let dir = cwd.join(bundle);
    let target = dir.join(file);
    let manifest = dir.join("manifest.txt");
    let orig_bytes = fs::read(&target).unwrap();
    let orig_manifest = fs::read_to_string(&manifest).unwrap();
    fs::write(&target, mutated).unwrap();
    fs::write(
        &manifest,
        forge_manifest_entry(&orig_manifest, file, &target),
    )
    .unwrap();
    let denied = run_cli(cwd, &[verify_cmd, bundle, budget]);
    let stderr = String::from_utf8_lossy(&denied.stderr).into_owned();
    assert!(
        !denied.status.success(),
        "{verify_cmd} accepted forged {file}"
    );
    if !expected_err.is_empty() {
        assert!(
            stderr.contains(expected_err),
            "{verify_cmd} missing {expected_err}: {stderr}"
        );
    }
    fs::write(&target, orig_bytes).unwrap();
    fs::write(&manifest, orig_manifest).unwrap();
    stderr
}

/// Assert that replacing `current_hdr` with `stale_hdr` (and optionally
/// rewriting LF to CRLF when `check_crlf` is true) fails closed with
/// `E_MANIFEST`, then restore the original `manifest.txt`.
///
/// Topic: tests
pub fn assert_stale_manifest_rejected(
    cwd: &Path,
    verify_cmd: &str,
    bundle: &str,
    budget: &str,
    current_hdr: &str,
    stale_hdr: &str,
    check_crlf: bool,
) {
    let manifest = cwd.join(bundle).join("manifest.txt");
    let recorded = fs::read_to_string(&manifest).unwrap();
    fs::write(&manifest, recorded.replacen(current_hdr, stale_hdr, 1)).unwrap();
    assert_manifest_rejected(cwd, verify_cmd, bundle, budget);
    if check_crlf {
        fs::write(&manifest, recorded.replace('\n', "\r\n")).unwrap();
        assert_manifest_rejected(cwd, verify_cmd, bundle, budget);
    }
    fs::write(&manifest, recorded).unwrap();
}

/// Rebuild `src` with `build_cmd` and assert the emitted `program` bytes match
/// `expected_bytes` identically; called by `tests/cli.rs` and `tests/cli_helpers`.
///
/// Topic: tests
pub fn assert_clean_rebuild_exact(
    cwd: &Path,
    build_cmd: &str,
    src: &str,
    budget: &str,
    expected_bytes: &[u8],
) {
    let rebuilt = build_bundle(cwd, build_cmd, src, budget);
    assert_eq!(
        fs::read(cwd.join(&rebuilt).join("program")).unwrap(),
        expected_bytes
    );
}

/// Run the tamper, stale/CRLF manifest, certificate-corruption, deterministic
/// rebuild, and nontrivial value-width checks for
/// `tiny_proof_budget_and_tamper_gate`.
///
/// Topic: tests
pub fn verify_tiny_tamper_and_edges(cwd: &Path, good: &str, bundle: &str, original: &[u8]) {
    let dir = cwd.join(bundle);
    let binary = dir.join("program");
    let mut modified = original.to_vec();
    modified[221] = b'!';
    fs::write(&binary, &modified).unwrap();
    assert!(
        !run_cli(cwd, &["verify-tiny", bundle, "222"])
            .status
            .success()
    );
    fs::write(&binary, original).unwrap();
    assert_forged_file_rejected(
        cwd,
        "verify-tiny",
        bundle,
        "222",
        "program",
        &modified,
        "E_BINARY",
    );
    assert_stale_manifest_rejected(
        cwd,
        "verify-tiny",
        bundle,
        "222",
        "niyam-tiny-v1",
        "niyam-tiny-v0",
        true,
    );
    fs::write(dir.join("size.lean"), "tampered").unwrap();
    assert!(
        !run_cli(cwd, &["verify-tiny", bundle, "222"])
            .status
            .success()
    );
    assert_clean_rebuild_exact(cwd, "build-tiny", good, "222", original);
    verify_tiny_edge_outputs(cwd);
}

/// Build and validate direct-ELF tiny binaries for zero, `u64::MAX`, `true`,
/// and `false`; called by `verify_tiny_tamper_and_edges`.
///
/// Topic: tests
fn verify_tiny_edge_outputs(cwd: &Path) {
    for (source, expected) in [
        ("fn main() -> U64 { 0 }", "0\n"),
        (
            "fn main() -> U64 { 18446744073709551615 }",
            "18446744073709551615\n",
        ),
        ("fn main() -> Bool { true }", "true\n"),
        ("fn main() -> Bool { false }", "false\n"),
    ] {
        fs::write(cwd.join("edge.nym"), source).unwrap();
        let relative = build_bundle(cwd, "build-tiny", "edge.nym", "240");
        let edge_bin = cwd.join(&relative).join("program");
        let edge_bytes = fs::read(&edge_bin).unwrap();
        niyam_proof::validate_direct_elf64(&edge_bytes, 240).unwrap();
        assert!(edge_bytes.ends_with(expected.as_bytes()));
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let result = Command::new(&edge_bin).output().unwrap();
            assert!(result.status.success());
            assert_eq!(result.stdout, expected.as_bytes());
        }
    }
}

/// Run budget, output-adapter forgery, stale-manifest, tampered-certificate,
/// and deterministic rebuild checks on the first `native_checked` fixture.
///
/// Topic: tests
pub fn verify_native_checked_first_bundle(cwd: &Path, bundle: &str, data: &[u8]) {
    assert_eq!(data.len(), 302);
    assert!(
        run_cli(cwd, &["verify-native-checked", bundle, "512"])
            .status
            .success()
    );
    let too_small = run_cli(cwd, &["build-native-checked", "test.nym", "301"]);
    assert!(!too_small.status.success());
    assert!(too_small.stdout.is_empty());
    let mut modified = data.to_vec();
    // Output-adapter tampering is rejected by exact regeneration even when
    // manifest SHA-256 is recomputed.
    modified[208] ^= 1;
    assert_forged_file_rejected(
        cwd,
        "verify-native-checked",
        bundle,
        "512",
        "program",
        &modified,
        "E_NATIVE_BYTES",
    );
    assert_stale_manifest_rejected(
        cwd,
        "verify-native-checked",
        bundle,
        "512",
        "niyam-native-checked-v2",
        "niyam-native-checked-v1",
        false,
    );
    fs::write(cwd.join(bundle).join("native.lean"), "tampered").unwrap();
    assert!(
        !run_cli(cwd, &["verify-native-checked", bundle, "512"])
            .status
            .success()
    );
    assert_clean_rebuild_exact(cwd, "build-native-checked", "test.nym", "512", data);
}

/// Run replay, budget, cross-profile, certificate-tamper, forged-program,
/// stale-manifest, and clean-rebuild checks for
/// `compact_input_proof_replay_and_tamper_rejection`.
///
/// Topic: tests
pub fn verify_compact_input_tamper_and_rebuild(cwd: &Path, bundle: &str, original: &[u8]) {
    let dir = cwd.join(bundle);
    assert!(
        run_cli(cwd, &["verify-input-compact", bundle, "333"])
            .status
            .success()
    );
    assert!(
        !run_cli(cwd, &["verify-input-compact", bundle, "332"])
            .status
            .success()
    );
    assert!(
        !run_cli(cwd, &["verify-input-rewrite", bundle, "333"])
            .status
            .success()
    );
    let certificate = dir.join("compact.lean");
    let proof = fs::read(&certificate).unwrap();
    fs::write(&certificate, b"tampered").unwrap();
    assert!(
        !run_cli(cwd, &["verify-input-compact", bundle, "333"])
            .status
            .success()
    );
    fs::write(&certificate, proof).unwrap();
    assert_forged_file_rejected(
        cwd,
        "verify-input-compact",
        bundle,
        "333",
        "program",
        b"#!/bin/sh\necho TAMPERED\n",
        "E_NATIVE_BYTES",
    );
    assert_stale_manifest_rejected(
        cwd,
        "verify-input-compact",
        bundle,
        "333",
        "niyam-input-compact-v2",
        "niyam-input-compact-v1",
        false,
    );
    assert!(
        run_cli(cwd, &["verify-input-compact", bundle, "333"])
            .status
            .success()
    );
    assert_clean_rebuild_exact(cwd, "build-input-compact", "test.nym", "333", original);
}

/// Assert that executing `exe` on every `(input, expected)` `U64` pair exits
/// with status 0 and prints `{expected}\n`; Linux x86-64 helper for `tests/cli.rs`.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn assert_u64_outputs(exe: &Path, cases: &[(u64, u64)]) {
    for &(x, y) in cases {
        let out = Command::new(exe).arg(x.to_string()).output().unwrap();
        assert!(out.status.success(), "{x}");
        assert_eq!(out.stdout, format!("{y}\n").as_bytes());
    }
}

/// Assert that executing `exe` on every invalid `argv` slice exits with checked
/// fault code 2 and empty stdout; Linux x86-64 helper for `tests/cli.rs`.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn assert_fault_args(exe: &Path, invalid_cases: &[&[&str]]) {
    for args in invalid_cases {
        let out = Command::new(exe).args(*args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
    }
}

/// Verify tighter budget rejection, tampered `input.lean` rejection, and
/// forged-manifest executable rejection (`E_NATIVE_BYTES`, no `PASS`) for
/// `input_universal_native_and_replay` on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn verify_input_universal_tamper(cwd: &Path, bundle: &str) {
    let dir = cwd.join(bundle);
    assert!(
        !run_cli(cwd, &["build-input", "test.nym", "440"])
            .status
            .success()
    );
    let proof = dir.join("input.lean");
    let original = fs::read(&proof).unwrap();
    fs::write(&proof, b"tampered").unwrap();
    assert!(
        !run_cli(cwd, &["verify-input", bundle, "512"])
            .status
            .success()
    );
    fs::write(&proof, original).unwrap();
    let stderr = assert_forged_file_rejected(
        cwd,
        "verify-input",
        bundle,
        "512",
        "program",
        b"#!/bin/sh\necho TAMPERED\n",
        "E_NATIVE_BYTES",
    );
    assert!(!stderr.contains("PASS"));
}

/// Assert that two compiled executables agree on exit code and stdout for every
/// argument list; Linux x86-64 helper for `optimized_input_eliminates_only_proven_guards`.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn assert_differential_args(lhs: &Path, rhs: &Path, arg_sets: &[Vec<&str>]) {
    for args in arg_sets {
        let a = Command::new(lhs).args(args).output().unwrap();
        let b = Command::new(rhs).args(args).output().unwrap();
        assert_eq!(
            (a.status.code(), a.stdout),
            (b.status.code(), b.stdout),
            "{args:?}"
        );
    }
}

/// Verify forged-executable and tampered-`loop.lean` rejection for `while` and
/// `while-machine` bundles on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn verify_while_profile_tamper(cwd: &Path, verify_cmd: &str, bundle: &str) {
    assert_forged_file_rejected(
        cwd,
        verify_cmd,
        bundle,
        "512",
        "program",
        b"#!/bin/sh\necho TAMPERED\n",
        "E_NATIVE_BYTES",
    );
    assert!(run_cli(cwd, &[verify_cmd, bundle, "512"]).status.success());
    fs::write(cwd.join(bundle).join("loop.lean"), "tampered").unwrap();
    assert!(!run_cli(cwd, &[verify_cmd, bundle, "512"]).status.success());
}

/// Mutate the stack/frame store displacement (`[rsp + 8]` -> `bad_disp`),
/// verify forged-manifest rejection (`E_NATIVE_BYTES`), clean restore, and
/// tampered `loop.lean` rejection; Linux x86-64 helper for stack/frame machine tests.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn verify_frame_slot_tamper(cwd: &Path, verify_cmd: &str, bundle: &str, bad_disp: u8) {
    let dir = cwd.join(bundle);
    let mut mutated = fs::read(dir.join("program")).unwrap();
    let pos = mutated
        .windows(5)
        .position(|x| x == [0x48, 0x89, 0x44, 0x24, 8])
        .unwrap();
    mutated[pos + 4] = bad_disp;
    assert_forged_file_rejected(
        cwd,
        verify_cmd,
        bundle,
        "512",
        "program",
        &mutated,
        "E_NATIVE_BYTES",
    );
    assert!(run_cli(cwd, &[verify_cmd, bundle, "512"]).status.success());
    fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(!run_cli(cwd, &[verify_cmd, bundle, "512"]).status.success());
}
