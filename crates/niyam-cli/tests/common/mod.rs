//! Shared CLI invocation and negative-gate helpers used by both `tests/cli.rs`
//! and `tests/r7_direct_elf.rs` across all host platforms.

use std::{
    path::Path,
    process::{Command, Output},
};

/// Execute the compiled `niyam` binary in `cwd` with `args` and capture its
/// status, stdout, and stderr; called by `tests/cli.rs`, `tests/cli_helpers`,
/// and `tests/r7_direct_elf.rs`.
///
/// Topic: tests
pub fn run_cli(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(cwd)
        .args(args)
        .output()
        .unwrap()
}

/// Assert that a direct-ELF build command fails closed with `E_PROOF_TOOL` when
/// `NIYAM_LEAN` points to a missing or unpinned binary, without creating
/// `target/niyam`; called by `tests/cli.rs` and `tests/r7_direct_elf.rs`.
///
/// Topic: tests
pub fn assert_lean_tool_rejected(cwd: &Path, lean_path: &str, cmd: &str, src: &str, budget: &str) {
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(cwd)
        .env("NIYAM_LEAN", lean_path)
        .args([cmd, src, budget])
        .output()
        .unwrap();
    assert!(!out.status.success(), "{cmd} with {lean_path}");
    assert!(out.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("E_PROOF_TOOL"),
        "{cmd} with {lean_path}: {stderr}"
    );
    assert!(!cwd.join("target/niyam").exists());
}

/// Assert that a direct-ELF verify command fails closed with `E_MANIFEST` on a
/// malformed, stale-version, or CRLF manifest; called by `tests/cli_helpers`
/// and `tests/r7_direct_elf.rs`.
///
/// Topic: tests
pub fn assert_manifest_rejected(cwd: &Path, verify_cmd: &str, bundle: &str, budget: &str) {
    let out = run_cli(cwd, &[verify_cmd, bundle, budget]);
    assert!(!out.status.success(), "{verify_cmd}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("E_MANIFEST"), "{verify_cmd}: {stderr}");
}
