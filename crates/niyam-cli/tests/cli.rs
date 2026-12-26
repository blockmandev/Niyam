use std::process::Command;

#[test]
fn eval_reference_only() {
    let example = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/square.nym");
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .args(["eval", example])
        .output()
        .unwrap();
    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "25");
    assert!(String::from_utf8_lossy(&output.stderr).contains("UNVERIFIED"));
}

#[test]
fn strict_commands_fail_closed() {
    for cmd in ["check", "build", "run", "verify"] {
        let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
            .args([cmd, "missing.nym"])
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("E_PROOF_UNAVAILABLE"));
    }
}

#[test]
fn division_by_zero_fails() {
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/reject_div_zero.nym"
    );
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .args(["eval", example])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("E_DIV_ZERO"));
}
