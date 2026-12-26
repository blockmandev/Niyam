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
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/verified_main.nym"
    );
    for cmd in ["check", "build", "run"] {
        let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
            .env("NIYAM_LEAN", "/no/such/niyam-lean")
            .args([cmd, example])
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("E_PROOF_TOOL"));
    }
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .args(["verify", "no-such-bundle"])
        .output()
        .unwrap();
    assert!(!output.status.success());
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

#[test]
#[ignore = "requires pinned Lean and native Rust toolchain"]
fn strict_native_build_and_tamper_rejection() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-test").unwrap();
    let good = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/universal_add.nym"
    );
    let bad = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/reject_contract.nym"
    );
    let cli = env!("CARGO_BIN_EXE_niyam");
    let invoke = |args: &[&str]| {
        Command::new(cli)
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let denied = invoke(&["build", bad]);
    assert!(!denied.status.success());
    assert!(!temp.path().join("target/niyam").exists());
    let built = invoke(&["build", good]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let relative = String::from_utf8(built.stdout).unwrap();
    let bundle = relative.trim();
    assert!(invoke(&["verify", bundle]).status.success());
    let native = Command::new(temp.path().join(bundle).join("program"))
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&native.stdout).trim(), "42");
    let binary = temp.path().join(bundle).join("program");
    let original = std::fs::read(&binary).unwrap();
    let mut tampered = original.clone();
    tampered.push(0);
    std::fs::write(&binary, tampered).unwrap();
    assert!(!invoke(&["verify", bundle]).status.success());
    std::fs::write(&binary, original).unwrap();
    std::fs::write(temp.path().join(bundle).join("proof.lean"), "tampered").unwrap();
    assert!(!invoke(&["verify", bundle]).status.success());
    let ran = invoke(&["run", good]);
    assert!(ran.status.success());
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "42");
}

#[test]
fn memory_command_fails_closed_without_checker() {
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/ownership.nymem"
    );
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["memory-check", example])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("E_PROOF_TOOL"));
}

#[test]
#[ignore = "requires pinned Lean via NIYAM_LEAN"]
fn memory_cli_proof_gate() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-memory-test").unwrap();
    let good = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/ownership.nymem"
    );
    let bad = temp.path().join("leak.nymem");
    std::fs::write(&bad, "budget 4\nalloc a 4\n").unwrap();
    let cli = env!("CARGO_BIN_EXE_niyam");
    let output = Command::new(cli)
        .args(["memory-check", good])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("no native execution"));
    let output = Command::new(cli)
        .arg("memory-check")
        .arg(&bad)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("E_PROOF_REJECTED"));
    let output = Command::new(cli)
        .current_dir(temp.path())
        .args(["build", good])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(!temp.path().join("target/niyam").exists());
}
