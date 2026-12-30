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

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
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
    // Attack: replacing both the program and its bundle-local digest must
    // never authenticate the executable. Verify must not execute the script.
    let manifest = temp.path().join(bundle).join("manifest.txt");
    let original_manifest = std::fs::read_to_string(&manifest).unwrap();
    std::fs::write(
        &binary,
        b"#!/bin/sh\nprintf 'TAMPERED\\n'\ntouch executed-tampered\n",
    )
    .unwrap();
    let hash = Command::new("sha256sum").arg(&binary).output().unwrap();
    assert!(hash.status.success());
    let hash_text = String::from_utf8(hash.stdout).unwrap();
    let digest = hash_text.split_whitespace().next().unwrap();
    let rewritten = original_manifest
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={digest}")
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    std::fs::write(&manifest, rewritten).unwrap();
    let denied = invoke(&["verify", bundle]);
    assert!(!denied.status.success());
    assert!(String::from_utf8_lossy(&denied.stderr).contains("E_NATIVE_BYTES"));
    assert!(!String::from_utf8_lossy(&denied.stderr).contains("PASS"));
    assert!(!temp.path().join("executed-tampered").exists());
    std::fs::write(&manifest, original_manifest).unwrap();
    std::fs::write(&binary, &original).unwrap();
    assert!(invoke(&["verify", bundle]).status.success());
    // Independent builds from different staging paths must be byte-identical.
    let second = invoke(&["build", good]);
    assert!(second.status.success());
    let second_path = String::from_utf8(second.stdout).unwrap();
    assert_eq!(
        std::fs::read(temp.path().join(second_path.trim()).join("program")).unwrap(),
        original
    );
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

#[test]
fn tiny_fail_closed_without_lean() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-tiny-test").unwrap();
    let good = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/universal_add.nym"
    );
    let result = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(temp.path())
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-tiny", good, "222"])
        .output()
        .unwrap();
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    assert!(!temp.path().join("target/niyam").exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn tiny_proof_budget_and_tamper_gate() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-tiny-test").unwrap();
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
    for (source, limit) in [(good, "221"), (bad, "512")] {
        let failure = invoke(&["build-tiny", source, limit]);
        assert!(!failure.status.success());
        assert!(failure.stdout.is_empty());
        assert!(!temp.path().join("target/niyam").exists());
    }
    let built = invoke(&["build-tiny", good, "222"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let relative = String::from_utf8(built.stdout).unwrap();
    let bundle = relative.trim();
    let dir = temp.path().join(bundle);
    assert!(invoke(&["verify-tiny", bundle, "222"]).status.success());
    assert!(!invoke(&["verify-tiny", bundle, "221"]).status.success());
    assert!(!invoke(&["verify-tiny", bundle, "223"]).status.success());
    let binary = dir.join("program");
    let original = fs::read(&binary).unwrap();
    assert_eq!(original.len(), 222);
    let result = Command::new(&binary).output().unwrap();
    assert!(result.status.success());
    assert_eq!(result.stdout, b"42\n");
    let mut modified = original.clone();
    modified[221] = b'!';
    fs::write(&binary, modified).unwrap();
    assert!(!invoke(&["verify-tiny", bundle, "222"]).status.success());
    fs::write(&binary, original.clone()).unwrap();
    fs::write(dir.join("size.lean"), "tampered").unwrap();
    assert!(!invoke(&["verify-tiny", bundle, "222"]).status.success());
    let second = invoke(&["build-tiny", good, "222"]);
    assert!(second.status.success());
    let second_path = String::from_utf8(second.stdout).unwrap();
    assert_eq!(
        fs::read(temp.path().join(second_path.trim()).join("program")).unwrap(),
        original
    );
    // Exercise nontrivial output widths, boolean type and maximum U64.
    for (source, expected) in [
        ("fn main() -> U64 { 0 }", "0\n"),
        (
            "fn main() -> U64 { 18446744073709551615 }",
            "18446744073709551615\n",
        ),
        ("fn main() -> Bool { true }", "true\n"),
        ("fn main() -> Bool { false }", "false\n"),
    ] {
        fs::write(temp.path().join("edge.nym"), source).unwrap();
        let built = invoke(&["build-tiny", "edge.nym", "240"]);
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        let relative = String::from_utf8(built.stdout).unwrap();
        let result = Command::new(temp.path().join(relative.trim()).join("program"))
            .output()
            .unwrap();
        assert!(result.status.success());
        assert_eq!(result.stdout, expected.as_bytes());
    }
}

#[test]
fn runtime_missing_checker_fails_closed() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-runtime-test").unwrap();
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/runtime_arithmetic.nym"
    );
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(temp.path())
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-runtime", source, "512"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert!(!temp.path().join("target/niyam").exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn runtime_differential_budget_and_replay() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-runtime-test").unwrap();
    let cli = env!("CARGO_BIN_EXE_niyam");
    let invoke = |args: &[&str]| {
        Command::new(cli)
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    fs::write(
        temp.path().join("test.nym"),
        "fn main() -> U64 { 18446744073709551615 + 1 }",
    )
    .unwrap();
    assert!(
        !invoke(&["build-runtime", "test.nym", "512"])
            .status
            .success()
    );
    assert!(!temp.path().join("target/niyam").exists());
    let fixtures = [
        (
            "fn main() -> U64 { let a = 7; let b = 6; if a > b { a * b } else { 0 } }",
            "42",
        ),
        ("fn main() -> U64 { if false { 1 / 0 } else { 42 } }", "42"),
        ("fn main() -> Bool { false && (1 / 0 == 0) }", "false"),
        ("fn main() -> Bool { true || (1 / 0 == 0) }", "true"),
        ("fn main() -> Bool { !false }", "true"),
        (
            "fn main() -> U64 { 18446744073709551615 / 1 }",
            "18446744073709551615",
        ),
        ("fn main() -> U64 { 0 * 42 }", "0"),
        (include_str!("../../../examples/universal_add.nym"), "42"),
        (
            "fn f(x: U64, y: U64) -> U64 requires x <= 20 && y <= 22 ensures result == x + y { x + y } fn main() -> U64 { let a = 20; f(a,22) }",
            "42",
        ),
    ];
    let mut first = true;
    for (source, expected) in fixtures {
        fs::write(temp.path().join("test.nym"), source).unwrap();
        let reference = invoke(&["check", "test.nym"]);
        assert!(
            reference.status.success(),
            "{}",
            String::from_utf8_lossy(&reference.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&reference.stdout).trim(), expected);
        let out = invoke(&["build-runtime", "test.nym", "512"]);
        assert!(
            out.status.success(),
            "{}: {}",
            source,
            String::from_utf8_lossy(&out.stderr)
        );
        let bundle = String::from_utf8(out.stdout).unwrap();
        let bundle = bundle.trim();
        let path = temp.path().join(bundle).join("program");
        let data = fs::read(&path).unwrap();
        let native = Command::new(&path).output().unwrap();
        assert!(native.status.success());
        assert_eq!(native.stdout, reference.stdout);
        if first {
            first = false;
            assert!(invoke(&["verify-runtime", bundle, "512"]).status.success());
            let budget = (data.len() - 1).to_string();
            let rejected = invoke(&["build-runtime", "test.nym", &budget]);
            assert!(!rejected.status.success());
            assert!(rejected.stdout.is_empty());
            let mut changed = data.clone();
            changed[200] ^= 1;
            fs::write(&path, changed).unwrap();
            assert!(!invoke(&["verify-runtime", bundle, "512"]).status.success());
            fs::write(&path, data.clone()).unwrap();
            let next = invoke(&["build-runtime", "test.nym", "512"]);
            assert!(next.status.success());
            let next = String::from_utf8(next.stdout).unwrap();
            assert_eq!(
                fs::read(temp.path().join(next.trim()).join("program")).unwrap(),
                data
            );
            fs::write(temp.path().join(bundle).join("runtime.lean"), "tampered").unwrap();
            assert!(!invoke(&["verify-runtime", bundle, "512"]).status.success());
        }
    }
}

#[test]
fn native_checked_without_lean_fails_closed() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-native-checked").unwrap();
    let fixture = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/universal_add.nym"
    );
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(temp.path())
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-native-checked", fixture, "512"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert!(!temp.path().join("target/niyam").exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn native_checked_profiles_and_replay() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-native-checked").unwrap();
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    for src in [
        "fn main() -> U64 { 18446744073709551615 + 1 }",
        "fn main() -> U64 { if false { 42 } else { 1 / 0 } }",
    ] {
        fs::write(temp.path().join("test.nym"), src).unwrap();
        let out = invoke(&["build-native-checked", "test.nym", "512"]);
        assert!(!out.status.success(), "{src}");
        assert!(out.stdout.is_empty());
        assert!(!temp.path().join("target/niyam").exists());
    }
    let fixtures = [
        (include_str!("../../../examples/universal_add.nym"), "42"),
        (
            include_str!("../../../examples/native_arithmetic.nym"),
            "42",
        ),
        ("fn main() -> U64 { 84 / 2 - 0 }", "42"),
        ("fn main() -> U64 { 85 % 43 }", "42"),
        (
            "fn main() -> U64 { 18446744073709551615 * 1 }",
            "18446744073709551615",
        ),
        ("fn main() -> U64 { 128 + 2147483647 }", "2147483775"),
        ("fn main() -> U64 { if true { 42 } else { 0 } }", "42"),
        ("fn main() -> U64 { if false { 1 / 0 } else { 42 } }", "42"),
        ("fn main() -> Bool { !false }", "true"),
        ("fn main() -> Bool { false && (1 / 0 == 0) }", "false"),
        ("fn main() -> Bool { true || (1 / 0 == 0) }", "true"),
        ("fn main() -> Bool { 18446744073709551615 > 1 }", "true"),
        (
            "fn main() -> U64 { if 1 == 2 { 0 } else { if 3 <= 3 { 42 } else { 0 } } }",
            "42",
        ),
    ];
    let mut first = true;
    for (source, expected) in fixtures {
        fs::write(temp.path().join("test.nym"), source).unwrap();
        let result = invoke(&["build-native-checked", "test.nym", "512"]);
        assert!(
            result.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        let bundle = String::from_utf8(result.stdout).unwrap();
        let bundle = bundle.trim();
        let path = temp.path().join(bundle).join("program");
        let data = fs::read(&path).unwrap();
        let out = Command::new(&path).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{expected}\n").as_bytes());
        if first {
            first = false;
            assert_eq!(data.len(), 302);
            assert!(
                invoke(&["verify-native-checked", bundle, "512"])
                    .status
                    .success()
            );
            let too_small = invoke(&["build-native-checked", "test.nym", "301"]);
            assert!(!too_small.status.success());
            assert!(too_small.stdout.is_empty());
            let mut modified = data.clone();
            // Output-adapter tampering is rejected by exact regeneration,
            // even though the native calculation theorem excludes it.
            modified[208] ^= 1;
            fs::write(&path, modified).unwrap();
            assert!(
                !invoke(&["verify-native-checked", bundle, "512"])
                    .status
                    .success()
            );
            fs::write(&path, data).unwrap();
            fs::write(temp.path().join(bundle).join("native.lean"), "tampered").unwrap();
            assert!(
                !invoke(&["verify-native-checked", bundle, "512"])
                    .status
                    .success()
            );
        }
    }
}

#[test]
fn input_profile_fails_closed_without_lean() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/input_add.nym");
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-input", source, "512"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn input_universal_native_and_replay() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-input-test").unwrap();
    let call = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    for source in [
        "fn main(x: U64) -> U64 { x + 1 }",
        "fn main(x: U64) -> U64 requires x <= 100 ensures result == x { x + 1 }",
        "fn main(x: U64) -> U64 requires x <= 10 && x >= 20 { x }",
        "fn main(x: U64) -> U64 { x / 2 }",
        "fn main(x: Bool) -> Bool { x }",
        "fn main(x: U64, y: U64) -> U64 { x }",
    ] {
        fs::write(temp.path().join("test.nym"), source).unwrap();
        let rejected = call(&["build-input", "test.nym", "512"]);
        assert!(!rejected.status.success(), "{source}");
        assert!(rejected.stdout.is_empty());
        assert!(!temp.path().join("target/niyam").exists());
    }
    let cases = [
        (
            include_str!("../../../examples/input_add.nym"),
            441,
            vec![(0, 1), (41, 42), (100, 101), (u64::MAX - 1, u64::MAX)],
            vec![u64::MAX],
        ),
        (
            include_str!("../../../examples/input_square.nym"),
            0,
            vec![(0, 0), (7, 49), (4294967295, 18446744065119617025)],
            vec![4294967296, u64::MAX],
        ),
        (
            "fn main(x: U64) -> U64 requires x >= 10 && x <= 100 ensures result == x - 10 { x - 10 }",
            0,
            vec![(10, 0), (41, 31), (100, 90)],
            vec![0, 9, 101],
        ),
        (
            "fn main(x: U64) -> U64 { x }",
            0,
            vec![(0, 0), (u64::MAX, u64::MAX)],
            vec![],
        ),
    ];
    for (src, len, values, rejected) in cases {
        fs::write(temp.path().join("test.nym"), src).unwrap();
        let built = call(&["build-input", "test.nym", "512"]);
        assert!(
            built.status.success(),
            "{src}: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        let bundle = String::from_utf8(built.stdout).unwrap();
        let bundle = bundle.trim();
        let dir = temp.path().join(bundle);
        let path = dir.join("program");
        let bytes = fs::read(&path).unwrap();
        assert!(bytes.len() <= 512);
        if len != 0 {
            assert_eq!(bytes.len(), len);
        }
        for (x, y) in values {
            let result = Command::new(&path).arg(x.to_string()).output().unwrap();
            assert!(result.status.success(), "{x}");
            assert_eq!(result.stdout, format!("{y}\n").as_bytes());
        }
        for x in rejected {
            let result = Command::new(&path).arg(x.to_string()).output().unwrap();
            assert_eq!(result.status.code(), Some(2));
            assert!(result.stdout.is_empty());
        }
        for args in [
            vec![],
            vec![""],
            vec!["-1"],
            vec!["+1"],
            vec!["1x"],
            vec!["1", "2"],
            vec![" 1"],
            vec!["١"],
            vec!["18446744073709551616"],
            vec!["000000000000000000001"],
        ] {
            let result = Command::new(&path).args(args).output().unwrap();
            assert_eq!(result.status.code(), Some(2));
            assert!(result.stdout.is_empty());
        }
        assert!(call(&["verify-input", bundle, "512"]).status.success());
        if len != 0 {
            assert!(!call(&["build-input", "test.nym", "440"]).status.success());
            let proof = dir.join("input.lean");
            let original = fs::read(&proof).unwrap();
            fs::write(&proof, b"tampered").unwrap();
            assert!(!call(&["verify-input", bundle, "512"]).status.success());
            fs::write(&proof, original).unwrap();
            // Rewrite both bytes and manifest hash: regeneration still rejects.
            let manifest = dir.join("manifest.txt");
            let old = fs::read_to_string(&manifest).unwrap();
            fs::write(&path, b"#!/bin/sh\necho TAMPERED\n").unwrap();
            let sum = Command::new("sha256sum").arg(&path).output().unwrap();
            assert!(sum.status.success());
            let hash = String::from_utf8(sum.stdout).unwrap();
            let hash = hash.split_whitespace().next().unwrap();
            let forged = old
                .lines()
                .map(|line| {
                    if line.starts_with("program=") {
                        format!("program={hash}\n")
                    } else {
                        format!("{line}\n")
                    }
                })
                .collect::<String>();
            fs::write(&manifest, forged).unwrap();
            let deny = call(&["verify-input", bundle, "512"]);
            assert!(!deny.status.success());
            assert!(String::from_utf8_lossy(&deny.stderr).contains("E_NATIVE_BYTES"));
            assert!(!String::from_utf8_lossy(&deny.stderr).contains("PASS"));
        }
    }
}

#[test]
fn optimized_input_fails_closed_without_lean() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/input_add.nym");
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-input-opt", source, "512"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn optimized_input_eliminates_only_proven_guards() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-opt-test").unwrap();
    let call = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let src = temp.path().join("test.nym");
    fs::write(&src, "fn main(x: U64) -> U64 { x + 1 }").unwrap();
    assert!(
        !call(&["build-input-opt", "test.nym", "512"])
            .status
            .success()
    );
    assert!(!temp.path().join("target/niyam").exists());
    for (source, saved, values) in [
        (
            include_str!("../../../examples/input_add.nym"),
            6,
            vec!["0", "41", "18446744073709551614", "18446744073709551615"],
        ),
        (
            include_str!("../../../examples/input_square.nym"),
            6,
            vec!["0", "7", "4294967295", "4294967296"],
        ),
        (
            include_str!("../../../examples/input_affine.nym"),
            12,
            vec!["9", "10", "41", "100", "101"],
        ),
    ] {
        fs::write(&src, source).unwrap();
        let checked = call(&["build-input", "test.nym", "512"]);
        assert!(
            checked.status.success(),
            "{}",
            String::from_utf8_lossy(&checked.stderr)
        );
        let baseline = String::from_utf8(checked.stdout).unwrap();
        let built = call(&["build-input-opt", "test.nym", "512"]);
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        let bundle = String::from_utf8(built.stdout).unwrap();
        let bundle = bundle.trim();
        let dir = temp.path().join(bundle);
        let native = dir.join("program");
        let guarded = temp.path().join(baseline.trim()).join("program");
        assert_eq!(
            fs::metadata(&guarded).unwrap().len() - fs::metadata(&native).unwrap().len(),
            saved
        );
        for args in values.iter().map(|v| vec![*v]).chain([
            vec![],
            vec![""],
            vec!["-1"],
            vec!["1x"],
            vec!["1", "2"],
            vec!["18446744073709551616"],
        ]) {
            let a = Command::new(&guarded).args(&args).output().unwrap();
            let b = Command::new(&native).args(&args).output().unwrap();
            assert_eq!(
                (a.status.code(), a.stdout),
                (b.status.code(), b.stdout),
                "{args:?}"
            );
        }
        assert!(call(&["verify-input-opt", bundle, "512"]).status.success());
        assert!(!call(&["verify-input", bundle, "512"]).status.success());
        if saved == 12 {
            let certificate = dir.join("optimization.lean");
            fs::write(&certificate, "tampered").unwrap();
            assert!(!call(&["verify-input-opt", bundle, "512"]).status.success());
        } else if source.contains("x + 1") {
            let manifest = dir.join("manifest.txt");
            let old = fs::read_to_string(&manifest).unwrap();
            fs::write(&native, b"#!/bin/sh\necho TAMPERED\n").unwrap();
            let sum = Command::new("sha256sum").arg(&native).output().unwrap();
            assert!(sum.status.success());
            let hash = String::from_utf8(sum.stdout).unwrap();
            let hash = hash.split_whitespace().next().unwrap();
            let forged = old
                .lines()
                .map(|line| {
                    if line.starts_with("program=") {
                        format!("program={hash}\n")
                    } else {
                        format!("{line}\n")
                    }
                })
                .collect::<String>();
            fs::write(&manifest, forged).unwrap();
            let rejected = call(&["verify-input-opt", bundle, "512"]);
            assert!(!rejected.status.success());
            assert!(String::from_utf8_lossy(&rejected.stderr).contains("E_NATIVE_BYTES"));
        }
    }
}

#[test]
fn rewritten_input_fails_closed_without_lean() {
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/input_rewrite_identity.nym"
    );
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-input-rewrite", source, "512"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn rewritten_input_preserves_behavior_and_rejects_tampering() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-rewrite-test").unwrap();
    let call = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let source = temp.path().join("test.nym");
    for bad in [
        "fn main(x: U64) -> U64 { (x + 1) * 0 }",
        "fn main(x: U64) -> U64 { 0 * (x - 1) }",
        "fn main(x: U64) -> U64 { (18446744073709551615 + 1) * 0 }",
        "fn main(x: U64) -> U64 requires x <= 10 ensures result == 1 { x * 0 }",
    ] {
        fs::write(&source, bad).unwrap();
        let out = call(&["build-input-rewrite", "test.nym", "512"]);
        assert!(!out.status.success(), "{bad}");
        assert!(out.stdout.is_empty());
        assert!(!temp.path().join("target/niyam").exists());
    }
    let cases = [
        (
            include_str!("../../../examples/input_rewrite_identity.nym"),
            vec![(0, 0), (41, 41), (u64::MAX, u64::MAX)],
            vec![],
        ),
        (
            include_str!("../../../examples/input_rewrite_fold.nym"),
            vec![(0, 20), (41, 61), (100, 120)],
            vec![101, u64::MAX],
        ),
        (
            include_str!("../../../examples/input_rewrite_zero.nym"),
            vec![(0, 0), (41, 0), (100, 0)],
            vec![101, u64::MAX],
        ),
    ];
    for (src, accepted, rejected) in cases {
        fs::write(&source, src).unwrap();
        let original = call(&["build-input-opt", "test.nym", "512"]);
        assert!(
            original.status.success(),
            "{}",
            String::from_utf8_lossy(&original.stderr)
        );
        let base = String::from_utf8(original.stdout).unwrap();
        let base_path = temp.path().join(base.trim()).join("program");
        let built = call(&["build-input-rewrite", "test.nym", "512"]);
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        let bundle = String::from_utf8(built.stdout).unwrap();
        let bundle = bundle.trim();
        let dir = temp.path().join(bundle);
        let path = dir.join("program");
        assert!(fs::metadata(&path).unwrap().len() < fs::metadata(&base_path).unwrap().len());
        for (x, y) in accepted {
            let a = Command::new(&base_path)
                .arg(x.to_string())
                .output()
                .unwrap();
            let b = Command::new(&path).arg(x.to_string()).output().unwrap();
            assert!(a.status.success() && b.status.success());
            assert_eq!(a.stdout, b.stdout);
            assert_eq!(b.stdout, format!("{y}\n").as_bytes());
        }
        for x in rejected {
            let out = Command::new(&path).arg(x.to_string()).output().unwrap();
            assert_eq!(out.status.code(), Some(2));
            assert!(out.stdout.is_empty());
        }
        for args in [
            vec![],
            vec![""],
            vec!["-1"],
            vec!["1x"],
            vec!["18446744073709551616"],
            vec!["1", "2"],
        ] {
            let out = Command::new(&path).args(args).output().unwrap();
            assert_eq!(out.status.code(), Some(2));
            assert!(out.stdout.is_empty());
        }
        assert!(
            call(&["verify-input-rewrite", bundle, "512"])
                .status
                .success()
        );
        if src.contains("1 * ((") {
            assert!(!call(&["verify-input-opt", bundle, "512"]).status.success());
            // Forge both the artifact and its recorded digest.
            let manifest = dir.join("manifest.txt");
            let original = fs::read_to_string(&manifest).unwrap();
            fs::write(&path, b"#!/bin/sh\necho TAMPERED\n").unwrap();
            let sum = Command::new("sha256sum").arg(&path).output().unwrap();
            assert!(sum.status.success());
            let hash = String::from_utf8(sum.stdout).unwrap();
            let hash = hash.split_whitespace().next().unwrap();
            let forged = original
                .lines()
                .map(|line| {
                    if line.starts_with("program=") {
                        format!("program={hash}\n")
                    } else {
                        format!("{line}\n")
                    }
                })
                .collect::<String>();
            fs::write(&manifest, forged).unwrap();
            let denied = call(&["verify-input-rewrite", bundle, "512"]);
            assert!(!denied.status.success());
            assert!(String::from_utf8_lossy(&denied.stderr).contains("E_NATIVE_BYTES"));
        } else if src.contains("3 + 7") {
            fs::write(dir.join("rewrite.lean"), b"forged").unwrap();
            let denied = call(&["verify-input-rewrite", bundle, "512"]);
            assert!(!denied.status.success());
            assert!(String::from_utf8_lossy(&denied.stderr).contains("E_BUNDLE"));
        }
    }
}

#[test]
fn compact_input_fails_closed_without_lean() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/input_add.nym");
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-input-compact", source, "512"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn compact_input_proof_replay_and_tamper_rejection() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-compact-test").unwrap();
    let call = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let source = temp.path().join("test.nym");
    fs::write(&source, "fn main(x: U64) -> U64 { (x + 1) * 0 }").unwrap();
    assert!(
        !call(&["build-input-compact", "test.nym", "512"])
            .status
            .success()
    );
    assert!(!temp.path().join("target/niyam").exists());
    fs::write(&source, include_str!("../../../examples/input_add.nym")).unwrap();
    let built = call(&["build-input-compact", "test.nym", "333"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let bundle = String::from_utf8(built.stdout).unwrap();
    let bundle = bundle.trim();
    let dir = temp.path().join(bundle);
    let path = dir.join("program");
    let original = fs::read(&path).unwrap();
    assert_eq!(original.len(), 333);
    for (x, y) in [(0, 1), (41, 42), (u64::MAX - 1, u64::MAX)] {
        let out = Command::new(&path).arg(x.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{y}\n").as_bytes());
    }
    for args in [
        vec!["18446744073709551615"],
        vec!["18446744073709551616"],
        vec!["-1"],
        vec![],
        vec!["1", "2"],
    ] {
        let out = Command::new(&path).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    assert!(
        call(&["verify-input-compact", bundle, "333"])
            .status
            .success()
    );
    assert!(
        !call(&["verify-input-compact", bundle, "332"])
            .status
            .success()
    );
    assert!(
        !call(&["verify-input-rewrite", bundle, "333"])
            .status
            .success()
    );
    let certificate = dir.join("compact.lean");
    let proof = fs::read(&certificate).unwrap();
    fs::write(&certificate, b"tampered").unwrap();
    assert!(
        !call(&["verify-input-compact", bundle, "333"])
            .status
            .success()
    );
    fs::write(&certificate, proof).unwrap();
    let manifest = dir.join("manifest.txt");
    let recorded = fs::read_to_string(&manifest).unwrap();
    fs::write(&path, b"#!/bin/sh\necho TAMPERED\n").unwrap();
    let sum = Command::new("sha256sum").arg(&path).output().unwrap();
    assert!(sum.status.success());
    let hash = String::from_utf8(sum.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = recorded
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    fs::write(&manifest, forged).unwrap();
    let denied = call(&["verify-input-compact", bundle, "333"]);
    assert!(!denied.status.success());
    assert!(String::from_utf8_lossy(&denied.stderr).contains("E_NATIVE_BYTES"));
    fs::write(&path, original).unwrap();
    fs::write(&manifest, recorded).unwrap();
    assert!(
        call(&["verify-input-compact", bundle, "333"])
            .status
            .success()
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn compact_input_nested_register_spill() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-compact-spill").unwrap();
    fs::write(
        temp.path().join("test.nym"),
        "fn main(x: U64) -> U64 requires x <= 100 { (x + 1) * (x + 2) }",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(temp.path())
        .args(["build-input-compact", "test.nym", "512"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bundle = String::from_utf8(out.stdout).unwrap();
    let path = temp.path().join(bundle.trim()).join("program");
    for x in [0, 41, 100] {
        let got = Command::new(&path).arg(x.to_string()).output().unwrap();
        assert!(got.status.success());
        assert_eq!(got.stdout, format!("{}\n", (x + 1) * (x + 2)).as_bytes());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn bounded_loop_execution_and_forged_manifest() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-loop-test").unwrap();
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/input_loop.nym");
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let built = cli(&["build-input-loop", source, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let relative = String::from_utf8(built.stdout).unwrap();
    let bundle = relative.trim();
    assert!(cli(&["verify-input-loop", bundle, "512"]).status.success());
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0, 1, 2, 7, 8, 100, 10000, 10_000_000] {
        let mut x = 7u64;
        for _ in 0..n {
            x = if x < 50000 { x + 7919 } else { x - 40009 };
        }
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{x}\n").as_bytes());
    }
    for arg in [
        "",
        "-1",
        "10000001",
        "18446744073709551616",
        "x",
        "000000000000000000000",
    ] {
        let out = Command::new(&exe).arg(arg).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    assert!(!cli(&["verify-input-loop", bundle, "1"]).status.success());
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    let replacement = b"#!/bin/sh\necho TAMPERED\n";
    std::fs::write(&exe, replacement).unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let reject = cli(&["verify-input-loop", bundle, "512"]);
    assert!(!reject.status.success());
    assert!(String::from_utf8_lossy(&reject.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(cli(&["verify-input-loop", bundle, "512"]).status.success());
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(!cli(&["verify-input-loop", bundle, "512"]).status.success());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn custom_loop_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-custom-test").unwrap();
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/custom_loop.nym"
    );
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let built = cli(&["build-custom-loop", source, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let relative = String::from_utf8(built.stdout).unwrap();
    let bundle = relative.trim();
    assert!(cli(&["verify-custom-loop", bundle, "512"]).status.success());
    assert!(!cli(&["verify-input-loop", bundle, "512"]).status.success());
    assert!(!cli(&["verify-custom-loop", bundle, "1"]).status.success());
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0, 1, 2, 5, 6, 10, 100, 10_000, 10_000_000] {
        let mut x = 3u64;
        for _ in 0..n {
            x = if x < 50 { x * 2 + 1 } else { x - 49 };
        }
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{x}\n").as_bytes());
    }
    for args in [
        vec![],
        vec![""],
        vec!["-1"],
        vec!["10000001"],
        vec!["18446744073709551616"],
        vec!["1", "2"],
    ] {
        let out = Command::new(&exe).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    std::fs::write(&exe, b"#!/bin/sh\necho TAMPERED\n").unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let reject = cli(&["verify-custom-loop", bundle, "512"]);
    assert!(!reject.status.success());
    assert!(String::from_utf8_lossy(&reject.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(cli(&["verify-custom-loop", bundle, "512"]).status.success());
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(!cli(&["verify-custom-loop", bundle, "512"]).status.success());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn pair_loop_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-pair-test").unwrap();
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/pair_loop.nym");
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let built = cli(&["build-pair-loop", source, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let relative = String::from_utf8(built.stdout).unwrap();
    let bundle = relative.trim();
    assert!(cli(&["verify-pair-loop", bundle, "512"]).status.success());
    assert!(!cli(&["verify-custom-loop", bundle, "512"]).status.success());
    assert!(!cli(&["verify-pair-loop", bundle, "1"]).status.success());
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0, 1, 2, 5, 6, 10, 100, 10_000, 10_000_000] {
        let mut x = 20u64;
        for _ in 0..n {
            x = if x < 50 { x + 3 } else { x - 7 };
        }
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{x}\n").as_bytes());
    }
    for args in [
        vec![],
        vec![""],
        vec!["-1"],
        vec!["10000001"],
        vec!["18446744073709551616"],
        vec!["1", "2"],
    ] {
        let out = Command::new(&exe).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    std::fs::write(&exe, b"#!/bin/sh\necho TAMPERED\n").unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let reject = cli(&["verify-pair-loop", bundle, "512"]);
    assert!(!reject.status.success());
    assert!(String::from_utf8_lossy(&reject.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(cli(&["verify-pair-loop", bundle, "512"]).status.success());
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(!cli(&["verify-pair-loop", bundle, "512"]).status.success());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn while_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-while-test").unwrap();
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/while_loop.nym");
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let built = cli(&["build-while", source, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let relative = String::from_utf8(built.stdout).unwrap();
    let bundle = relative.trim();
    assert!(cli(&["verify-while", bundle, "512"]).status.success());
    assert!(!cli(&["verify-custom-loop", bundle, "512"]).status.success());
    assert!(!cli(&["verify-while", bundle, "1"]).status.success());
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0, 1, 2, 5, 6, 10, 100, 10_000, 10_000_000] {
        let x = (n as u64).div_ceil(3);
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{x}\n").as_bytes());
    }
    for args in [
        vec![],
        vec![""],
        vec!["-1"],
        vec!["10000001"],
        vec!["18446744073709551616"],
        vec!["1", "2"],
    ] {
        let out = Command::new(&exe).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    let nested = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/while_loop_nested.nym"
    );
    let built_nested = cli(&["build-while", nested, "512"]);
    assert!(
        built_nested.status.success(),
        "{}",
        String::from_utf8_lossy(&built_nested.stderr)
    );
    let nested_relative = String::from_utf8(built_nested.stdout).unwrap();
    let nested_bundle = nested_relative.trim();
    assert!(
        cli(&["verify-while", nested_bundle, "512"])
            .status
            .success()
    );
    let nested_exe = tmp.path().join(nested_bundle).join("program");
    for n in [0u64, 1, 11, 12, 13, 100, 2_500_000] {
        let out = Command::new(&nested_exe)
            .arg(n.to_string())
            .output()
            .unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{}\n", n.div_ceil(12)).as_bytes());
    }
    assert_eq!(
        Command::new(&nested_exe)
            .arg("2500001")
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    std::fs::write(&exe, b"#!/bin/sh\necho TAMPERED\n").unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let reject = cli(&["verify-while", bundle, "512"]);
    assert!(!reject.status.success());
    assert!(String::from_utf8_lossy(&reject.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(cli(&["verify-while", bundle, "512"]).status.success());
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(!cli(&["verify-while", bundle, "512"]).status.success());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn while_machine_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-machine-test").unwrap();
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/while_loop.nym");
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let built = cli(&["build-while-machine", source, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let relative = String::from_utf8(built.stdout).unwrap();
    let bundle = relative.trim();
    assert!(
        cli(&["verify-while-machine", bundle, "512"])
            .status
            .success()
    );
    assert!(!cli(&["verify-while", bundle, "512"]).status.success());
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0, 1, 2, 5, 6, 10, 100, 10_000, 10_000_000] {
        let x = (n as u64).div_ceil(3);
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{x}\n").as_bytes());
    }
    for args in [
        vec![],
        vec![""],
        vec!["-1"],
        vec!["10000001"],
        vec!["18446744073709551616"],
        vec!["1", "2"],
    ] {
        let out = Command::new(&exe).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    let nested = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/while_loop_nested.nym"
    );
    let built_nested = cli(&["build-while-machine", nested, "512"]);
    assert!(
        built_nested.status.success(),
        "{}",
        String::from_utf8_lossy(&built_nested.stderr)
    );
    let nested_relative = String::from_utf8(built_nested.stdout).unwrap();
    let nested_bundle = nested_relative.trim();
    assert!(
        cli(&["verify-while-machine", nested_bundle, "512"])
            .status
            .success()
    );
    let nested_exe = tmp.path().join(nested_bundle).join("program");
    for n in [0u64, 1, 11, 12, 13, 100, 2_500_000] {
        let out = Command::new(&nested_exe)
            .arg(n.to_string())
            .output()
            .unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{}\n", n.div_ceil(12)).as_bytes());
    }
    assert_eq!(
        Command::new(&nested_exe)
            .arg("2500001")
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    std::fs::write(&exe, b"#!/bin/sh\necho TAMPERED\n").unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let reject = cli(&["verify-while-machine", bundle, "512"]);
    assert!(!reject.status.success());
    assert!(String::from_utf8_lossy(&reject.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(
        cli(&["verify-while-machine", bundle, "512"])
            .status
            .success()
    );
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(
        !cli(&["verify-while-machine", bundle, "512"])
            .status
            .success()
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn stack_machine_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-stack-test").unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stack_locals.nym"
    );
    let wide = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stack_word_boundary.nym"
    );
    let built = cli(&["build-stack-machine", src, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let rel = String::from_utf8(built.stdout).unwrap();
    let bundle = rel.trim();
    assert!(
        cli(&["verify-stack-machine", bundle, "512"])
            .status
            .success()
    );
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0u64, 1, 49, 50, 51, 10000000] {
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(
            out.stdout,
            format!("{}\n", if n < 50 { n + 3 } else { n }).as_bytes()
        );
    }
    for arg in ["-1", "10000001", "18446744073709551616"] {
        assert_eq!(
            Command::new(&exe).arg(arg).output().unwrap().status.code(),
            Some(2)
        );
    }
    let built = cli(&["build-stack-machine", wide, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let w = String::from_utf8(built.stdout).unwrap();
    assert!(
        cli(&["verify-stack-machine", w.trim(), "512"])
            .status
            .success()
    );
    let large = tmp.path().join(w.trim()).join("program");
    for n in [0u64, 8, 9, 10, u64::MAX - 1] {
        let out = Command::new(&large).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(
            out.stdout,
            format!("{}\n", if n + 1 < 10 { n } else { n + 1 }).as_bytes()
        );
    }
    assert_eq!(
        Command::new(&large)
            .arg(u64::MAX.to_string())
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    let mut mutated = original.clone();
    let pos = mutated
        .windows(5)
        .position(|x| x == [0x48, 0x89, 0x44, 0x24, 8])
        .unwrap();
    mutated[pos + 4] = 16; // forged out-of-frame store
    std::fs::write(&exe, &mutated).unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let text = String::from_utf8(hash.stdout).unwrap();
    let hash = text.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|s| {
            if s.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{s}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let reject = cli(&["verify-stack-machine", bundle, "512"]);
    assert!(!reject.status.success());
    assert!(String::from_utf8_lossy(&reject.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(
        cli(&["verify-stack-machine", bundle, "512"])
            .status
            .success()
    );
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(
        !cli(&["verify-stack-machine", bundle, "512"])
            .status
            .success()
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn frame_machine_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-frame-test").unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/frame_locals.nym"
    );
    let wide = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/frame_boundary.nym"
    );
    let built = cli(&["build-frame-machine", src, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let rel = String::from_utf8(built.stdout).unwrap();
    let bundle = rel.trim();
    assert!(
        cli(&["verify-frame-machine", bundle, "512"])
            .status
            .success()
    );
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0u64, 1, 49, 50, 1000000] {
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{}\n", 3 * n + 17).as_bytes());
    }
    assert_eq!(
        Command::new(&exe)
            .arg("1000001")
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    let built = cli(&["build-frame-machine", wide, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let w = String::from_utf8(built.stdout).unwrap();
    assert!(
        cli(&["verify-frame-machine", w.trim(), "512"])
            .status
            .success()
    );
    let large = tmp.path().join(w.trim()).join("program");
    for n in [0u64, 8, 49, u64::MAX / 2] {
        let out = Command::new(&large).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{}\n", n * 2 + 1).as_bytes());
    }
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    let mut mutated = original.clone();
    let pos = mutated
        .windows(5)
        .position(|x| x == [0x48, 0x89, 0x44, 0x24, 8])
        .unwrap();
    mutated[pos + 4] = 40; // out of frame
    std::fs::write(&exe, &mutated).unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let text = String::from_utf8(hash.stdout).unwrap();
    let hash = text.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|s| {
            if s.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{s}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let rejected = cli(&["verify-frame-machine", bundle, "512"]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(
        cli(&["verify-frame-machine", bundle, "512"])
            .status
            .success()
    );
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(
        !cli(&["verify-frame-machine", bundle, "512"])
            .status
            .success()
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn heap_machine_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-heap-test").unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let src = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/heap_word.nym");
    let built = cli(&["build-heap-machine", src, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let rel = String::from_utf8(built.stdout).unwrap();
    let bundle = rel.trim();
    assert!(
        cli(&["verify-heap-machine", bundle, "512"])
            .status
            .success()
    );
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    for n in [0u64, 1, 511, 512, 513, 1048575] {
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{}\n", n + 7).as_bytes());
    }
    let invalid = Command::new(&exe).arg("1048576").output().unwrap();
    assert_eq!(invalid.status.code(), Some(2));
    assert!(invalid.stdout.is_empty());
    // Real address-space exhaustion on the Linux runner. The executable
    // starts at 4 MiB but its requested 8 MiB mapping cannot fit.
    let failed = Command::new("prlimit")
        .arg("--as=4194304")
        .arg("--")
        .arg(&exe)
        .arg("1048575")
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(3));
    assert!(failed.stdout.is_empty());
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    let mut modified = original.clone();
    let pos = modified
        .windows(7)
        .position(|x| x == [0xb8, 11, 0, 0, 0, 0x0f, 5])
        .unwrap();
    modified[pos + 1] = 9; // forged munmap -> mmap
    std::fs::write(&exe, &modified).unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let text = String::from_utf8(hash.stdout).unwrap();
    let hash = text.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|s| {
            if s.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{s}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let rejected = cli(&["verify-heap-machine", bundle, "512"]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(
        cli(&["verify-heap-machine", bundle, "512"])
            .status
            .success()
    );
    std::fs::write(dir.join("loop.lean"), "tampered").unwrap();
    assert!(
        !cli(&["verify-heap-machine", bundle, "512"])
            .status
            .success()
    );
}

#[test]
fn execution_graph_and_stream_commands() {
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .args(args)
            .output()
            .unwrap()
    };
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/execution_diamond.nydag"
    );
    let graph = invoke(&["dag-run", example]);
    assert!(graph.status.success());
    assert_eq!(graph.stdout, b"0\t0\t2\n1\t1\t5\n2\t1\t7\n3\t2\t23\n");
    for mode in ["1", "8", "symbolic", "auto"] {
        let output = invoke(&["stream-square", "1", "1000000000", "9999", mode]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"11108889\n");
        assert!(String::from_utf8_lossy(&output.stderr).contains("not native proof-certified"));
    }
    for args in [
        ["stream-square", "1", "100", "3", "symbolic"],
        ["stream-square", "1", "100", "0", "4"],
        ["stream-square", "1", "4294967296", "3", "4"],
    ] {
        let out = invoke(&args);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
    }
}

#[test]
fn compiler_dag_rejects_without_pinned_lean() {
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/compiler_dag.nym"
    );
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["dag-check", example])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("E_PROOF_TOOL"));
}

#[test]
#[ignore = "requires pinned Lean"]
fn compiler_dag_source_bound_cli() {
    let cli = env!("CARGO_BIN_EXE_niyam");
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/compiler_dag.nym"
    );
    let closed = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/compiler_dag_closed.nym"
    );
    let fault = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/compiler_dag_fault.nym"
    );
    let invoke = |args: &[&str]| Command::new(cli).args(args).output().unwrap();
    let plan = invoke(&["dag-check", example]);
    assert!(
        plan.status.success(),
        "{}",
        String::from_utf8_lossy(&plan.stderr)
    );
    let text = String::from_utf8(plan.stdout).unwrap();
    assert!(text.contains("max_level_width=") && text.contains("fault_predecessor"));
    for (args, expected) in [
        (
            vec!["dag-eval", example, "2", "3", "true"],
            b"true\n".as_slice(),
        ),
        (
            vec!["dag-eval", example, "2", "3", "false"],
            b"false\n".as_slice(),
        ),
        (vec!["dag-eval", closed], b"42\n".as_slice()),
    ] {
        let out = invoke(&args);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, expected);
    }
    for (args, code) in [
        (vec!["dag-eval", fault, "0"], "E_DIV_ZERO"),
        (vec!["dag-eval", fault, "1"], "E_ARITH"),
        (
            vec!["dag-eval", example, "2", "3", "not-bool"],
            "E_DAG_INPUT",
        ),
    ] {
        let out = invoke(&args);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains(code));
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn native_stream_bundle_and_forged_hash_rejection() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-stream-test").unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(tmp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/native_stream.nym"
    );
    let built = cli(&["build-stream-machine", src, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let rel = String::from_utf8(built.stdout).unwrap();
    let bundle = rel.trim();
    assert!(
        cli(&["verify-stream-machine", bundle, "512"])
            .status
            .success()
    );
    let dir = tmp.path().join(bundle);
    let exe = dir.join("program");
    assert_eq!(std::fs::metadata(&exe).unwrap().len(), 390);
    for (n, expected) in [
        (0, 0),
        (1, 0),
        (3332, 0),
        (3333, 11108889),
        (1000000000, 11108889),
    ] {
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, format!("{expected}\n").as_bytes());
    }
    for invalid in ["1000000001", "4294967296", "-1", "", "18446744073709551616"] {
        let out = Command::new(&exe).arg(invalid).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    assert!(
        !cli(&["verify-stream-machine", bundle, "389"])
            .status
            .success()
    );
    let original = std::fs::read(&exe).unwrap();
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    let mut modified = original.clone();
    let pos = modified
        .windows(10)
        .position(|x| x == [0x48, 0xb9, 0x0f, 0x27, 0, 0, 0, 0, 0, 0])
        .unwrap();
    modified[pos + 2] ^= 1; // same-size divisor substitution
    std::fs::write(&exe, &modified).unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|s| {
            if s.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{s}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let denied = cli(&["verify-stream-machine", bundle, "512"]);
    assert!(!denied.status.success());
    assert!(String::from_utf8_lossy(&denied.stderr).contains("E_NATIVE_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(
        cli(&["verify-stream-machine", bundle, "512"])
            .status
            .success()
    );

    let full = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/native_stream_full.nym"
    );
    let built = cli(&["build-stream-machine", full, "512"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let rel = String::from_utf8(built.stdout).unwrap();
    let bundle = rel.trim();
    let dir = tmp.path().join(bundle);
    assert!(
        std::fs::read_to_string(dir.join("loop.lean"))
            .unwrap()
            .contains("theorem stream_full_scan")
    );
    assert!(
        cli(&["verify-stream-machine", bundle, "512"])
            .status
            .success()
    );
    let output = Command::new(dir.join("program"))
        .arg("10000")
        .output()
        .unwrap();
    assert!(output.status.success());
    assert_eq!(output.stdout, b"0\n");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn ai_kernel_bundle_and_forged_hash_rejection() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-ai-bundle").unwrap();
    let source = temp.path().join("kernel.nym");
    std::fs::write(&source, "kernel ternary_matvec 3 8192 2 auto\n").unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let source = source.to_str().unwrap();
    let built = cli(&["ai-build", source, "2048"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let name = String::from_utf8(built.stdout).unwrap();
    let name = name.trim();
    let dir = temp.path().join(name);
    let exe = dir.join("program");
    assert!(cli(&["ai-verify", name, "2048"]).status.success());
    assert!(!cli(&["ai-verify", name, "1045"]).status.success());
    assert!(!cli(&["ai-build", source, "1045"]).status.success());
    let original = std::fs::read(&exe).unwrap();
    assert_eq!(original.len(), 1046);
    // Exact worst-case magnitudes, including -128 which cannot be negated in i8.
    let mut data = vec![128u8; 8192];
    for code in [0, 0x55, 0xaa] {
        data.extend(vec![code; 8192 / 4]);
    }
    let input = temp.path().join("input");
    std::fs::write(&input, data).unwrap();
    let result = Command::new(&exe)
        .stdin(std::process::Stdio::from(
            std::fs::File::open(&input).unwrap(),
        ))
        .output()
        .unwrap();
    assert!(result.status.success());
    let expected: Vec<u8> = [1048576i32, 0, -1048576]
        .iter()
        .flat_map(|n| n.to_le_bytes())
        .collect();
    assert_eq!(result.stdout, expected);

    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    let mut changed = original.clone();
    // Change a metadata byte without changing file length.
    let at = changed.len() - 36;
    changed[at] ^= 1;
    std::fs::write(&exe, &changed).unwrap();
    let hash = Command::new("sha256sum").arg(&exe).output().unwrap();
    assert!(hash.status.success());
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = record
        .lines()
        .map(|line| {
            if line.starts_with("program=") {
                format!("program={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    let result = cli(&["ai-verify", name, "2048"]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("E_AI_BYTES"));
    std::fs::write(&exe, original).unwrap();
    std::fs::write(&manifest, record).unwrap();
    assert!(cli(&["ai-verify", name, "2048"]).status.success());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn compact_io_bundle_replay_and_forged_proof_hash() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-io-bundle").unwrap();
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stack_locals.nym"
    );
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .args(args)
            .output()
            .unwrap()
    };
    let build = cli(&["build-stack-machine", source, "512"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let name = String::from_utf8(build.stdout).unwrap();
    let name = name.trim();
    let dir = temp.path().join(name);
    let io = dir.join("io.lean");
    let proof = std::fs::read_to_string(&io).unwrap();
    assert!(proof.contains("theorem exact_io_decode"));
    assert!(proof.contains("theorem parser_ok"));
    assert!(proof.contains("theorem printer_ok"));
    assert!(cli(&["verify-stack-machine", name, "512"]).status.success());
    let manifest = dir.join("manifest.txt");
    let recorded = std::fs::read_to_string(&manifest).unwrap();
    // A forged I/O certificate and matching local hash cannot substitute.
    std::fs::write(&io, "tampered").unwrap();
    let hash = Command::new("sha256sum").arg(&io).output().unwrap();
    let hash = String::from_utf8(hash.stdout).unwrap();
    let hash = hash.split_whitespace().next().unwrap();
    let forged = recorded
        .lines()
        .map(|line| {
            if line.starts_with("io.lean=") {
                format!("io.lean={hash}\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged).unwrap();
    assert!(!cli(&["verify-stack-machine", name, "512"]).status.success());
    // Older bundles and missing certificates fail closed.
    std::fs::remove_file(&io).unwrap();
    assert!(!cli(&["verify-stack-machine", name, "512"]).status.success());
    std::fs::write(&io, proof).unwrap();
    std::fs::write(&manifest, recorded).unwrap();
    assert!(cli(&["verify-stack-machine", name, "512"]).status.success());
}

/// Checks that `niyam build` fails closed with `E_TARGET` on non-Linux x86-64 hosts
/// without creating `target/niyam`, so unsupported targets cannot emit partial bundles.
///
/// Topic: tests
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[test]
#[ignore = "requires pinned Lean via NIYAM_LEAN"]
fn strict_native_build_fails_closed_on_non_linux_target() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-non-linux").unwrap();
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/universal_add.nym"
    );
    let output = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(temp.path())
        .args(["build", example])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "expected non-Linux build to fail");
    assert!(stderr.contains("E_TARGET"), "stderr: {stderr}");
    assert!(!temp.path().join("target/niyam").exists());
}
