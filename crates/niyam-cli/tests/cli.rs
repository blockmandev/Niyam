mod cli_helpers;
mod common;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use cli_helpers::{
    assert_differential_args, assert_fault_args, assert_u64_outputs, verify_frame_slot_tamper,
    verify_input_universal_tamper, verify_while_profile_tamper,
};
use cli_helpers::{
    assert_forged_file_rejected, assert_stale_manifest_rejected, build_bundle,
    verify_compact_input_tamper_and_rebuild, verify_native_checked_first_bundle,
    verify_tiny_tamper_and_edges,
};
use common::{assert_lean_tool_rejected, run_cli};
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

/// Verify direct-ELF64 tiny builds enforce size budgets, independent ELF64
/// header/segment/non-WX invariants, deterministic canonical-LF rebuilds,
/// tampered-program rejection even with recomputed manifest SHA-256, stale/CRLF
/// manifest rejection, and unpinned `NIYAM_LEAN` rejection across all hosts
/// (with direct Linux ELF execution gated to Linux x86-64).
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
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
    for (source, limit) in [(good, "221"), (bad, "512")] {
        let failure = run_cli(temp.path(), &["build-tiny", source, limit]);
        assert!(!failure.status.success());
        assert!(failure.stdout.is_empty());
        assert!(!temp.path().join("target/niyam").exists());
    }
    assert_lean_tool_rejected(
        temp.path(),
        env!("CARGO_BIN_EXE_niyam"),
        "build-tiny",
        good,
        "222",
    );
    let bundle = build_bundle(temp.path(), "build-tiny", good, "222");
    let dir = temp.path().join(&bundle);
    assert!(!fs::read(dir.join("program.nym")).unwrap().contains(&b'\r'));
    assert!(
        run_cli(temp.path(), &["verify-tiny", &bundle, "222"])
            .status
            .success()
    );
    assert!(
        !run_cli(temp.path(), &["verify-tiny", &bundle, "221"])
            .status
            .success()
    );
    assert!(
        !run_cli(temp.path(), &["verify-tiny", &bundle, "223"])
            .status
            .success()
    );
    let binary = dir.join("program");
    let original = fs::read(&binary).unwrap();
    assert_eq!(original.len(), 222);
    niyam_proof::validate_direct_elf64(&original, 222).unwrap();
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(&binary).output().unwrap();
        assert!(result.status.success());
        assert_eq!(result.stdout, b"42\n");
    }
    verify_tiny_tamper_and_edges(temp.path(), good, &bundle, &original);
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

/// Verify direct-ELF64 native-checked builds certify both structural branch
/// paths and concrete execution under `proofs/Native.lean`, pass independent
/// ELF64 layout checks, rebuild deterministically, and fail closed on output
/// adapter tampering (including recomputed manifest SHA-256), stale manifests,
/// and tampered certificates across all hosts (with OS ELF execution gated to
/// Linux x86-64).
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn native_checked_profiles_and_replay() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-native-checked").unwrap();
    for src in [
        "fn main() -> U64 { 18446744073709551615 + 1 }",
        "fn main() -> U64 { if false { 42 } else { 1 / 0 } }",
    ] {
        fs::write(temp.path().join("test.nym"), src).unwrap();
        let out = run_cli(temp.path(), &["build-native-checked", "test.nym", "512"]);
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
    for (source, _expected) in fixtures {
        fs::write(temp.path().join("test.nym"), source).unwrap();
        let bundle = build_bundle(temp.path(), "build-native-checked", "test.nym", "512");
        let dir = temp.path().join(&bundle);
        let path = dir.join("program");
        let data = fs::read(&path).unwrap();
        niyam_proof::validate_direct_elf64(&data, 512).unwrap();
        let cert = fs::read_to_string(dir.join("native.lean")).unwrap();
        assert!(cert.contains("theorem native_lower_exact"));
        assert!(cert.contains("theorem native_lowering_ok"));
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let out = Command::new(&path).output().unwrap();
            assert!(out.status.success());
            assert_eq!(out.stdout, format!("{_expected}\n").as_bytes());
        }
        if first {
            first = false;
            verify_native_checked_first_bundle(temp.path(), &bundle, &data);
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

/// Verify guarded input-profile native ELF execution, checked fault rejection
/// on malformed argv, and forged-manifest rejection on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn input_universal_native_and_replay() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-input-test").unwrap();
    for source in [
        "fn main(x: U64) -> U64 { x + 1 }",
        "fn main(x: U64) -> U64 requires x <= 100 ensures result == x { x + 1 }",
        "fn main(x: U64) -> U64 requires x <= 10 && x >= 20 { x }",
        "fn main(x: U64) -> U64 { x / 2 }",
        "fn main(x: Bool) -> Bool { x }",
        "fn main(x: U64, y: U64) -> U64 { x }",
    ] {
        fs::write(temp.path().join("test.nym"), source).unwrap();
        let rejected = run_cli(temp.path(), &["build-input", "test.nym", "512"]);
        assert!(!rejected.status.success(), "{source}");
        assert!(rejected.stdout.is_empty());
        assert!(!temp.path().join("target/niyam").exists());
    }
    let bad_argv: &[&[&str]] = &[
        &[],
        &[""],
        &["-1"],
        &["+1"],
        &["1x"],
        &["1", "2"],
        &[" 1"],
        &["١"],
        &["18446744073709551616"],
        &["000000000000000000001"],
    ];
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
        let bundle = build_bundle(temp.path(), "build-input", "test.nym", "512");
        let dir = temp.path().join(&bundle);
        let path = dir.join("program");
        let bytes = fs::read(&path).unwrap();
        assert!(bytes.len() <= 512 && (len == 0 || bytes.len() == len));
        assert_u64_outputs(&path, &values);
        for x in rejected {
            assert_fault_args(&path, &[&[&x.to_string()]]);
        }
        assert_fault_args(&path, bad_argv);
        assert!(
            run_cli(temp.path(), &["verify-input", &bundle, "512"])
                .status
                .success()
        );
        if len != 0 {
            verify_input_universal_tamper(temp.path(), &bundle);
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

/// Verify optimized input builds eliminate only proven carry guards, match
/// guarded execution differentially, and fail closed on tampering.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn optimized_input_eliminates_only_proven_guards() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-opt-test").unwrap();
    let src = temp.path().join("test.nym");
    fs::write(&src, "fn main(x: U64) -> U64 { x + 1 }").unwrap();
    assert!(
        !run_cli(temp.path(), &["build-input-opt", "test.nym", "512"])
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
        let baseline = build_bundle(temp.path(), "build-input", "test.nym", "512");
        let bundle = build_bundle(temp.path(), "build-input-opt", "test.nym", "512");
        let dir = temp.path().join(&bundle);
        let native = dir.join("program");
        let guarded = temp.path().join(&baseline).join("program");
        assert_eq!(
            fs::metadata(&guarded).unwrap().len() - fs::metadata(&native).unwrap().len(),
            saved
        );
        let arg_sets: Vec<Vec<&str>> = values
            .iter()
            .map(|v| vec![*v])
            .chain([
                vec![],
                vec![""],
                vec!["-1"],
                vec!["1x"],
                vec!["1", "2"],
                vec!["18446744073709551616"],
            ])
            .collect();
        assert_differential_args(&guarded, &native, &arg_sets);
        assert!(
            run_cli(temp.path(), &["verify-input-opt", &bundle, "512"])
                .status
                .success()
        );
        assert!(
            !run_cli(temp.path(), &["verify-input", &bundle, "512"])
                .status
                .success()
        );
        if saved == 12 {
            fs::write(dir.join("optimization.lean"), "tampered").unwrap();
            assert!(
                !run_cli(temp.path(), &["verify-input-opt", &bundle, "512"])
                    .status
                    .success()
            );
        } else if source.contains("x + 1") {
            assert_forged_file_rejected(
                temp.path(),
                "verify-input-opt",
                &bundle,
                "512",
                "program",
                b"#!/bin/sh\necho TAMPERED\n",
                "E_NATIVE_BYTES",
            );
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

/// Verify rewritten input builds shrink artifacts, match baseline behavior, and
/// fail closed on forged manifests and tampered rewrite certificates.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean and Linux x86-64"]
fn rewritten_input_preserves_behavior_and_rejects_tampering() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-rewrite-test").unwrap();
    let source = temp.path().join("test.nym");
    for bad in [
        "fn main(x: U64) -> U64 { (x + 1) * 0 }",
        "fn main(x: U64) -> U64 { 0 * (x - 1) }",
        "fn main(x: U64) -> U64 { (18446744073709551615 + 1) * 0 }",
        "fn main(x: U64) -> U64 requires x <= 10 ensures result == 1 { x * 0 }",
    ] {
        fs::write(&source, bad).unwrap();
        let out = run_cli(temp.path(), &["build-input-rewrite", "test.nym", "512"]);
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
        let base = build_bundle(temp.path(), "build-input-opt", "test.nym", "512");
        let base_path = temp.path().join(&base).join("program");
        let bundle = build_bundle(temp.path(), "build-input-rewrite", "test.nym", "512");
        let dir = temp.path().join(&bundle);
        let path = dir.join("program");
        assert!(fs::metadata(&path).unwrap().len() < fs::metadata(&base_path).unwrap().len());
        assert_u64_outputs(&base_path, &accepted);
        assert_u64_outputs(&path, &accepted);
        for x in rejected {
            assert_fault_args(&path, &[&[&x.to_string()]]);
        }
        assert_fault_args(
            &path,
            &[
                &[],
                &[""],
                &["-1"],
                &["1x"],
                &["18446744073709551616"],
                &["1", "2"],
            ],
        );
        assert!(
            run_cli(temp.path(), &["verify-input-rewrite", &bundle, "512"])
                .status
                .success()
        );
        if src.contains("1 * ((") {
            assert!(
                !run_cli(temp.path(), &["verify-input-opt", &bundle, "512"])
                    .status
                    .success()
            );
            assert_forged_file_rejected(
                temp.path(),
                "verify-input-rewrite",
                &bundle,
                "512",
                "program",
                b"#!/bin/sh\necho TAMPERED\n",
                "E_NATIVE_BYTES",
            );
        } else if src.contains("3 + 7") {
            fs::write(dir.join("rewrite.lean"), b"forged").unwrap();
            let denied = run_cli(temp.path(), &["verify-input-rewrite", &bundle, "512"]);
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

/// Verify compact input direct-ELF64 builds certify source, rewrite, selected
/// plan, decoded guards (both passing and failing branches), decoded body
/// bytes, decimal I/O blocks, ELF64 invariants, and byte budgets across all
/// hosts, rejecting tampered executables (even with recomputed manifest SHA-256),
/// stale manifests, cross-profile replay, and unpinned Lean (with direct OS
/// execution gated to Linux x86-64).
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn compact_input_proof_replay_and_tamper_rejection() {
    use std::fs;
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-compact-test").unwrap();
    let source = temp.path().join("test.nym");
    fs::write(&source, "fn main(x: U64) -> U64 { (x + 1) * 0 }").unwrap();
    assert!(
        !run_cli(temp.path(), &["build-input-compact", "test.nym", "512"])
            .status
            .success()
    );
    assert!(!temp.path().join("target/niyam").exists());
    fs::write(&source, include_str!("../../../examples/input_add.nym")).unwrap();
    assert_lean_tool_rejected(
        temp.path(),
        env!("CARGO_BIN_EXE_niyam"),
        "build-input-compact",
        "test.nym",
        "333",
    );
    let bundle = build_bundle(temp.path(), "build-input-compact", "test.nym", "333");
    let dir = temp.path().join(&bundle);
    let path = dir.join("program");
    let original = fs::read(&path).unwrap();
    assert_eq!(original.len(), 333);
    niyam_proof::validate_direct_elf64(&original, 333).unwrap();
    assert!(!fs::read(dir.join("program.nym")).unwrap().contains(&b'\r'));
    let cert_text = fs::read_to_string(dir.join("compact.lean")).unwrap();
    assert!(cert_text.contains("theorem compact_bytes_exact"));
    assert!(cert_text.contains("theorem compact_machine_ok"));
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        assert_u64_outputs(&path, &[(0, 1), (41, 42), (u64::MAX - 1, u64::MAX)]);
        assert_fault_args(
            &path,
            &[
                &["18446744073709551615"],
                &["18446744073709551616"],
                &["-1"],
                &[],
                &["1", "2"],
            ],
        );
    }
    verify_compact_input_tamper_and_rebuild(temp.path(), &bundle, &original);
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

/// Verify `build-while` / `verify-while` native execution for flat and nested
/// loops plus tamper rejection on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn while_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-while-test").unwrap();
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/while_loop.nym");
    let bundle = build_bundle(tmp.path(), "build-while", source, "512");
    assert!(
        run_cli(tmp.path(), &["verify-while", &bundle, "512"])
            .status
            .success()
    );
    assert!(
        !run_cli(tmp.path(), &["verify-custom-loop", &bundle, "512"])
            .status
            .success()
    );
    assert!(
        !run_cli(tmp.path(), &["verify-while", &bundle, "1"])
            .status
            .success()
    );
    let exe = tmp.path().join(&bundle).join("program");
    let flat_cases: Vec<(u64, u64)> = [0u64, 1, 2, 5, 6, 10, 100, 10_000, 10_000_000]
        .into_iter()
        .map(|n| (n, n.div_ceil(3)))
        .collect();
    assert_u64_outputs(&exe, &flat_cases);
    assert_fault_args(
        &exe,
        &[
            &[],
            &[""],
            &["-1"],
            &["10000001"],
            &["18446744073709551616"],
            &["1", "2"],
        ],
    );
    let nested = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/while_loop_nested.nym"
    );
    let nested_bundle = build_bundle(tmp.path(), "build-while", nested, "512");
    assert!(
        run_cli(tmp.path(), &["verify-while", &nested_bundle, "512"])
            .status
            .success()
    );
    let nested_exe = tmp.path().join(&nested_bundle).join("program");
    let nested_cases: Vec<(u64, u64)> = [0u64, 1, 11, 12, 13, 100, 2_500_000]
        .into_iter()
        .map(|n| (n, n.div_ceil(12)))
        .collect();
    assert_u64_outputs(&nested_exe, &nested_cases);
    assert_fault_args(&nested_exe, &[&["2500001"]]);
    verify_while_profile_tamper(tmp.path(), "verify-while", &bundle);
}

/// Verify `build-while-machine` / `verify-while-machine` native execution for
/// flat and nested loops plus tamper rejection on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn while_machine_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-machine-test").unwrap();
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/while_loop.nym");
    let bundle = build_bundle(tmp.path(), "build-while-machine", source, "512");
    assert!(
        run_cli(tmp.path(), &["verify-while-machine", &bundle, "512"])
            .status
            .success()
    );
    assert!(
        !run_cli(tmp.path(), &["verify-while", &bundle, "512"])
            .status
            .success()
    );
    let exe = tmp.path().join(&bundle).join("program");
    let flat_cases: Vec<(u64, u64)> = [0u64, 1, 2, 5, 6, 10, 100, 10_000, 10_000_000]
        .into_iter()
        .map(|n| (n, n.div_ceil(3)))
        .collect();
    assert_u64_outputs(&exe, &flat_cases);
    assert_fault_args(
        &exe,
        &[
            &[],
            &[""],
            &["-1"],
            &["10000001"],
            &["18446744073709551616"],
            &["1", "2"],
        ],
    );
    let nested = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/while_loop_nested.nym"
    );
    let nested_bundle = build_bundle(tmp.path(), "build-while-machine", nested, "512");
    assert!(
        run_cli(tmp.path(), &["verify-while-machine", &nested_bundle, "512"])
            .status
            .success()
    );
    let nested_exe = tmp.path().join(&nested_bundle).join("program");
    let nested_cases: Vec<(u64, u64)> = [0u64, 1, 11, 12, 13, 100, 2_500_000]
        .into_iter()
        .map(|n| (n, n.div_ceil(12)))
        .collect();
    assert_u64_outputs(&nested_exe, &nested_cases);
    assert_fault_args(&nested_exe, &[&["2500001"]]);
    verify_while_profile_tamper(tmp.path(), "verify-while-machine", &bundle);
}

/// Verify `build-stack-machine` / `verify-stack-machine` native execution and
/// forged out-of-frame store rejection on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn stack_machine_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-stack-test").unwrap();
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stack_locals.nym"
    );
    let wide = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stack_word_boundary.nym"
    );
    let bundle = build_bundle(tmp.path(), "build-stack-machine", src, "512");
    assert!(
        run_cli(tmp.path(), &["verify-stack-machine", &bundle, "512"])
            .status
            .success()
    );
    let exe = tmp.path().join(&bundle).join("program");
    let cases: Vec<(u64, u64)> = [0u64, 1, 49, 50, 51, 10_000_000]
        .into_iter()
        .map(|n| (n, if n < 50 { n + 3 } else { n }))
        .collect();
    assert_u64_outputs(&exe, &cases);
    assert_fault_args(&exe, &[&["-1"], &["10000001"], &["18446744073709551616"]]);
    let w = build_bundle(tmp.path(), "build-stack-machine", wide, "512");
    assert!(
        run_cli(tmp.path(), &["verify-stack-machine", &w, "512"])
            .status
            .success()
    );
    let large = tmp.path().join(&w).join("program");
    let wide_cases: Vec<(u64, u64)> = [0u64, 8, 9, 10, u64::MAX - 1]
        .into_iter()
        .map(|n| (n, if n + 1 < 10 { n } else { n + 1 }))
        .collect();
    assert_u64_outputs(&large, &wide_cases);
    assert_fault_args(&large, &[&[&u64::MAX.to_string()]]);
    verify_frame_slot_tamper(tmp.path(), "verify-stack-machine", &bundle, 16);
}

/// Verify `build-frame-machine` / `verify-frame-machine` native execution and
/// forged out-of-frame store rejection on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn frame_machine_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-frame-test").unwrap();
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/frame_locals.nym"
    );
    let wide = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/frame_boundary.nym"
    );
    let bundle = build_bundle(tmp.path(), "build-frame-machine", src, "512");
    assert!(
        run_cli(tmp.path(), &["verify-frame-machine", &bundle, "512"])
            .status
            .success()
    );
    let exe = tmp.path().join(&bundle).join("program");
    let cases: Vec<(u64, u64)> = [0u64, 1, 49, 50, 1_000_000]
        .into_iter()
        .map(|n| (n, 3 * n + 17))
        .collect();
    assert_u64_outputs(&exe, &cases);
    assert_fault_args(&exe, &[&["1000001"]]);
    let w = build_bundle(tmp.path(), "build-frame-machine", wide, "512");
    assert!(
        run_cli(tmp.path(), &["verify-frame-machine", &w, "512"])
            .status
            .success()
    );
    let large = tmp.path().join(&w).join("program");
    let wide_cases: Vec<(u64, u64)> = [0u64, 8, 49, u64::MAX / 2]
        .into_iter()
        .map(|n| (n, n * 2 + 1))
        .collect();
    assert_u64_outputs(&large, &wide_cases);
    verify_frame_slot_tamper(tmp.path(), "verify-frame-machine", &bundle, 40);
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

/// Verify E3 native stream bundles, execution results, forged divisor
/// substitution rejection, and full-scan certificate replay on Linux x86-64.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn native_stream_bundle_and_forged_hash_rejection() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-stream-test").unwrap();
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/native_stream.nym"
    );
    let bundle = build_bundle(tmp.path(), "build-stream-machine", src, "512");
    assert!(
        run_cli(tmp.path(), &["verify-stream-machine", &bundle, "512"])
            .status
            .success()
    );
    let dir = tmp.path().join(&bundle);
    let exe = dir.join("program");
    assert_eq!(std::fs::metadata(&exe).unwrap().len(), 390);
    assert_u64_outputs(
        &exe,
        &[
            (0, 0),
            (1, 0),
            (3332, 0),
            (3333, 11108889),
            (1_000_000_000, 11108889),
        ],
    );
    assert_fault_args(
        &exe,
        &[
            &["1000000001"],
            &["4294967296"],
            &["-1"],
            &[""],
            &["18446744073709551616"],
        ],
    );
    assert!(
        !run_cli(tmp.path(), &["verify-stream-machine", &bundle, "389"])
            .status
            .success()
    );
    let mut modified = std::fs::read(&exe).unwrap();
    let pos = modified
        .windows(10)
        .position(|x| x == [0x48, 0xb9, 0x0f, 0x27, 0, 0, 0, 0, 0, 0])
        .unwrap();
    modified[pos + 2] ^= 1; // same-size divisor substitution
    assert_forged_file_rejected(
        tmp.path(),
        "verify-stream-machine",
        &bundle,
        "512",
        "program",
        &modified,
        "E_NATIVE_BYTES",
    );
    assert!(
        run_cli(tmp.path(), &["verify-stream-machine", &bundle, "512"])
            .status
            .success()
    );

    let full = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/native_stream_full.nym"
    );
    let full_bundle = build_bundle(tmp.path(), "build-stream-machine", full, "512");
    let full_dir = tmp.path().join(&full_bundle);
    assert!(
        std::fs::read_to_string(full_dir.join("loop.lean"))
            .unwrap()
            .contains("theorem stream_full_scan")
    );
    assert!(
        run_cli(tmp.path(), &["verify-stream-machine", &full_bundle, "512"])
            .status
            .success()
    );
    assert_u64_outputs(&full_dir.join("program"), &[(10_000, 0)]);
}

/// Verify AI1 ternary kernel bundle build/verify against pinned Lean 4.19.0,
/// ELF64 layout invariants, reference (and Linux native ELF) worst-case parity,
/// fail-closed rejection on forged binary/proof/manifest hashes, stale/CRLF
/// manifests, and missing `NIYAM_LEAN`.
///
/// Called by the integration test harness (`cargo test --locked -p niyam-cli
/// --test cli ai_kernel_bundle_and_forged_hash_rejection -- --ignored --exact`)
/// to enforce end-to-end AI1 bundle verification and fail-closed gates.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean via NIYAM_LEAN"]
fn ai_kernel_bundle_and_forged_hash_rejection() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-ai-bundle").unwrap();
    let source = temp.path().join("kernel.nym");
    std::fs::write(&source, "kernel ternary_matvec 3 8192 2 auto\n").unwrap();
    let source = source.to_str().unwrap();

    // Missing or unpinned NIYAM_LEAN must fail closed before creating target/niyam.
    assert_lean_tool_rejected(
        temp.path(),
        "/no/such/niyam-lean",
        "ai-build",
        source,
        "2048",
    );
    assert_lean_tool_rejected(
        temp.path(),
        env!("CARGO_BIN_EXE_niyam"),
        "ai-build",
        source,
        "2048",
    );

    let name = build_bundle(temp.path(), "ai-build", source, "2048");
    let dir = temp.path().join(&name);
    let exe = dir.join("program");
    assert!(
        run_cli(temp.path(), &["ai-verify", &name, "2048"])
            .status
            .success()
    );
    assert!(
        !run_cli(temp.path(), &["ai-verify", &name, "1045"])
            .status
            .success()
    );
    assert!(
        !run_cli(temp.path(), &["ai-build", source, "1045"])
            .status
            .success()
    );

    // Missing NIYAM_LEAN during ai-verify must also fail closed with E_PROOF_TOOL.
    let missing_lean_verify = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(temp.path())
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["ai-verify", &name, "2048"])
        .output()
        .unwrap();
    assert!(!missing_lean_verify.status.success());
    assert!(String::from_utf8_lossy(&missing_lean_verify.stderr).contains("E_PROOF_TOOL"));

    let original = assert_ai_kernel_worst_case_parity(temp.path(), source, &exe);
    assert_ai_kernel_tamper_rejected(temp.path(), &name, &dir, &original);
}

/// Validates the built AI1 ELF64 executable size/headers and asserts exact
/// worst-case matvec output parity (`-128i8` activations against `-1/0/+1`
/// packed ternary rows) for `niyam ai-reference` and, on Linux x86-64 hosts,
/// the native executable itself. Returns the validated ELF64 bytes so the
/// caller can run tamper checks without re-reading `program` from disk.
///
/// Called by `ai_kernel_bundle_and_forged_hash_rejection` alongside sibling
/// parity helpers in `crates/niyam-cli/tests/cli_helpers/`.
///
/// Topic: tests
fn assert_ai_kernel_worst_case_parity(
    root: &std::path::Path,
    source: &str,
    exe: &std::path::Path,
) -> Vec<u8> {
    let original = std::fs::read(exe).unwrap();
    assert_eq!(original.len(), 1046);
    niyam_proof::validate_direct_elf64(&original, 2048).unwrap();

    // Exact worst-case magnitudes, including -128 which cannot be negated in i8.
    let mut data = vec![128u8; 8192];
    for code in [0, 0x55, 0xaa] {
        data.extend(vec![code; 8192 / 4]);
    }
    let input = root.join("input");
    std::fs::write(&input, data).unwrap();
    let expected: Vec<u8> = [1048576i32, 0, -1048576]
        .iter()
        .flat_map(|n| n.to_le_bytes())
        .collect();
    let reference = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(root)
        .args(["ai-reference", source])
        .stdin(std::process::Stdio::from(
            std::fs::File::open(&input).unwrap(),
        ))
        .output()
        .unwrap();
    assert!(
        reference.status.success(),
        "{}",
        String::from_utf8_lossy(&reference.stderr)
    );
    assert_eq!(reference.stdout, expected);
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = Command::new(exe)
            .stdin(std::process::Stdio::from(
                std::fs::File::open(&input).unwrap(),
            ))
            .output()
            .unwrap();
        assert!(result.status.success());
        assert_eq!(result.stdout, expected);
    }
    original
}

/// Asserts that `niyam ai-verify` fails closed on every bundle tampering
/// vector—forged ELF64 bytes (`E_AI_BYTES`), forged `proof.lean` content
/// (`E_AI_BUNDLE`), direct manifest hash mismatch (`E_AI_BUNDLE`), and stale
/// manifest version or CRLF endings (`E_MANIFEST`)—and succeeds again once the
/// original artifacts are restored.
///
/// Called by `ai_kernel_bundle_and_forged_hash_rejection`, reusing
/// `assert_forged_file_rejected` and `assert_stale_manifest_rejected` from
/// `crates/niyam-cli/tests/cli_helpers/`.
///
/// Topic: tests
fn assert_ai_kernel_tamper_rejected(
    root: &std::path::Path,
    name: &str,
    dir: &std::path::Path,
    original: &[u8],
) {
    // Forged executable byte + recomputed manifest SHA-256 must fail with E_AI_BYTES.
    let mut changed = original.to_vec();
    let at = changed.len() - 36;
    changed[at] ^= 1;
    assert_forged_file_rejected(
        root,
        "ai-verify",
        name,
        "2048",
        "program",
        &changed,
        "E_AI_BYTES",
    );

    // Forged proof.lean + recomputed manifest SHA-256 must fail with E_AI_BUNDLE.
    let mut forged_proof = std::fs::read(dir.join("proof.lean")).unwrap();
    forged_proof.extend_from_slice(b"-- forged\n");
    assert_forged_file_rejected(
        root,
        "ai-verify",
        name,
        "2048",
        "proof.lean",
        &forged_proof,
        "E_AI_BUNDLE",
    );

    // Tampering a manifest hash directly without matching disk bytes must fail with E_AI_BUNDLE.
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
    let forged_hash = record
        .lines()
        .map(|line| {
            if line.starts_with("proof.lean=") {
                format!("proof.lean={}\n", "0".repeat(64))
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    std::fs::write(&manifest, forged_hash).unwrap();
    let bad_hash = run_cli(root, &["ai-verify", name, "2048"]);
    assert!(!bad_hash.status.success());
    assert!(String::from_utf8_lossy(&bad_hash.stderr).contains("E_AI_BUNDLE"));
    std::fs::write(&manifest, &record).unwrap();

    // Stale manifest version and CRLF line endings must fail with E_MANIFEST.
    assert_stale_manifest_rejected(
        root,
        "ai-verify",
        name,
        "2048",
        "niyam-ai1-v1",
        "niyam-ai1-v0",
        true,
    );

    assert!(run_cli(root, &["ai-verify", name, "2048"]).status.success());
}

/// Verify compact I/O (`NativeIO.lean`) bundle replay, ELF64 invariants,
/// forged `io.lean` proof-hash rejection, missing certificate rejection, and
/// stale manifest rejection across all host platforms.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn compact_io_bundle_replay_and_forged_proof_hash() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-io-bundle").unwrap();
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stack_locals.nym"
    );
    let name = build_bundle(temp.path(), "build-stack-machine", source, "512");
    let dir = temp.path().join(&name);
    assert!(
        !std::fs::read(dir.join("program.nym"))
            .unwrap()
            .contains(&b'\r')
    );
    niyam_proof::validate_direct_elf64(&std::fs::read(dir.join("program")).unwrap(), 512).unwrap();
    let io = dir.join("io.lean");
    let proof = std::fs::read_to_string(&io).unwrap();
    assert!(proof.contains("theorem exact_io_decode"));
    assert!(proof.contains("theorem parser_ok"));
    assert!(proof.contains("theorem printer_ok"));
    assert!(
        run_cli(temp.path(), &["verify-stack-machine", &name, "512"])
            .status
            .success()
    );
    assert_forged_file_rejected(
        temp.path(),
        "verify-stack-machine",
        &name,
        "512",
        "io.lean",
        b"tampered",
        "",
    );
    std::fs::remove_file(&io).unwrap();
    assert!(
        !run_cli(temp.path(), &["verify-stack-machine", &name, "512"])
            .status
            .success()
    );
    std::fs::write(&io, proof).unwrap();
    assert_stale_manifest_rejected(
        temp.path(),
        "verify-stack-machine",
        &name,
        "512",
        "niyam-stack-machine-v2",
        "niyam-stack-machine-v1",
        false,
    );
    assert!(
        run_cli(temp.path(), &["verify-stack-machine", &name, "512"])
            .status
            .success()
    );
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

/// Verify E4 parallel `dag-run` worker-count parity, cycle and worker-bound
/// rejections, and E6 `stream-partition` deterministic output parity and
/// quota rejections across all platforms.
///
/// Topic: tests
#[test]
fn r9_execution_bounds_parallel_dag_and_distributed_merge() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-r9-cli").unwrap();
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_niyam"))
            .args(args)
            .output()
            .unwrap()
    };
    // Wide 8-branch level graph exercises bounded multi-worker parallel dispatch.
    let mut wide = String::from("nodes 10\nnode 0 3\nnode 9 1\n");
    for i in 1..=8 {
        wide.push_str(&format!("node {i} {i}\nedge 0 {i}\nedge {i} 9\n"));
    }
    let wide_path = tmp.path().join("wide.nydag");
    std::fs::write(&wide_path, wide).unwrap();
    let seq = invoke(&["dag-run", wide_path.to_str().unwrap()]);
    assert!(
        seq.status.success(),
        "{}",
        String::from_utf8_lossy(&seq.stderr)
    );
    for workers in ["1", "2", "4", "8"] {
        let par = invoke(&["dag-run", wide_path.to_str().unwrap(), workers]);
        assert!(
            par.status.success(),
            "{}",
            String::from_utf8_lossy(&par.stderr)
        );
        assert_eq!(par.stdout, seq.stdout);
    }
    // Worker bounds rejected fail-closed.
    for bad in ["0", "65"] {
        let out = invoke(&["dag-run", wide_path.to_str().unwrap(), bad]);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
    }
    // Cyclic graph rejected fail-closed with E_DAG_CYCLE.
    let cycle_path = tmp.path().join("cycle.nydag");
    std::fs::write(
        &cycle_path,
        "nodes 2\nnode 0 1\nnode 1 2\nedge 0 1\nedge 1 0\n",
    )
    .unwrap();
    let cycle = invoke(&["dag-run", cycle_path.to_str().unwrap(), "2"]);
    assert!(!cycle.status.success());
    assert!(String::from_utf8_lossy(&cycle.stderr).contains("E_DAG_CYCLE"));

    // E6 stream-partition matches stream-square across partition counts K.
    for k in ["1", "2", "4", "8", "16"] {
        let dist = invoke(&["stream-partition", "1", "50000", "9999", k]);
        assert!(
            dist.status.success(),
            "{}",
            String::from_utf8_lossy(&dist.stderr)
        );
        assert_eq!(dist.stdout, b"11108889\n");
        assert!(String::from_utf8_lossy(&dist.stderr).contains("SHA-256 receipts verified"));
    }
    for bad in [
        ["stream-partition", "1", "50000", "9999", "0"],
        ["stream-partition", "1", "50000", "9999", "65"],
        ["stream-partition", "1", "50000", "0", "4"],
        ["stream-partition", "1", "4294967296", "9999", "4"],
    ] {
        let out = invoke(&bad);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
    }
}

/// Verify `r9-certify` fails closed with `E_PROOF_TOOL` when `NIYAM_LEAN` is
/// missing or unpinned across all four r9 Lean models.
///
/// Topic: tests
#[test]
fn r9_certificates_reject_without_pinned_lean() {
    for target in ["exec-graph", "dag", "stream", "opt"] {
        let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
            .env("NIYAM_LEAN", "/no/such/niyam-lean")
            .args(["r9-certify", target])
            .output()
            .unwrap();
        assert!(!out.status.success(), "expected failure for {target}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("E_PROOF_TOOL"),
            "stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Replay all four r9 Lean 4 certificate targets through the real `niyam` CLI
/// against checksum-pinned `NIYAM_LEAN`.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn r9_certificates_replay_all_four_models() {
    for target in ["exec-graph", "dag", "stream", "opt"] {
        let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
            .args(["r9-certify", target])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "r9-certify {target} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            String::from_utf8_lossy(&out.stdout).starts_with("PASS:"),
            "stdout={}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
}

/// Cross-platform E3 native-stream bundle replay, ELF64 header/budget check,
/// forged-hash rejection, and stale/CRLF manifest rejection (no Linux ELF
/// execution required so Windows/macOS hosts verify every proof gate).
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn native_stream_portable_bundle_replay_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-stream-port").unwrap();
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/native_stream.nym"
    );
    let bundle = build_bundle(tmp.path(), "build-stream-machine", src, "512");
    assert!(
        run_cli(tmp.path(), &["verify-stream-machine", &bundle, "512"])
            .status
            .success()
    );
    let exe = tmp.path().join(&bundle).join("program");
    let raw = std::fs::read(&exe).unwrap();
    assert_eq!(raw.len(), 390);
    assert!(niyam_proof::validate_direct_elf64(&raw, 512).is_ok());
    assert!(
        !run_cli(tmp.path(), &["verify-stream-machine", &bundle, "389"])
            .status
            .success()
    );
    let mut modified = raw;
    let pos = modified
        .windows(10)
        .position(|x| x == [0x48, 0xb9, 0x0f, 0x27, 0, 0, 0, 0, 0, 0])
        .unwrap();
    modified[pos + 2] ^= 1;
    assert_forged_file_rejected(
        tmp.path(),
        "verify-stream-machine",
        &bundle,
        "512",
        "program",
        &modified,
        "E_NATIVE_BYTES",
    );
    let manifest_path = tmp.path().join(&bundle).join("manifest.txt");
    let orig_manifest = std::fs::read_to_string(&manifest_path).unwrap();
    std::fs::write(&manifest_path, orig_manifest.replace('\n', "\r\n")).unwrap();
    let crlf_denied = run_cli(tmp.path(), &["verify-stream-machine", &bundle, "512"]);
    assert!(!crlf_denied.status.success());
    assert!(String::from_utf8_lossy(&crlf_denied.stderr).contains("E_MANIFEST"));
    std::fs::write(&manifest_path, orig_manifest).unwrap();
    assert!(
        run_cli(tmp.path(), &["verify-stream-machine", &bundle, "512"])
            .status
            .success()
    );

    let full = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/native_stream_full.nym"
    );
    let full_bundle = build_bundle(tmp.path(), "build-stream-machine", full, "512");
    assert!(
        std::fs::read_to_string(tmp.path().join(&full_bundle).join("loop.lean"))
            .unwrap()
            .contains("theorem stream_full_scan")
    );
}
