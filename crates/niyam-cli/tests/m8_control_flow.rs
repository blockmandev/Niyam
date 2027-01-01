//! Integration tests for M8.8 multi-mapping conditional/loop control flow,
//! M2 ownership/borrow/cleanup enforcement, and IO1 fail-closed replay.
use std::process::Command;

/// Shared M8.8 multi-mapping conditional branch program fixture used by both
/// portable adversarial CLI tests and Linux native execution/tamper replay tests.
///
/// Topic: tests
const M88_BRANCH_SRC: &str = r#"fn main(n: U64) -> U64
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

/// Shared M8.8 multi-mapping bounded loop program fixture used by both portable
/// adversarial CLI tests and Linux native execution/tamper replay tests.
///
/// Topic: tests
const M88_LOOP_SRC: &str = r#"fn main(n: U64) -> U64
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

/// Verify M8.8 `build-heap-machine` fails closed with typed spanned diagnostics
/// on adversarial ownership/bounds/branching/loop programs and missing Lean,
/// never publishing partial artifacts on any platform.
///
/// Topic: tests
#[test]
fn heap_machine_adversarial_rejection_fails_closed() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-heap-adv").unwrap();
    let cases = [
        (
            "oob.nym",
            M88_BRANCH_SRC.replace("write_word(a1, 0, n + 5)", "write_word(a1, 2, n + 5)"),
            "E_HEAP_BOUNDS",
        ),
        (
            "invalid_id.nym",
            M88_BRANCH_SRC.replace("write_word(a1, 0, n + 5)", "write_word(bad_id, 0, n + 5)"),
            "E_HEAP_INVALID_ID",
        ),
        (
            "asym_branch.nym",
            M88_BRANCH_SRC.replace(
                "        let fb = free(b2);\n        va + vb\n    };",
                "        va + vb\n    };",
            ),
            "E_HEAP_BRANCH_CLEANUP",
        ),
        (
            "borrow_write.nym",
            M88_BRANCH_SRC.replace(
                "        let va = read_word(ba, 0);",
                "        let bad = write_word(ba, 0, n + 1);\n        let va = read_word(ba, 0);",
            ),
            "E_HEAP_BORROW",
        ),
        (
            "loop_cleanup.nym",
            M88_LOOP_SRC.replace("state + 1", "free(a1)"),
            "E_HEAP_LOOP_CLEANUP",
        ),
        (
            "loop_leak.nym",
            M88_LOOP_SRC.replace("    let fb = free(b2);\n", ""),
            "E_HEAP_LEAK",
        ),
    ];
    for (file, src, expected) in cases {
        let path = temp.path().join(file);
        std::fs::write(&path, src).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
            .current_dir(temp.path())
            .env("NIYAM_LEAN", "/no/such/niyam-lean")
            .args(["build-heap-machine", path.to_str().unwrap(), "512"])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{file} unexpectedly succeeded");
        assert!(out.stdout.is_empty());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(expected),
            "{file}: expected {expected}, got {stderr}"
        );
        assert!(!temp.path().join("target/niyam").exists());
    }
    let valid_path = temp.path().join("valid_branch.nym");
    std::fs::write(&valid_path, M88_BRANCH_SRC).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(temp.path())
        .env("NIYAM_LEAN", "/no/such/niyam-lean")
        .args(["build-heap-machine", valid_path.to_str().unwrap(), "512"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("E_PROOF_TOOL"));
    assert!(!temp.path().join("target/niyam").exists());
}

/// Copy all top-level bundle files from `src` into a fresh isolated directory `dst`.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn copy_bundle_dir(src: &std::path::Path, dst: &std::path::Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dst)?;
    for entry in std::fs::read_dir(src)? {
        let entry = entry?;
        if entry.file_type()?.is_file() {
            std::fs::copy(entry.path(), dst.join(entry.file_name()))?;
        }
    }
    Ok(())
}

/// Run `verify-heap-machine` on one isolated bundle copy after applying `mutate`.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn run_bundle_case(
    src_bundle: &std::path::Path,
    prefix: &str,
    mutate: impl FnOnce(&std::path::Path),
    expected_err: Option<&str>,
) {
    let scratch = niyam_proof::Scratch::create(&std::env::temp_dir(), prefix).unwrap();
    let dst = scratch.path().join("bundle");
    copy_bundle_dir(src_bundle, &dst).unwrap();
    mutate(&dst);
    let out = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(scratch.path())
        .args(["verify-heap-machine", "bundle", "512"])
        .output()
        .unwrap();
    match expected_err {
        None => assert!(
            out.status.success(),
            "{prefix}: {}",
            String::from_utf8_lossy(&out.stderr)
        ),
        Some(code) => {
            assert!(!out.status.success(), "{prefix} unexpectedly succeeded");
            if !code.is_empty() {
                assert!(
                    String::from_utf8_lossy(&out.stderr).contains(code),
                    "{prefix}: expected {code}, got {}",
                    String::from_utf8_lossy(&out.stderr)
                );
            }
        }
    }
}

/// Mutate a bundle's `program` syscall immediate and forge its `manifest.txt` hash.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn forge_program_and_manifest(dir: &std::path::Path) {
    let exe = dir.join("program");
    let mut modified = std::fs::read(&exe).unwrap();
    let pos = modified
        .windows(4)
        .position(|w| w == [0x6a, 11, 0x58, 0x0f])
        .unwrap();
    modified[pos + 1] = 9;
    std::fs::write(&exe, &modified).unwrap();
    let hash = niyam_core::sha256_hex(&modified);
    let manifest = dir.join("manifest.txt");
    let record = std::fs::read_to_string(&manifest).unwrap();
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
}

/// Verify positive replay and fail-closed tamper rejection on an M8.8
/// heap-machine bundle using isolated scratch copies in two 2-thread scoped waves.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn assert_m88_bundle_replay_and_tamper(root: &std::path::Path, bundle: &str) {
    let src_bundle = root.join(bundle);
    std::thread::scope(|scope| {
        let a = scope.spawn(|| run_bundle_case(&src_bundle, "niyam-m88-ok", |_| {}, None));
        let b = scope.spawn(|| {
            run_bundle_case(
                &src_bundle,
                "niyam-m88-bin",
                forge_program_and_manifest,
                Some("E_NATIVE_BYTES"),
            )
        });
        a.join().unwrap();
        b.join().unwrap();
    });
    std::thread::scope(|scope| {
        let c = scope.spawn(|| {
            run_bundle_case(
                &src_bundle,
                "niyam-m88-loop",
                |dir| std::fs::write(dir.join("loop.lean"), "tampered").unwrap(),
                Some(""),
            )
        });
        let d = scope.spawn(|| {
            run_bundle_case(
                &src_bundle,
                "niyam-m88-io",
                |dir| std::fs::write(dir.join("io.lean"), "tampered").unwrap(),
                Some(""),
            )
        });
        c.join().unwrap();
        d.join().unwrap();
    });
}

/// Build an M8.8 heap-machine bundle in `tmp` and return its relative bundle path.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build_m88_bundle(tmp: &std::path::Path, file_name: &str, src: &str) -> String {
    let path = tmp.join(file_name);
    std::fs::write(&path, src).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_niyam"))
        .current_dir(tmp)
        .args(["build-heap-machine", path.to_str().unwrap(), "512"])
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    String::from_utf8(built.stdout).unwrap().trim().to_owned()
}

/// Exercise end-to-end M8.8 multi-mapping conditional branch native Linux x86-64
/// execution parity, isolated tamper replay, and RLIMIT_AS allocation failure unwind.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn multi_heap_branch_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-m88-branch").unwrap();
    let bundle = build_m88_bundle(tmp.path(), "multi_branch.nym", M88_BRANCH_SRC);
    let exe = tmp.path().join(&bundle).join("program");
    for n in [0u64, 1, 15, 16, 17, 1023] {
        let out = Command::new(&exe).arg(n.to_string()).output().unwrap();
        assert!(out.status.success(), "branch n={n}");
        let expected = if n < 16 {
            (n + 5) + (n + 9)
        } else {
            (n + 3) + (n + 12)
        };
        assert_eq!(out.stdout, format!("{expected}\n").as_bytes());
    }
    let oob_in = Command::new(&exe).arg("1024").output().unwrap();
    assert_eq!(oob_in.status.code(), Some(2));
    assert!(oob_in.stdout.is_empty());
    assert_m88_bundle_replay_and_tamper(tmp.path(), &bundle);

    let big_src = M88_BRANCH_SRC
        .replace("n <= 1023", "n <= 524280")
        .replace("result <= 2068", "result <= 1050000");
    let big_bundle = build_m88_bundle(tmp.path(), "big_branch.nym", &big_src);
    let exe_big = tmp.path().join(big_bundle).join("program");
    let failed = Command::new("prlimit")
        .arg("--as=6291456")
        .arg("--")
        .arg(&exe_big)
        .arg("524280")
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(3));
    assert!(failed.stdout.is_empty());
}

/// Exercise end-to-end M8.8 multi-mapping bounded loop native Linux x86-64
/// execution parity and isolated tamper replay across two 2-thread scoped waves.
///
/// Topic: tests
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires pinned Lean"]
fn multi_heap_loop_native_and_tamper() {
    let tmp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-m88-loop").unwrap();
    let bundle_lp = build_m88_bundle(tmp.path(), "multi_loop.nym", M88_LOOP_SRC);
    let exe_lp = tmp.path().join(&bundle_lp).join("program");
    for n in [0u64, 1, 7, 8, 9, 25, 1023] {
        let out = Command::new(&exe_lp).arg(n.to_string()).output().unwrap();
        assert!(out.status.success(), "loop n={n}");
        let mut s = 0u64;
        for _ in 0..n {
            s = if s < 8 { s + 1 } else { s - 1 };
        }
        assert_eq!(out.stdout, format!("{}\n", (s + 5) + (n + 7)).as_bytes());
    }
    let oob_lp = Command::new(&exe_lp).arg("1024").output().unwrap();
    assert_eq!(oob_lp.status.code(), Some(2));
    assert!(oob_lp.stdout.is_empty());
    assert_m88_bundle_replay_and_tamper(tmp.path(), &bundle_lp);
}
