//! Cross-platform negative-gate integration tests for r7 direct-ELF64 commands
//! (`NIYAM_LEAN` pinning and stale/CRLF manifest rejection).

mod common;

use common::{assert_lean_tool_rejected, assert_manifest_rejected};

/// Verify direct-ELF commands fail closed with `E_PROOF_TOOL` on both missing
/// and unpinned `NIYAM_LEAN` binaries without creating `target/niyam`, and fail
/// closed with `E_MANIFEST` on stale or CRLF manifests across all host platforms.
///
/// Topic: tests
#[test]
fn r7_direct_elf_rejects_unpinned_lean_and_malformed_manifests() {
    let temp = niyam_proof::Scratch::create(&std::env::temp_dir(), "niyam-r7-neg").unwrap();
    let cli = env!("CARGO_BIN_EXE_niyam");
    let closed_src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/universal_add.nym"
    );
    let input_src = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/input_add.nym");
    let stack_src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stack_locals.nym"
    );

    for lean_val in ["/no/such/niyam-lean", cli] {
        for (cmd, src) in [
            ("build-tiny", closed_src),
            ("build-native-checked", closed_src),
            ("build-input-compact", input_src),
            ("build-stack-machine", stack_src),
        ] {
            assert_lean_tool_rejected(temp.path(), lean_val, cmd, src, "512");
        }
    }

    let bad_bundle = temp.path().join("bad-bundle");
    std::fs::create_dir_all(&bad_bundle).unwrap();
    let bundle_str = bad_bundle.to_str().unwrap();
    for (cmd, wrong_hdr) in [
        ("verify-tiny", "niyam-tiny-v0\n"),
        ("verify-native-checked", "niyam-native-checked-v1\n"),
        ("verify-input-compact", "niyam-input-compact-v1\n"),
        ("verify-stack-machine", "niyam-stack-machine-v1\n"),
        ("verify-tiny", "niyam-tiny-v1\r\n"),
    ] {
        std::fs::write(bad_bundle.join("manifest.txt"), wrong_hdr).unwrap();
        assert_manifest_rejected(temp.path(), cmd, bundle_str, "512");
    }
}
