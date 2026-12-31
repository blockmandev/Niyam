//! Closed-program specialization and fail-closed artifact bundle verification.
//! Native machine code is emitted via pinned Rust 1.101.0 and is not formally verified.
use niyam_core::{CORE_MODEL_VERSION, IrProgram, Sha256};
use niyam_eval::Value;
use niyam_proof::{CheckedProof, Scratch};
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

/// Result alias for CLI bundle and native-build operations.
///
/// Topic: native bundle verification
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
/// Pinned Rust toolchain version required for reproducible native rebuilds.
///
/// Topic: native bundle verification
const RUST: &str = "1.101.0";
/// Expected prefix of `rustc --version` for the pinned toolchain.
///
/// Topic: native bundle verification
const RUST_ID: &str = "rustc 1.101.0 (4fe83d837";
/// Bundle manifest version header binding canonical IR and modular certificates.
///
/// Topic: native bundle verification
const BUNDLE_VERSION: &str = "niyam-bundle-v4";
/// Verification scope label recorded in bundle manifests.
///
/// Topic: native bundle verification
const VERIFICATION_SCOPE: &str = "canonical-ir-modular-contracts-and-exact-rebuild";
/// Pinned Lean checker version recorded in bundle manifests.
///
/// Topic: native bundle verification
const LEAN_ID: &str = "4.19.0-6caaee842e94";
/// Supported native executable target recorded in bundle manifests.
///
/// Topic: native bundle verification
const TARGET_TRIPLE: &str = "x86_64-unknown-linux-gnu";
/// Maximum accepted generated Lean proof size when verifying bundles.
///
/// Topic: native bundle verification
const MAX_PROOF_FILE: u64 = 524_288;
/// Maximum accepted canonical `.nyir` artifact size when verifying bundles.
///
/// Topic: native bundle verification
const MAX_IR_FILE: u64 = 262_144;
/// Exact ordered list of regular files hashed in `manifest.txt`.
///
/// Topic: native bundle verification
const FILES: [&str; 5] = [
    "program.nym",
    "program.nyir",
    "proof.lean",
    "native.rs",
    "program",
];

/// Generate the minimal constant-result Rust program for a verified closed `main`.
///
/// Topic: native bundle verification
fn native_source(value: Value) -> String {
    // Only canonical integer/boolean literals can enter emitted Rust.
    match value {
        Value::U64(n) => format!("fn main() {{ println!(\"{{}}\", {n}u64); }}\n"),
        Value::Bool(b) => format!("fn main() {{ println!(\"{{}}\", {b}); }}\n"),
    }
}

/// Validate that `path` is a bounded regular file (rejecting symlinks, directories,
/// and special files) up to `max` bytes; shared across CLI bundle commands.
///
/// Topic: native bundle verification
pub(crate) fn regular_file(path: &Path, max: u64) -> Result<()> {
    let metadata = fs::symlink_metadata(path)?;
    if !metadata.file_type().is_file() || metadata.len() > max {
        return Err(
            "E_BUNDLE: expected bounded regular file, not a symlink or special file".into(),
        );
    }
    Ok(())
}

/// Compute the canonical lowercase 64-hex FIPS 180-4 SHA-256 digest of a bounded
/// regular file using pure safe Rust (cross-platform, zero external tools).
///
/// Topic: artifact hashing
pub(crate) fn digest(path: &Path) -> Result<String> {
    const MAX_HASH_BYTES: u64 = 64 * 1024 * 1024;
    regular_file(path, MAX_HASH_BYTES)?;
    let mut file = fs::File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 65_536];
    let mut total: u64 = 0;
    loop {
        let read = file.read(&mut buf)?;
        if read == 0 {
            break;
        }
        total = total
            .checked_add(read as u64)
            .ok_or("E_MANIFEST: hashed byte count overflow")?;
        if total > MAX_HASH_BYTES {
            return Err("E_LIMIT: file size exceeded during hashing".into());
        }
        hasher.update(&buf[..read]);
    }
    Ok(hasher.finalize_hex())
}

/// Build the canonical LF `manifest.txt` recording bundle version, model version,
/// pinned toolchains, and SHA-256 digests of every bundle artifact.
///
/// Topic: native bundle verification
fn manifest(dir: &Path) -> Result<String> {
    let mut s = format!(
        "{BUNDLE_VERSION}\n\
         model={CORE_MODEL_VERSION}\n\
         verification={VERIFICATION_SCOPE}\n\
         rust={RUST}\n\
         lean={LEAN_ID}\n\
         target={TARGET_TRIPLE}\n"
    );
    for file in FILES {
        s.push_str(&format!("{file}={}\n", digest(&dir.join(file))?));
    }
    Ok(s)
}

/// Validate an untrusted `manifest.txt` fail-closed for canonical LF format,
/// exact version/model/toolchain headers, and matching SHA-256 artifact hashes;
/// called by `verify`.
///
/// Topic: native bundle verification
pub(crate) fn validate_manifest_and_hashes(bundle: &Path, manifest_text: &str) -> Result<()> {
    if manifest_text.contains('\r') || !manifest_text.ends_with('\n') {
        return Err("E_MANIFEST: manifest must use canonical LF line endings".into());
    }
    let lines: Vec<&str> = manifest_text.lines().collect();
    if lines.len() != 6 + FILES.len() {
        return Err("E_MANIFEST: malformed manifest entry count".into());
    }
    if lines[0] != BUNDLE_VERSION {
        return Err(format!(
            "E_MANIFEST: unsupported bundle version '{}' (expected {BUNDLE_VERSION})",
            lines[0]
        )
        .into());
    }
    if lines[1] != format!("model={CORE_MODEL_VERSION}") {
        return Err(format!(
            "E_MANIFEST: core model version mismatch '{}' (expected model={CORE_MODEL_VERSION})",
            lines[1]
        )
        .into());
    }
    if lines[2] != format!("verification={VERIFICATION_SCOPE}")
        || lines[3] != format!("rust={RUST}")
        || lines[4] != format!("lean={LEAN_ID}")
        || lines[5] != format!("target={TARGET_TRIPLE}")
    {
        return Err("E_MANIFEST: manifest toolchain or verification metadata mismatch".into());
    }
    for (offset, file) in FILES.iter().enumerate() {
        let entry = lines[6 + offset];
        let Some(recorded) = entry.strip_prefix(&format!("{file}=")) else {
            return Err(format!("E_MANIFEST: missing or out-of-order digest for {file}").into());
        };
        if recorded.len() != 64
            || !recorded
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(format!("E_MANIFEST: invalid SHA-256 digest format for {file}").into());
        }
        let actual = digest(&bundle.join(file))?;
        if actual != recorded {
            return Err(format!("E_BUNDLE: recorded artifact hash mismatch for {file}").into());
        }
    }
    Ok(())
}

/// Construct a sanitized `rustup run 1.101.0 rustc` command with implicit flag
/// environment variables stripped; called by `compile_native`.
///
/// Topic: native bundle verification
fn rust_command() -> Command {
    let mut cmd = Command::new("rustup");
    cmd.args(["run", RUST, "rustc"]).stdin(Stdio::null());
    // Clear compiler wrapper and implicit compiler flags for the direct invocation.
    for var in [
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "RUSTUP_TOOLCHAIN",
    ] {
        cmd.env_remove(var);
    }
    cmd
}

/// Compile regenerated `native.rs` inside private staging directory `dir` using
/// pinned Rust 1.101.0 and remapped paths for byte-identical Linux x86-64 output.
///
/// Topic: native bundle verification
fn compile_native(dir: &Path) -> Result<()> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("E_TARGET: only Linux x86-64 is supported".into());
    }
    let version = rust_command().arg("--version").output()?;
    if !version.status.success() || !String::from_utf8_lossy(&version.stdout).starts_with(RUST_ID) {
        return Err("E_TOOLCHAIN: pinned Rust 1.101.0 required".into());
    }
    let canonical = dir.canonicalize()?;
    let remap = format!("--remap-path-prefix={}=/niyam", canonical.display());
    // Compile only regenerated source in a private directory. Stable relative
    // filenames, crate name and path remapping avoid scratch-path variation.
    let output = rust_command()
        .current_dir(&canonical)
        .arg(remap)
        .args([
            "--edition=2024",
            "--crate-name=niyam_program",
            "--target=x86_64-unknown-linux-gnu",
            "-C",
            "opt-level=z",
            "-C",
            "strip=symbols",
            "-C",
            "panic=abort",
        ])
        .arg("native.rs")
        .arg("-o")
        .arg("program")
        .output()?;
    if !output.status.success() {
        return Err(format!("E_CODEGEN: {}", String::from_utf8_lossy(&output.stderr)).into());
    }
    Ok(())
}

/// Read a bounded regular native executable file into memory for exact byte comparison.
///
/// Topic: native bundle verification
fn binary_bytes(path: &Path) -> Result<Vec<u8>> {
    const MAX: u64 = 64 * 1024 * 1024;
    regular_file(path, MAX)?;
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take(MAX + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() as u64 > MAX {
        return Err("E_LIMIT: native executable size limit".into());
    }
    Ok(bytes)
}

/// Stage and atomically publish a verified v4 bundle containing source, canonical
/// typed IR (`program.nyir`), Lean certificate, Rust emitter source, native binary,
/// and SHA-256 provenance manifest.
///
/// Topic: native bundle verification
pub fn build(proof: &CheckedProof) -> Result<PathBuf> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("E_TARGET: only Linux x86-64 is supported".into());
    }
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".stage")?;
    let dir = stage.path();
    fs::write(dir.join("program.nym"), proof.source())?;
    fs::write(dir.join("program.nyir"), proof.ir_artifact())?;
    fs::write(dir.join("proof.lean"), proof.text())?;
    fs::write(dir.join("native.rs"), native_source(proof.value()))?;
    compile_native(dir)?;
    fs::write(dir.join("manifest.txt"), manifest(dir)?)?;
    // Unique paths; failed stages never publish or replace an earlier successful build.
    let name = dir
        .file_name()
        .ok_or("E_IO: missing stage name")?
        .to_string_lossy();
    let dest = root.join(name.replacen(".stage", "build", 1));
    if dest.exists() {
        return Err("E_IO: bundle already exists".into());
    }
    fs::rename(dir, &dest)?;
    Ok(dest)
}

/// Execute the freshly built native binary inside a verified bundle directory.
/// Fails closed with `E_TARGET` on non-Linux x86-64 hosts.
///
/// Topic: native bundle verification
pub fn run(bundle: &Path) -> Result<()> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("E_TARGET: executing Linux x86-64 binaries requires Linux x86-64".into());
    }
    let status = Command::new(bundle.join("program"))
        .stdin(Stdio::null())
        .status()?;
    if !status.success() {
        return Err("E_RUN: program failed".into());
    }
    Ok(())
}

/// Read a bounded regular UTF-8 text file up to `max` bytes; shared across CLI commands.
///
/// Topic: native bundle verification
pub fn read_source(path: &Path, max: u64) -> Result<String> {
    regular_file(path, max)?;
    let mut s = String::new();
    fs::File::open(path)?.take(max + 1).read_to_string(&mut s)?;
    if s.len() as u64 > max {
        return Err("E_LIMIT: file size limit".into());
    }
    Ok(s)
}

/// Independently verify a bundle fail-closed: check manifest version/model/hashes,
/// validate canonical typed IR artifact, replay the Lean source/IR certificate,
/// compare regenerated IR/proof/Rust text, and independently rebuild the executable.
///
/// Topic: native bundle verification
pub fn verify(bundle: &Path) -> Result<()> {
    let manifest_text = read_source(&bundle.join("manifest.txt"), 4096)?;
    validate_manifest_and_hashes(bundle, &manifest_text)?;

    let source = read_source(&bundle.join("program.nym"), 65_536)?;
    let ir_text = read_source(&bundle.join("program.nyir"), MAX_IR_FILE)?;
    let proof_text = read_source(&bundle.join("proof.lean"), MAX_PROOF_FILE)?;
    let rust_text = read_source(&bundle.join("native.rs"), 4096)?;

    // Independently validate the recorded canonical typed IR artifact before proof replay.
    IrProgram::parse_and_validate_artifact(&ir_text, true)?;

    let proof = niyam_proof::check_source(&source)?;
    if proof.ir_artifact() != ir_text
        || proof.text() != proof_text
        || native_source(proof.value()) != rust_text
    {
        return Err("E_BUNDLE: source, regenerated IR, proof or emitter mismatch".into());
    }
    // Manifest hashes are provenance only, not an authentication root. Never
    // compile the supplied native.rs or execute the supplied program.
    let rebuilt = Scratch::create(&std::env::temp_dir(), "niyam-verify-rebuild")?;
    fs::write(
        rebuilt.path().join("native.rs"),
        native_source(proof.value()),
    )?;
    compile_native(rebuilt.path())?;
    if binary_bytes(&rebuilt.path().join("program"))? != binary_bytes(&bundle.join("program"))? {
        return Err("E_NATIVE_BYTES: executable differs from independently rebuilt bytes".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify safe-Rust file hashing and fail-closed rejection of stale manifest
    /// versions, model mismatches, corrupted hashes, and malformed IR artifacts.
    ///
    /// Topic: tests
    #[test]
    fn manifest_and_ir_bundle_validation_fails_closed() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-native-unit").unwrap();
        let dir = temp.path();
        let src = "fn main() -> U64 { 42 }\n";
        let checked = niyam_core::check(niyam_syntax::parse(src).unwrap(), true).unwrap();
        let ir_art = checked.ir().encode_artifact();
        fs::write(dir.join("program.nym"), src).unwrap();
        fs::write(dir.join("program.nyir"), &ir_art).unwrap();
        fs::write(dir.join("proof.lean"), "-- placeholder\n").unwrap();
        fs::write(dir.join("native.rs"), native_source(Value::U64(42))).unwrap();
        fs::write(dir.join("program"), b"fake-elf").unwrap();

        let valid_manifest = manifest(dir).unwrap();
        validate_manifest_and_hashes(dir, &valid_manifest).unwrap();

        // Stale v3 manifest fails closed with E_MANIFEST.
        let v3 = valid_manifest.replacen("niyam-bundle-v4", "niyam-bundle-v3", 1);
        let err = validate_manifest_and_hashes(dir, &v3).unwrap_err();
        assert!(err.to_string().contains("E_MANIFEST"), "{err}");

        // Wrong model version fails closed with E_MANIFEST.
        let bad_model = valid_manifest.replacen("model=core-model-v1", "model=core-model-v0", 1);
        let err = validate_manifest_and_hashes(dir, &bad_model).unwrap_err();
        assert!(err.to_string().contains("E_MANIFEST"), "{err}");

        // CRLF manifest fails closed with E_MANIFEST.
        let crlf_manifest = valid_manifest.replace('\n', "\r\n");
        let err = validate_manifest_and_hashes(dir, &crlf_manifest).unwrap_err();
        assert!(err.to_string().contains("E_MANIFEST"), "{err}");

        // LF->CRLF change to program.nym without updating manifest fails closed with E_BUNDLE.
        fs::write(dir.join("program.nym"), src.replace('\n', "\r\n")).unwrap();
        let err = validate_manifest_and_hashes(dir, &valid_manifest).unwrap_err();
        assert!(err.to_string().contains("E_BUNDLE"), "{err}");
        fs::write(dir.join("program.nym"), src).unwrap();

        // Tampered file without updating manifest fails closed with E_BUNDLE.
        fs::write(dir.join("program.nyir"), "corrupted").unwrap();
        let err = validate_manifest_and_hashes(dir, &valid_manifest).unwrap_err();
        assert!(err.to_string().contains("E_BUNDLE"), "{err}");

        // Recomputing manifest over corrupted IR still fails closed in verify with E_IR_VERSION.
        let forged_manifest = manifest(dir).unwrap();
        fs::write(dir.join("manifest.txt"), forged_manifest).unwrap();
        let err = verify(dir).unwrap_err();
        assert!(err.to_string().contains("E_IR_VERSION"), "{err}");
    }
}
