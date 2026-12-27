//! Closed-program specialization. Machine code is not formally verified.
use niyam_eval::Value;
use niyam_proof::{CheckedProof, Scratch};
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const RUST: &str = "1.101.0";
const RUST_ID: &str = "rustc 1.101.0 (4fe83d837";
const FILES: [&str; 4] = ["program.nym", "proof.lean", "native.rs", "program"];

fn native_source(value: Value) -> String {
    // Only canonical integer/boolean literals can enter emitted Rust.
    match value {
        Value::U64(n) => format!("fn main() {{ println!(\"{{}}\", {n}u64); }}\n"),
        Value::Bool(b) => format!("fn main() {{ println!(\"{{}}\", {b}); }}\n"),
    }
}
pub(crate) fn regular_file(path: &Path, max: u64) -> Result<()> {
    let metadata = fs::symlink_metadata(path)?;
    if !metadata.file_type().is_file() || metadata.len() > max {
        return Err(
            "E_BUNDLE: expected bounded regular file, not a symlink or special file".into(),
        );
    }
    Ok(())
}
pub(crate) fn digest(path: &Path) -> Result<String> {
    regular_file(path, 64 * 1024 * 1024)?;
    let out = Command::new("sha256sum")
        .arg("--")
        .arg(path)
        .stdin(Stdio::null())
        .output()?;
    if !out.status.success() {
        return Err("E_MANIFEST: hashing failed".into());
    }
    let output = String::from_utf8(out.stdout)?;
    let hash = output
        .split_whitespace()
        .next()
        .ok_or("E_MANIFEST: missing hash")?;
    if hash.len() != 64 || !hash.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err("E_MANIFEST: invalid hash".into());
    }
    Ok(hash.to_owned())
}
fn manifest(dir: &Path) -> Result<String> {
    let mut s = format!(
        "niyam-bundle-v3\nverification=source-model-main-and-universal-numeric-helpers-and-exact-rebuild\nrust={RUST}\nlean=4.19.0-6caaee842e94\ntarget=x86_64-unknown-linux-gnu\n"
    );
    for file in FILES {
        s.push_str(&format!("{file}={}\n", digest(&dir.join(file))?));
    }
    Ok(s)
}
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

pub fn build(proof: &CheckedProof) -> Result<PathBuf> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("E_TARGET: only Linux x86-64 is supported".into());
    }
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".stage")?;
    let dir = stage.path();
    fs::write(dir.join("program.nym"), proof.source())?;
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

pub fn run(bundle: &Path) -> Result<()> {
    let status = Command::new(bundle.join("program"))
        .stdin(Stdio::null())
        .status()?;
    if !status.success() {
        return Err("E_RUN: program failed".into());
    }
    Ok(())
}

pub fn read_source(path: &Path, max: u64) -> Result<String> {
    regular_file(path, max)?;
    let mut s = String::new();
    fs::File::open(path)?.take(max + 1).read_to_string(&mut s)?;
    if s.len() as u64 > max {
        return Err("E_LIMIT: file size limit".into());
    }
    Ok(s)
}

pub fn verify(bundle: &Path) -> Result<()> {
    let source = read_source(&bundle.join("program.nym"), 65_536)?;
    let proof_text = read_source(&bundle.join("proof.lean"), 262_144)?;
    let rust_text = read_source(&bundle.join("native.rs"), 4096)?;
    let manifest_text = read_source(&bundle.join("manifest.txt"), 4096)?;
    let proof = niyam_proof::check_source(&source)?;
    if proof.text() != proof_text || native_source(proof.value()) != rust_text {
        return Err("E_BUNDLE: source, regenerated proof or emitter mismatch".into());
    }
    // Manifest hashes are provenance only, not an authentication root. Never
    // compile the supplied native.rs or execute the supplied program.

    if manifest(bundle)? != manifest_text {
        return Err("E_BUNDLE: recorded artifact hash mismatch".into());
    }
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
