//! Opt-in universally checked runtime U64 input, direct ELF trusted backend.
use crate::{
    compact,
    native::{digest, read_source},
    runtime::{input_image, optimized_input_image, rewritten_input_image},
    tiny,
};
use niyam_proof::{
    CheckedCompactInput, CheckedInput, CheckedOptimizedInput, CheckedRewrittenInput, Scratch,
};
use std::{
    fs,
    path::{Path, PathBuf},
};
/// Result alias shared by direct-ELF input bundle build and verification steps.
///
/// Topic: direct ELF bundle verification
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Base bundle files hashed into every direct-ELF input manifest.
///
/// Topic: direct ELF bundle verification
const FILES: [&str; 4] = ["program.nym", "input.lean", "size.lean", "program"];

/// Input bundle proof profile selecting the optional profile Lean certificate,
/// stage directory prefix, and manifest header version.
///
/// Topic: direct ELF bundle verification
#[derive(Clone, Copy)]
enum Certificate<'a> {
    Guarded,
    Optimized(&'a str),
    Rewritten(&'a str),
    Compact(&'a str),
}
impl<'a> Certificate<'a> {
    /// Return the optional profile-specific Lean certificate file name and body;
    /// called by `manifest`, `write_staged_certificates`, and
    /// `verify_profile_certificates`.
    ///
    /// Topic: direct ELF bundle verification
    fn file(self) -> Option<(&'static str, &'a str)> {
        match self {
            Self::Guarded => None,
            Self::Optimized(text) => Some(("optimization.lean", text)),
            Self::Rewritten(text) => Some(("rewrite.lean", text)),
            Self::Compact(text) => Some(("compact.lean", text)),
        }
    }

    /// Return the published bundle directory prefix for this input profile;
    /// called by `commit_staged_bundle`.
    ///
    /// Topic: direct ELF bundle verification
    fn build_name(self) -> &'static str {
        match self {
            Self::Guarded => "input-build",
            Self::Optimized(_) => "input-opt-build",
            Self::Rewritten(_) => "input-rewrite-build",
            Self::Compact(_) => "input-compact-build",
        }
    }

    /// Return the expected manifest header version string for this input profile.
    ///
    /// Topic: direct ELF bundle verification
    fn manifest_version(self) -> &'static str {
        match self {
            Self::Guarded => "niyam-input-v1",
            Self::Optimized(_) => "niyam-input-opt-v1",
            Self::Rewritten(_) => "niyam-input-rewrite-v1",
            Self::Compact(_) => "niyam-input-compact-v2",
        }
    }
}

/// Format the canonical LF `manifest.txt` for a staged or verified input bundle,
/// hashing `io.lean` (compact profile), the profile certificate, and `FILES`;
/// called by `build_files` and `verify_core_certificates`.
///
/// Topic: direct ELF bundle verification
fn manifest(dir: &Path, len: usize, budget: u64, certificate: Certificate<'_>) -> Result<String> {
    let mut text = format!(
        "niyam-input-v1\nverification=universal-source-and-stack-body-and-size-and-exact-regeneration\nbackend=direct-elf-input-and-output-adapters-trusted\nlean=4.19.0-6caaee842e94\ntarget=x86_64-linux\nbytes={len}\nbudget={budget}\n"
    );
    if matches!(certificate, Certificate::Optimized(_)) {
        text = text
            .replace("niyam-input-v1", "niyam-input-opt-v1")
            .replace(
                "universal-source-and-stack-body-and-size",
                "universal-source-and-stack-body-and-no-carry-and-size",
            );
    } else if matches!(certificate, Certificate::Rewritten(_)) {
        text = text
            .replace("niyam-input-v1", "niyam-input-rewrite-v1")
            .replace(
                "universal-source-and-stack-body-and-size",
                "universal-source-and-rewrite-and-stack-body-and-no-carry-and-size",
            );
    }
    if matches!(certificate, Certificate::Compact(_)) {
        text = text
            .replace("niyam-input-v1", "niyam-input-compact-v2")
            .replace(
                "universal-source-and-stack-body-and-size",
                "universal-source-and-rewrite-and-selected-plan-and-decoded-compact-bytes-and-no-carry-and-size",
            )
            .replace(
                "direct-elf-input-and-output-adapters-trusted",
                "compact-direct-elf-decoded-guards-plan-and-decimal-adapters-abi-trusted",
            );
    }
    if matches!(certificate, Certificate::Compact(_)) {
        text.push_str("io=independent-decoded-parser-printer-block-model\n");
        text.push_str(&format!("io.lean={}\n", digest(&dir.join("io.lean"))?));
    }
    if let Some((file, _)) = certificate.file() {
        text.push_str(&format!("{file}={}\n", digest(&dir.join(file))?));
    }
    for f in FILES {
        text.push_str(&format!("{f}={}\n", digest(&dir.join(f))?));
    }
    Ok(text)
}

/// Build a portable direct-ELF64 guarded input bundle across all host platforms.
///
/// Topic: direct ELF bundle verification
pub fn build(proof: &CheckedInput, budget: u64) -> Result<PathBuf> {
    build_files(proof, input_image(proof)?, Certificate::Guarded, budget)
}

/// Build a portable direct-ELF64 guard-eliminated input bundle across all host platforms.
///
/// Topic: direct ELF bundle verification
pub fn build_opt(proof: &CheckedOptimizedInput, budget: u64) -> Result<PathBuf> {
    build_files(
        proof.input(),
        optimized_input_image(proof)?,
        Certificate::Optimized(proof.text()),
        budget,
    )
}

/// Build a portable direct-ELF64 rewritten input bundle across all host platforms.
///
/// Topic: direct ELF bundle verification
pub fn build_rewritten(proof: &CheckedRewrittenInput, budget: u64) -> Result<PathBuf> {
    build_files(
        proof.input(),
        rewritten_input_image(proof)?,
        Certificate::Rewritten(proof.text()),
        budget,
    )
}

/// Build a portable direct-ELF64 compact input bundle, validating ELF64 layout
/// invariants and certifying source, rewrite, register/immediate/spill plan,
/// both-branch admission guards, decoded body bytes, and decimal I/O blocks.
///
/// Topic: direct ELF bundle verification
pub fn build_compact(proof: &CheckedCompactInput, budget: u64) -> Result<PathBuf> {
    let image = compact::image(proof)?;
    niyam_proof::validate_direct_elf64(&image, budget)?;
    let compact_cert = proof.certify_bytes(&image)?;
    build_files(
        proof.input(),
        image,
        Certificate::Compact(&compact_cert),
        budget,
    )
}

/// Write canonical LF `program.nym`, `input.lean`, optional profile certificate,
/// `size.lean`, and optional `io.lean` into a staged bundle directory; called by
/// `build_files`.
///
/// Topic: direct ELF bundle verification
fn write_staged_certificates(
    dir: &Path,
    proof: &CheckedInput,
    certificate: Certificate<'_>,
    size: &str,
    io: Option<&str>,
) -> Result<()> {
    fs::write(dir.join("program.nym"), tiny::canonical_lf(proof.source()))?;
    fs::write(dir.join("input.lean"), proof.text())?;
    if let Some((file, text)) = certificate.file() {
        fs::write(dir.join(file), text)?;
    }
    fs::write(dir.join("size.lean"), size)?;
    if let Some(io) = io {
        fs::write(dir.join("io.lean"), io)?;
    }
    Ok(())
}

/// Write the direct-ELF64 `program` bytes, apply `0o700` execute permissions on
/// Unix hosts, and confirm on-disk byte equality before manifest hashing; called
/// by `build_files`.
///
/// Topic: direct ELF bundle verification
fn write_staged_program(dir: &Path, image: &[u8]) -> Result<()> {
    let path = dir.join("program");
    fs::write(&path, image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
    }
    if tiny::bytes(&path)? != image {
        return Err("E_NATIVE_BYTES: staged input image differs".into());
    }
    Ok(())
}

/// Atomically publish a staged input bundle directory into its final unique
/// path under `root`; called by `build_files`.
///
/// Topic: direct ELF bundle verification
fn commit_staged_bundle(root: &Path, dir: &Path, certificate: Certificate<'_>) -> Result<PathBuf> {
    let dest = root.join(
        dir.file_name()
            .ok_or("E_IO: missing stage name")?
            .to_string_lossy()
            .replacen(".input-stage", certificate.build_name(), 1),
    );
    if dest.exists() {
        return Err("E_IO: bundle already exists".into());
    }
    fs::rename(dir, &dest)?;
    Ok(dest)
}

/// Validate ELF64 invariants and binary size, stage all certificate and image
/// files, write `manifest.txt`, and publish the finished bundle directory;
/// called by `build`, `build_opt`, `build_rewritten`, and `build_compact`.
///
/// Topic: direct ELF bundle verification
fn build_files(
    proof: &CheckedInput,
    image: Vec<u8>,
    certificate: Certificate<'_>,
    budget: u64,
) -> Result<PathBuf> {
    niyam_proof::validate_direct_elf64(&image, budget)?;
    let size = niyam_proof::check_binary_size(&image, budget)?;
    let io = if matches!(certificate, Certificate::Compact(_)) {
        Some(niyam_proof::check_compact_io(&image)?)
    } else {
        None
    };
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".input-stage")?;
    let dir = stage.path();
    write_staged_certificates(dir, proof, certificate, &size, io.as_deref())?;
    write_staged_program(dir, &image)?;
    fs::write(
        dir.join("manifest.txt"),
        manifest(dir, image.len(), budget, certificate)?,
    )?;
    commit_staged_bundle(&root, dir, certificate)
}

/// Read `program.nym` from a bundle directory and fail closed on CRLF bytes;
/// called by `verify`, `verify_opt`, `verify_rewritten`, and `verify_compact`.
///
/// Topic: direct ELF bundle verification
fn read_bundle_source(dir: &Path) -> Result<String> {
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    if source.contains('\r') {
        return Err("E_BUNDLE: program.nym must use canonical LF line endings".into());
    }
    Ok(source)
}

/// Independently verify a direct-ELF64 guarded input bundle fail-closed.
///
/// Topic: direct ELF bundle verification
pub fn verify(dir: &Path, budget: u64) -> Result<()> {
    let recorded = tiny::check_manifest_header(dir, Certificate::Guarded.manifest_version())?;
    let source = read_bundle_source(dir)?;
    let proof = niyam_proof::check_input(&source)?;
    verify_files(
        dir,
        &proof,
        input_image(&proof)?,
        Certificate::Guarded,
        budget,
        &recorded,
    )
}

/// Independently verify a direct-ELF64 guard-eliminated input bundle fail-closed.
///
/// Topic: direct ELF bundle verification
pub fn verify_opt(dir: &Path, budget: u64) -> Result<()> {
    let recorded = tiny::check_manifest_header(dir, "niyam-input-opt-v1")?;
    let source = read_bundle_source(dir)?;
    let proof = niyam_proof::check_optimized_input(&source)?;
    verify_files(
        dir,
        proof.input(),
        optimized_input_image(&proof)?,
        Certificate::Optimized(proof.text()),
        budget,
        &recorded,
    )
}

/// Independently verify a direct-ELF64 rewritten input bundle fail-closed.
///
/// Topic: direct ELF bundle verification
pub fn verify_rewritten(dir: &Path, budget: u64) -> Result<()> {
    let recorded = tiny::check_manifest_header(dir, "niyam-input-rewrite-v1")?;
    let source = read_bundle_source(dir)?;
    let proof = niyam_proof::check_rewritten_input(&source)?;
    verify_files(
        dir,
        proof.input(),
        rewritten_input_image(&proof)?,
        Certificate::Rewritten(proof.text()),
        budget,
        &recorded,
    )
}

/// Independently verify a direct-ELF64 compact input bundle fail-closed: check
/// manifest version/LF header, exact regenerated ELF bytes, ELF64 layout
/// invariants, decoded guards + plan + body byte proof, decimal I/O proof,
/// binary-size proof, and manifest digests.
///
/// Topic: direct ELF bundle verification
pub fn verify_compact(dir: &Path, budget: u64) -> Result<()> {
    let recorded = tiny::check_manifest_header(dir, "niyam-input-compact-v2")?;
    let source = read_bundle_source(dir)?;
    let proof = niyam_proof::prepare_compact_input(&source)?;
    let expected = compact::image(&proof)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != expected {
        return Err("E_NATIVE_BYTES: input executable differs from regenerated bytes".into());
    }
    niyam_proof::validate_direct_elf64(&actual, budget)?;
    let compact_cert = proof.certify_bytes(&actual)?;
    verify_files(
        dir,
        proof.input(),
        expected,
        Certificate::Compact(&compact_cert),
        budget,
        &recorded,
    )
}

/// Verify `io.lean` matches freshly checked compact I/O Lean proof for the
/// compact profile, or reject unexpected `io.lean` files for non-compact
/// profiles; called by `verify_profile_certificates`.
///
/// Topic: direct ELF bundle verification
fn verify_io_certificate(dir: &Path, actual: &[u8], certificate: Certificate<'_>) -> Result<()> {
    if matches!(certificate, Certificate::Compact(_)) {
        let io = niyam_proof::check_compact_io(actual)?;
        if read_source(&dir.join("io.lean"), 262_144)? != io {
            return Err("E_BUNDLE: compact I/O proof mismatch".into());
        }
    } else if dir.join("io.lean").symlink_metadata().is_ok() {
        return Err("E_BUNDLE: unexpected compact I/O proof".into());
    }
    Ok(())
}

/// Verify that only the expected profile certificate exists and matches its
/// regenerated Lean text, plus the profile's `io.lean` contract; called by
/// `verify_files`.
///
/// Topic: direct ELF bundle verification
fn verify_profile_certificates(
    dir: &Path,
    actual: &[u8],
    certificate: Certificate<'_>,
) -> Result<()> {
    let expected_file = certificate.file().map(|(file, _)| file);
    for file in ["optimization.lean", "rewrite.lean", "compact.lean"] {
        if Some(file) != expected_file && dir.join(file).symlink_metadata().is_ok() {
            return Err("E_BUNDLE: unexpected proof profile".into());
        }
    }
    if let Some((file, text)) = certificate.file()
        && read_source(&dir.join(file), 524_288)? != text
    {
        return Err("E_BUNDLE: optimization proof mismatch".into());
    }
    verify_io_certificate(dir, actual, certificate)
}

/// Verify `input.lean`, `size.lean`, and the canonical `manifest.txt` digest
/// block against freshly regenerated proofs and manifest; called by
/// `verify_files`.
///
/// Topic: direct ELF bundle verification
fn verify_core_certificates(
    dir: &Path,
    proof: &CheckedInput,
    actual: &[u8],
    certificate: Certificate<'_>,
    budget: u64,
    recorded_manifest: &str,
) -> Result<()> {
    let size = niyam_proof::check_binary_size(actual, budget)?;
    if read_source(&dir.join("input.lean"), 262_144)? != proof.text() {
        return Err("E_BUNDLE: input proof, budget or manifest mismatch".into());
    }
    if read_source(&dir.join("size.lean"), 4096)? != size {
        return Err("E_BUNDLE: input proof, budget or manifest mismatch".into());
    }
    if recorded_manifest != manifest(dir, actual.len(), budget, certificate)? {
        return Err("E_BUNDLE: input proof, budget or manifest mismatch".into());
    }
    Ok(())
}

/// Independently verify exact regenerated executable bytes, ELF64 layout,
/// profile/I/O certificates, core Lean certificates, and manifest digests for
/// an input bundle; called by `verify`, `verify_opt`, `verify_rewritten`, and
/// `verify_compact`.
///
/// Topic: direct ELF bundle verification
fn verify_files(
    dir: &Path,
    proof: &CheckedInput,
    expected: Vec<u8>,
    certificate: Certificate<'_>,
    budget: u64,
    recorded_manifest: &str,
) -> Result<()> {
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != expected {
        return Err("E_NATIVE_BYTES: input executable differs from regenerated bytes".into());
    }
    niyam_proof::validate_direct_elf64(&actual, budget)?;
    verify_profile_certificates(dir, &actual, certificate)?;
    verify_core_certificates(dir, proof, &actual, certificate, budget, recorded_manifest)
}
