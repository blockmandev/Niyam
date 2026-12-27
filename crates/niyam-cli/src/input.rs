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
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const FILES: [&str; 4] = ["program.nym", "input.lean", "size.lean", "program"];

#[derive(Clone, Copy)]
enum Certificate<'a> {
    Guarded,
    Optimized(&'a str),
    Rewritten(&'a str),
    Compact(&'a str),
}
impl<'a> Certificate<'a> {
    fn file(self) -> Option<(&'static str, &'a str)> {
        match self {
            Self::Guarded => None,
            Self::Optimized(text) => Some(("optimization.lean", text)),
            Self::Rewritten(text) => Some(("rewrite.lean", text)),
            Self::Compact(text) => Some(("compact.lean", text)),
        }
    }
    fn build_name(self) -> &'static str {
        match self {
            Self::Guarded => "input-build",
            Self::Optimized(_) => "input-opt-build",
            Self::Rewritten(_) => "input-rewrite-build",
            Self::Compact(_) => "input-compact-build",
        }
    }
}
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
                "universal-source-and-rewrite-and-selected-plan-and-no-carry-and-size",
            )
            .replace(
                "direct-elf-input-and-output-adapters-trusted",
                "compact-direct-elf-encoder-decimal-adapters-decoded-block-model-abi-trusted",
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

pub fn build(proof: &CheckedInput, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    build_files(proof, input_image(proof)?, Certificate::Guarded, budget)
}
pub fn build_opt(proof: &CheckedOptimizedInput, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    build_files(
        proof.input(),
        optimized_input_image(proof)?,
        Certificate::Optimized(proof.text()),
        budget,
    )
}
pub fn build_rewritten(proof: &CheckedRewrittenInput, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    build_files(
        proof.input(),
        rewritten_input_image(proof)?,
        Certificate::Rewritten(proof.text()),
        budget,
    )
}
pub fn build_compact(proof: &CheckedCompactInput, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    build_files(
        proof.input(),
        compact::image(proof)?,
        Certificate::Compact(proof.text()),
        budget,
    )
}
fn build_files(
    proof: &CheckedInput,
    image: Vec<u8>,
    certificate: Certificate<'_>,
    budget: u64,
) -> Result<PathBuf> {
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
    fs::write(dir.join("program.nym"), proof.source())?;
    fs::write(dir.join("input.lean"), proof.text())?;
    if let Some((file, text)) = certificate.file() {
        fs::write(dir.join(file), text)?;
    }
    fs::write(dir.join("size.lean"), size)?;
    if let Some(io) = io {
        fs::write(dir.join("io.lean"), io)?;
    }
    let path = dir.join("program");
    fs::write(&path, &image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
    }
    if tiny::bytes(&path)? != image {
        return Err("E_NATIVE_BYTES: staged input image differs".into());
    }
    fs::write(
        dir.join("manifest.txt"),
        manifest(dir, image.len(), budget, certificate)?,
    )?;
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

pub fn verify(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_input(&source)?;
    verify_files(
        dir,
        &proof,
        input_image(&proof)?,
        Certificate::Guarded,
        budget,
    )
}
pub fn verify_opt(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_optimized_input(&source)?;
    verify_files(
        dir,
        proof.input(),
        optimized_input_image(&proof)?,
        Certificate::Optimized(proof.text()),
        budget,
    )
}
pub fn verify_rewritten(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_rewritten_input(&source)?;
    verify_files(
        dir,
        proof.input(),
        rewritten_input_image(&proof)?,
        Certificate::Rewritten(proof.text()),
        budget,
    )
}
pub fn verify_compact(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_compact_input(&source)?;
    verify_files(
        dir,
        proof.input(),
        compact::image(&proof)?,
        Certificate::Compact(proof.text()),
        budget,
    )
}
fn verify_files(
    dir: &Path,
    proof: &CheckedInput,
    expected: Vec<u8>,
    certificate: Certificate<'_>,
    budget: u64,
) -> Result<()> {
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != expected {
        return Err("E_NATIVE_BYTES: input executable differs from regenerated bytes".into());
    }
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
    if matches!(certificate, Certificate::Compact(_)) {
        let io = niyam_proof::check_compact_io(&actual)?;
        if read_source(&dir.join("io.lean"), 262_144)? != io {
            return Err("E_BUNDLE: compact I/O proof mismatch".into());
        }
    } else if dir.join("io.lean").symlink_metadata().is_ok() {
        return Err("E_BUNDLE: unexpected compact I/O proof".into());
    }
    let size = niyam_proof::check_binary_size(&actual, budget)?;
    if read_source(&dir.join("input.lean"), 262_144)? != proof.text()
        || read_source(&dir.join("size.lean"), 4096)? != size
        || read_source(&dir.join("manifest.txt"), 4096)?
            != manifest(dir, actual.len(), budget, certificate)?
    {
        return Err("E_BUNDLE: input proof, budget or manifest mismatch".into());
    }
    Ok(())
}
