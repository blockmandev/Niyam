//! Experimental Linux x86-64 direct ELF emitter for proved closed results.
//! No assembler, linker, libc or Rust runtime in the emitted executable.
//! Instruction encoding and OS ABI remain trusted, not formally verified.
use crate::native::{digest, read_source, regular_file};
use niyam_eval::Value;
use niyam_proof::{CheckedProof, Scratch};
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
};

/// Convenience boxed error result for direct-ELF tiny bundle helpers.
///
/// Topic: direct ELF bundle verification
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
/// Fixed ELF64 file header byte size.
///
/// Topic: direct ELF bundle verification
const HEADER: u64 = 64;
/// Fixed ELF64 program header entry byte size.
///
/// Topic: direct ELF bundle verification
const PHDR: u64 = 56;
/// Fixed ELF64 entry point immediately following the file header and two PHDRs.
///
/// Topic: direct ELF bundle verification
pub(crate) const ENTRY: u64 = HEADER + 2 * PHDR;
/// Maximum permitted tiny direct-ELF64 executable byte size.
///
/// Topic: direct ELF bundle verification
const MAX_BINARY: u64 = 512;
/// Bundle files whose SHA-256 digests are recorded in `manifest.txt`.
///
/// Topic: direct ELF bundle verification
const FILES: [&str; 4] = ["program.nym", "proof.lean", "size.lean", "program"];

/// Emit a position-independent Linux x86-64 `ET_DYN` ELF64 image printing one
/// verified closed `Value` and exiting `0` iff all bytes were written; called
/// by `build`, `verify`, and unit tests.
///
/// Topic: direct ELF bundle verification
fn image(value: Value) -> Vec<u8> {
    let payload = format!("{value}\n");
    // write(1, message, payload.len()); exit(0 iff exactly that many bytes written).
    let mut code = vec![
        0xb8, 1, 0, 0, 0, // mov eax, 1 (write)
        0xbf, 1, 0, 0, 0, // mov edi, 1 (stdout)
        0x48, 0x8d, 0x35, 0, 0, 0, 0, // lea rsi, [rip + displacement]
        0xba, 0, 0, 0, 0, // mov edx, payload length
        0x0f, 0x05, // syscall
        0x48, 0x83, 0xf8, 0, // cmp rax, payload length
        0x40, 0x0f, 0x95, 0xc7, // setne dil
        0x40, 0x0f, 0xb6, 0xff, // movzx edi, dil
        0xb8, 60, 0, 0, 0, // mov eax, 60 (exit)
        0x0f, 0x05, // syscall
    ];
    let distance = (code.len() - 17) as u32;
    code[13..17].copy_from_slice(&distance.to_le_bytes());
    code[18..22].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    code[27] = payload.len() as u8; // U64 decimal + newline <= 21 bytes
    code.extend(payload.bytes());
    elf(&code)
}

/// Wrap raw position-independent x86-64 machine code in a minimal `ET_DYN`
/// ELF64 image with one RX `PT_LOAD` and one RW `PT_GNU_STACK` header; called
/// across `niyam-cli` direct-ELF emitters (`tiny`, `ai`, `compact`, etc.).
///
/// Topic: direct ELF bundle verification
pub(crate) fn elf(code: &[u8]) -> Vec<u8> {
    let size = ENTRY + code.len() as u64;

    let mut out = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    macro_rules! le {
        ($n:expr) => {
            out.extend_from_slice(&$n.to_le_bytes())
        };
    }
    le!(3u16); // ET_DYN
    le!(62u16); // EM_X86_64
    le!(1u32);
    le!(ENTRY);
    le!(HEADER);
    le!(0u64); // no section table
    le!(0u32);
    le!(HEADER as u16);
    le!(PHDR as u16);
    le!(2u16);
    le!(0u16);
    le!(0u16);
    le!(0u16);
    // Single RX load, includes ELF header, code and immutable payload.
    le!(1u32);
    le!(5u32);
    le!(0u64);
    le!(0u64);
    le!(0u64);
    le!(size);
    le!(size);
    le!(4096u64);
    // PT_GNU_STACK: RW, not executable.
    le!(0x6474e551u32);
    le!(6u32);
    for _ in 0..5 {
        le!(0u64);
    }
    le!(16u64);
    out.extend_from_slice(code);
    out
}

/// Parse an unsigned decimal byte budget CLI argument; called by `commands`.
///
/// Topic: direct ELF bundle verification
pub fn budget(arg: &std::ffi::OsStr) -> Result<u64> {
    let s = arg
        .to_str()
        .ok_or("E_BINARY_BUDGET: expected a decimal byte limit")?;
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
        return Err("E_BINARY_BUDGET: expected a decimal byte limit".into());
    }
    s.parse()
        .map_err(|_| "E_BINARY_BUDGET: invalid U64 limit".into())
}

/// Normalize CRLF and bare CR line endings to canonical LF so direct-ELF bundle
/// source files (`program.nym`) and manifests reproduce identical bytes across
/// Windows, macOS, and Linux hosts.
///
/// Topic: direct ELF bundle verification
pub(crate) fn canonical_lf(text: &str) -> String {
    if !text.contains('\r') {
        return text.to_owned();
    }
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// Read `manifest.txt` and fail closed with `E_MANIFEST` if line endings are
/// not canonical LF or the leading bundle version line does not match
/// `expected_version`.
///
/// Topic: direct ELF bundle verification
pub(crate) fn check_manifest_header(dir: &Path, expected_version: &str) -> Result<String> {
    let text = read_source(&dir.join("manifest.txt"), 4096)
        .map_err(|_| "E_MANIFEST: missing or unreadable bundle manifest")?;
    if text.contains('\r') || !text.ends_with('\n') {
        return Err("E_MANIFEST: manifest must use canonical LF line endings".into());
    }
    let version = text.lines().next().unwrap_or("");
    if version != expected_version {
        return Err(format!(
            "E_MANIFEST: unsupported bundle version '{version}' (expected {expected_version})"
        )
        .into());
    }
    Ok(text)
}

/// Read a regular tiny ELF64 binary bounded by `MAX_BINARY`; called by `build`
/// and `verify`.
///
/// Topic: direct ELF bundle verification
pub(crate) fn bytes(path: &Path) -> Result<Vec<u8>> {
    regular_file(path, MAX_BINARY)?;
    let mut data = Vec::new();
    fs::File::open(path)?
        .take(MAX_BINARY + 1)
        .read_to_end(&mut data)?;
    if data.len() as u64 > MAX_BINARY {
        return Err("E_BINARY_LIMIT: executable exceeds certificate limit".into());
    }
    Ok(data)
}

/// Render the canonical LF `niyam-tiny-v1` manifest with SHA-256 digests for
/// `FILES`; called by `build` and `verify`.
///
/// Topic: direct ELF bundle verification
fn manifest(dir: &Path, length: usize, budget: u64) -> Result<String> {
    let mut s = format!(
        "niyam-tiny-v1\nverification=source-model-and-exact-byte-count\nbackend=direct-elf-constant-result-trusted\nlean=4.19.0-6caaee842e94\ntarget=x86_64-linux\nbytes={length}\nbudget={budget}\n"
    );
    for file in FILES {
        s.push_str(&format!("{file}={}\n", digest(&dir.join(file))?));
    }
    Ok(s)
}

/// Build a portable direct-ELF64 constant-result bundle, enforcing independent
/// ELF64 header/segment/non-WX/budget invariants, Lean binary-size proof, and
/// canonical LF serialization across all host platforms.
///
/// Topic: direct ELF bundle verification
pub fn build(proof: &CheckedProof, budget: u64) -> Result<PathBuf> {
    let image = image(proof.value());
    niyam_proof::validate_direct_elf64(&image, budget)?;
    let size_proof = niyam_proof::check_binary_size(&image, budget)?;
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".tiny-stage")?;
    let dir = stage.path();
    fs::write(dir.join("program.nym"), canonical_lf(proof.source()))?;
    fs::write(dir.join("proof.lean"), proof.text())?;
    fs::write(dir.join("size.lean"), size_proof)?;
    let path = dir.join("program");
    fs::write(&path, &image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
    }
    if bytes(&path)? != image {
        return Err("E_BINARY: staged bytes differ".into());
    }
    fs::write(
        dir.join("manifest.txt"),
        manifest(dir, image.len(), budget)?,
    )?;
    let name = dir
        .file_name()
        .ok_or("E_IO: missing stage name")?
        .to_string_lossy();
    let dest = root.join(name.replacen(".tiny-stage", "tiny-build", 1));
    if dest.exists() {
        return Err("E_IO: bundle already exists".into());
    }
    fs::rename(dir, &dest)?;
    Ok(dest)
}

/// Independently verify a direct-ELF64 tiny bundle fail-closed across all host
/// platforms: check manifest version/LF header, source proof replay, ELF64
/// layout invariants, exact regenerated bytes, size certificate, and digests.
///
/// Topic: direct ELF bundle verification
pub fn verify(dir: &Path, budget: u64) -> Result<()> {
    let recorded_manifest = check_manifest_header(dir, "niyam-tiny-v1")?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    if source.contains('\r') {
        return Err("E_BUNDLE: program.nym must use canonical LF line endings".into());
    }
    let proof = niyam_proof::check_source(&source)?;
    let expected = image(proof.value());
    let actual = bytes(&dir.join("program"))?;
    if expected != actual {
        return Err("E_BINARY: executable differs from regenerated bytes".into());
    }
    niyam_proof::validate_direct_elf64(&actual, budget)?;
    let size = niyam_proof::check_binary_size(&actual, budget)?;
    if read_source(&dir.join("proof.lean"), 262_144)? != proof.text()
        || read_source(&dir.join("size.lean"), 4096)? != size
        || recorded_manifest != manifest(dir, actual.len(), budget)?
    {
        return Err("E_BUNDLE: tiny proof, budget or manifest mismatch".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Verify exact byte length, ELF64 headers, W^X segment flags, and embedded
    /// payloads for representative `U64` and `Bool` values.
    ///
    /// Topic: tests
    #[test]
    fn exact_image_layout_and_payload() {
        let a = image(Value::U64(42));
        assert_eq!(a.len(), 222);
        assert_eq!(&a[..4], b"\x7fELF");
        assert_eq!(&a[16..18], &3u16.to_le_bytes());
        assert_eq!(&a[68..72], &5u32.to_le_bytes());
        assert_eq!(&a[124..128], &6u32.to_le_bytes());
        assert_eq!(&a[96..104], &(a.len() as u64).to_le_bytes());
        assert!(a.ends_with(b"42\n"));
        assert_eq!(a, image(Value::U64(42)));
        assert_eq!(image(Value::U64(u64::MAX)).len(), 240);
        assert!(image(Value::Bool(false)).ends_with(b"false\n"));
    }
    /// Verify `budget` rejects empty, signed, suffixed, and overflowing inputs.
    ///
    /// Topic: tests
    #[test]
    fn invalid_budgets() {
        for invalid in ["", "-1", "+1", "1kb", "18446744073709551616"] {
            assert!(budget(std::ffi::OsStr::new(invalid)).is_err());
        }
    }

    /// Verify direct-ELF images satisfy `validate_direct_elf64`, `canonical_lf`
    /// strips CR/CRLF deterministically, and `check_manifest_header` rejects
    /// CRLF, missing trailing LF, and stale bundle versions with `E_MANIFEST`.
    ///
    /// Topic: tests
    #[test]
    fn elf64_invariants_canonical_lf_and_manifest_header_checks() {
        let img = image(Value::U64(42));
        let layout = niyam_proof::validate_direct_elf64(&img, 222).unwrap();
        assert_eq!(layout.file_size, 222);
        assert_eq!(layout.entry, ENTRY);
        assert_eq!(
            niyam_proof::validate_direct_elf64(&img, 221)
                .unwrap_err()
                .code,
            "E_BINARY_BUDGET"
        );
        assert_eq!(canonical_lf("a\r\nb\rc\n"), "a\nb\nc\n");

        let scratch = Scratch::create(&std::env::temp_dir(), "niyam-tiny-hdr").unwrap();
        let dir = scratch.path();
        fs::write(dir.join("manifest.txt"), "niyam-tiny-v1\nbytes=222\n").unwrap();
        assert!(check_manifest_header(dir, "niyam-tiny-v1").is_ok());
        assert!(
            check_manifest_header(dir, "niyam-tiny-v2")
                .unwrap_err()
                .to_string()
                .contains("E_MANIFEST")
        );
        fs::write(dir.join("manifest.txt"), "niyam-tiny-v1\r\nbytes=222\r\n").unwrap();
        assert!(
            check_manifest_header(dir, "niyam-tiny-v1")
                .unwrap_err()
                .to_string()
                .contains("E_MANIFEST")
        );
    }
}
