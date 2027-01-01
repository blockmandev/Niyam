//! AI1: restricted source kernel, exact native ELF rebuild, safe Rust reference.
//! Experimental mathematical model only; emitted CPU/I/O semantics trusted.
use crate::{native, tiny};
use niyam_proof::Scratch;
use std::{
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
};
/// Convenience boxed error result for AI1 kernel build, verify, and reference routines.
///
/// Topic: direct ELF bundle verification
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
/// Embedded hex-encoded x86-64 machine-code template compiled from `ai/ternary.S`.
///
/// Topic: direct ELF bundle verification
const TEMPLATE: &str = include_str!("ai/ternary.hex");
/// Maximum allowed AI1 direct-ELF64 executable image size in bytes.
///
/// Topic: direct ELF bundle verification
const MAX_IMAGE: u64 = 2048;
/// Maximum allowed AI1 Lean certificate byte length when reading `proof.lean`.
///
/// Topic: direct ELF bundle verification
const MAX_PROOF: u64 = 65536;

/// Validated AI1 ternary matrix-vector kernel shape and dispatch parameters.
///
/// Topic: AI1 ternary kernel execution
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Plan {
    rows: u32,
    cols: u32,
    repeats: u32,
    mode: u32,
}

impl Plan {
    /// Parse and validate the dedicated `kernel ternary_matvec ROWS COLS REPEATS MODE`
    /// grammar; called by `build`, `verify`, `run_reference`, and unit tests.
    ///
    /// Topic: AI1 ternary kernel execution
    fn parse(source: &str) -> Result<Self> {
        // Dedicated opt-in kernel grammar, not ordinary scalar .nym grammar.
        let tokens: Vec<_> = source.split_whitespace().collect();
        let ["kernel", "ternary_matvec", rows, cols, repeats, mode] = tokens.as_slice() else {
            return Err(
                "E_AI_SYNTAX: kernel ternary_matvec ROWS COLS REPEATS scalar|avx2|auto".into(),
            );
        };
        let number = |s: &str| -> Result<u32> {
            if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                return Err("E_AI_SYNTAX: expected unsigned decimal literal".into());
            }
            Ok(s.parse()?)
        };
        let p = Self {
            rows: number(rows)?,
            cols: number(cols)?,
            repeats: number(repeats)?,
            mode: match *mode {
                "scalar" => 0,
                "avx2" => 1,
                "auto" => 2,
                _ => return Err("E_AI_MODE: expected scalar, avx2 or auto".into()),
            },
        };
        if !(1..=8192).contains(&p.rows)
            || !(128..=8192).contains(&p.cols)
            || !p.cols.is_multiple_of(128)
            || !(1..=128).contains(&p.repeats)
        {
            return Err(
                "E_AI_SHAPE: rows 1..8192, columns 128..8192 multiple of 128, repeats 1..128"
                    .into(),
            );
        }
        Ok(p)
    }
    /// Return total packed 2-bit ternary weight bytes (`rows * cols / 4`).
    ///
    /// Topic: AI1 ternary kernel execution
    fn packed(self) -> u32 {
        self.rows * self.cols / 4
    }
    /// Return total input byte length (signed `i8` activations plus packed weights).
    ///
    /// Topic: AI1 ternary kernel execution
    fn input(self) -> u32 {
        self.cols + self.packed()
    }
    /// Return total output byte length (`rows * 4` little-endian `i32` dot products).
    ///
    /// Topic: AI1 ternary kernel execution
    fn output(self) -> u32 {
        self.rows * 4
    }
    /// Encode the nine bounded `u32` metadata words patched into the AI1 ELF template.
    ///
    /// Topic: direct ELF bundle verification
    fn metadata(self) -> [u32; 9] {
        [
            self.mode,
            self.rows,
            self.cols,
            self.cols / 128,
            self.repeats,
            self.packed(),
            self.input(),
            self.output(),
            self.input() + self.output(),
        ]
    }
    /// Run pinned Lean 4.19.0 shape-and-layout verification for this plan via
    /// `niyam_proof::check_ternary_shape`; called by `build` and `verify`.
    ///
    /// Topic: direct ELF bundle verification
    fn proof(self) -> Result<String> {
        Ok(niyam_proof::check_ternary_shape(
            self.rows,
            self.cols,
            self.repeats,
            self.mode,
        )?)
    }
    /// Regenerate the deterministic direct-ELF64 x86-64 binary image from
    /// `TEMPLATE` and patched metadata; called by `build` and `verify`.
    ///
    /// Topic: direct ELF bundle verification
    fn image(self) -> Result<Vec<u8>> {
        let mut code = Vec::new();
        for line in TEMPLATE.lines() {
            if line.len() % 2 != 0 || !line.is_ascii() {
                return Err("E_AI_TEMPLATE: invalid hex".into());
            }
            for i in (0..line.len()).step_by(2) {
                code.push(u8::from_str_radix(&line[i..i + 2], 16)?);
            }
        }
        let len = code
            .len()
            .checked_sub(36)
            .ok_or("E_AI_TEMPLATE: missing metadata")?;
        if code[len..] != [0; 36] {
            return Err("E_AI_TEMPLATE: metadata not zero".into());
        }
        code.truncate(len);
        for n in self.metadata() {
            code.extend_from_slice(&n.to_le_bytes());
        }
        Ok(tiny::elf(&code))
    }
}
/// Render the canonical LF `niyam-ai1-v1` bundle manifest with SHA-256 digests
/// of `program.nym`, `proof.lean`, and `program`; called by `build` and `verify`.
///
/// Topic: direct ELF bundle verification
fn manifest(dir: &Path, p: Plan, bytes: usize, budget: u64) -> Result<String> {
    let mut m = format!(
        "niyam-ai1-v1\nverification=abstract-int-model-standard-lean-axioms-and-exact-elf-regeneration\nrows={}\ncols={}\nrepeats={}\nmode={}\nbytes={bytes}\nbudget={budget}\n",
        p.rows, p.cols, p.repeats, p.mode
    );
    for f in ["program.nym", "proof.lean", "program"] {
        m.push_str(&format!("{f}={}\n", native::digest(&dir.join(f))?));
    }
    Ok(m)
}
/// Enforce both the caller byte budget and `MAX_IMAGE` cap before emitting or
/// accepting an AI1 ELF64 image; called by `build` and `verify`.
///
/// Topic: direct ELF bundle verification
fn budget_check(image: &[u8], budget: u64) -> Result<()> {
    if image.len() as u64 > budget || image.len() as u64 > MAX_IMAGE {
        return Err("E_AI_BUDGET: native image exceeds budget or AI1 image cap".into());
    }
    Ok(())
}
/// Build a portable AI1 direct-ELF64 ternary kernel bundle across all host
/// platforms, enforcing budget, ELF64 structural invariants, pinned Lean proof
/// replay, and canonical LF serialization; called by `commands::dispatch_ai`.
///
/// Topic: direct ELF bundle verification
pub fn build(path: &Path, budget: u64) -> Result<PathBuf> {
    let source = tiny::canonical_lf(&native::read_source(path, 65536)?);
    let p = Plan::parse(&source)?;
    let image = p.image()?;
    budget_check(&image, budget)?;
    niyam_proof::validate_direct_elf64(&image, budget)?;
    let proof = p.proof()?;
    let root = Path::new("target/niyam");
    fs::create_dir_all(root)?;
    let stage = Scratch::create(root, ".ai-stage")?;
    let dir = stage.path();
    fs::write(dir.join("program.nym"), source)?;
    fs::write(dir.join("proof.lean"), proof)?;
    let executable = dir.join("program");
    fs::write(&executable, &image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o700))?;
    }
    fs::write(
        dir.join("manifest.txt"),
        manifest(dir, p, image.len(), budget)?,
    )?;
    let dest = root.join(
        dir.file_name()
            .ok_or("E_AI_IO: stage name")?
            .to_string_lossy()
            .replacen(".ai-stage", "ai-build", 1),
    );
    if dest.exists() {
        return Err("E_AI_IO: bundle exists".into());
    }
    fs::rename(dir, &dest)?;
    Ok(dest)
}

/// Independently verify an AI1 direct-ELF64 bundle fail-closed across all host
/// platforms: check `niyam-ai1-v1` manifest header/LF, canonical `program.nym`,
/// exact regenerated ELF64 bytes and invariants, pinned Lean proof replay, and
/// manifest SHA-256 digests; called by `commands::dispatch_ai`.
///
/// Topic: direct ELF bundle verification
pub fn verify(dir: &Path, budget: u64) -> Result<()> {
    let recorded_manifest = tiny::check_manifest_header(dir, "niyam-ai1-v1")?;
    let source = native::read_source(&dir.join("program.nym"), 65536)?;
    if source.contains('\r') {
        return Err("E_AI_BUNDLE: program.nym must use canonical LF line endings".into());
    }
    let p = Plan::parse(&source)?;
    let image = p.image()?;
    budget_check(&image, budget)?;
    let executable = dir.join("program");
    native::regular_file(&executable, MAX_IMAGE)?;
    let mut actual = Vec::new();
    fs::File::open(&executable)?
        .take(MAX_IMAGE + 1)
        .read_to_end(&mut actual)?;
    if actual != image {
        return Err("E_AI_BYTES: executable differs from regenerated bytes".into());
    }
    niyam_proof::validate_direct_elf64(&actual, budget)?;
    if native::read_source(&dir.join("proof.lean"), MAX_PROOF)? != p.proof()?
        || recorded_manifest != manifest(dir, p, image.len(), budget)?
    {
        return Err("E_AI_BUNDLE: proof or manifest mismatch".into());
    }
    Ok(())
}

/// Validate exact input length and reject reserved 2-bit ternary weight code `3`
/// before computing any dot product; called by `run_reference` and tests.
///
/// Topic: AI1 ternary kernel execution
fn validate(p: Plan, data: &[u8]) -> Result<()> {
    if data.len() != p.input() as usize {
        return Err("E_AI_INPUT: incorrect byte length".into());
    }
    if data[p.cols as usize..]
        .iter()
        .any(|b| b & (b >> 1) & 0x55 != 0)
    {
        return Err("E_AI_INPUT: reserved ternary code 3".into());
    }
    Ok(())
}
/// Independent safe Rust packed ternary matvec reference over exact packed input
/// bytes (no unpacked matrix); called by `run_reference` and tests.
///
/// Topic: AI1 ternary kernel execution
fn reference(p: Plan, data: &[u8]) -> Vec<i32> {
    let (a, w) = data.split_at(p.cols as usize);
    let mut out = vec![0; p.rows as usize];
    for (row, y) in w.chunks_exact(p.cols as usize / 4).zip(&mut out) {
        let mut sum = 0;
        for (tile, acts) in row
            .as_chunks::<32>()
            .0
            .iter()
            .zip(a.as_chunks::<128>().0.iter())
        {
            for (j, b) in tile.iter().copied().enumerate() {
                for plane in 0..4 {
                    let c = i32::from((b >> (2 * plane)) & 3) - 1;
                    sum += c * i32::from(acts[32 * plane + j] as i8);
                }
            }
        }
        *y = sum;
    }
    out
}
/// Execute the safe Rust AI1 ternary reference kernel from stdin to stdout;
/// called by `commands::dispatch_ai`.
///
/// Topic: AI1 ternary kernel execution
pub fn run_reference(path: &Path) -> Result<()> {
    let p = Plan::parse(&native::read_source(path, 65536)?)?;
    let mut data = Vec::new();
    io::stdin()
        .lock()
        .take(u64::from(p.input()) + 1)
        .read_to_end(&mut data)?;
    validate(p, &data)?;
    let mut out = Vec::new();
    for _ in 0..p.repeats {
        out = std::hint::black_box(reference(p, std::hint::black_box(&data)));
    }
    let mut stdout = io::stdout().lock();
    for y in out {
        stdout.write_all(&y.to_le_bytes())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Verify AI1 plan parsing rejections, worst-case `-128` activation matvec
    /// output, reserved ternary code `3` rejection, and truncated input rejection.
    ///
    /// Topic: tests
    #[test]
    fn plan_and_reference_bounds() {
        for s in [
            "kernel ternary_matvec 0 128 1 scalar",
            "kernel ternary_matvec 1 127 1 auto",
            "kernel ternary_matvec 1 128 129 auto",
            "kernel ternary_matvec 8193 128 1 auto",
            "kernel ternary_matvec 1 128 1 bogus",
            "kernel ternary_matvec 1 128 1 scalar extra",
        ] {
            assert!(Plan::parse(s).is_err(), "{s}");
        }
        let p = Plan::parse("kernel ternary_matvec 1 8192 1 auto").unwrap();
        let mut data = vec![128; p.cols as usize];
        data.extend(vec![0; p.packed() as usize]);
        validate(p, &data).unwrap();
        assert_eq!(reference(p, &data), [1048576]);
        data[p.cols as usize] = 3;
        assert!(validate(p, &data).is_err());
        assert!(validate(p, &data[..data.len() - 1]).is_err());
    }
    /// Differential check executing emitted scalar, AVX2, and auto AI1 ELF
    /// binaries against `reference` on Linux x86-64 hosts.
    ///
    /// Topic: tests
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_scalar_avx2_auto_differential() {
        use crate::test_native::{execute, install};
        use std::process::{Command, Stdio};
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-ai-test").unwrap();
        let exe = temp.path().join("program");
        let input = temp.path().join("input");
        let mut seed = 97u32;
        let mut next = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 16) as u8
        };
        for (rows, cols) in [(1, 128), (3, 256), (17, 384), (2, 8192)] {
            let mut p = Plan {
                rows,
                cols,
                repeats: 3,
                mode: 0,
            };
            let mut data: Vec<u8> = (0..cols).map(|_| next()).collect();
            data[0] = 128;
            data[1] = 127;
            data.extend(
                (0..p.packed()).map(|_| (0..4).fold(0, |b, i| b | ((next() % 3) << (2 * i)))),
            );
            let want: Vec<u8> = reference(p, &data)
                .iter()
                .flat_map(|x| x.to_le_bytes())
                .collect();
            for mode in [0, 1, 2] {
                if mode == 1 && !std::arch::is_x86_feature_detected!("avx2") {
                    continue;
                }
                p.mode = mode;
                install(&exe, &p.image().unwrap());
                fs::write(&input, &data).unwrap();
                let result =
                    execute(Command::new(&exe).stdin(Stdio::from(fs::File::open(&input).unwrap())));
                assert!(result.status.success());
                assert_eq!(result.stdout, want, "{p:?}");
                for invalid in [
                    &data[..data.len() - 1],
                    &[data.as_slice(), &[0]].concat(),
                    &{
                        let mut bad = data.clone();
                        bad[cols as usize] |= 3;
                        bad
                    },
                ] {
                    fs::write(&input, invalid).unwrap();
                    let result = execute(
                        Command::new(&exe).stdin(Stdio::from(fs::File::open(&input).unwrap())),
                    );
                    assert_eq!(result.status.code(), Some(2));
                    assert!(result.stdout.is_empty());
                }
            }
        }
    }
}
