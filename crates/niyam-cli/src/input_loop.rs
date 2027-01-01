//! Source-bound loop bundle. Stored hashes are records, not authentication;
//! verification independently rebuilds the proof and executable bytes.
use crate::{
    compact,
    native::{digest, read_source},
    tiny,
};
use niyam_proof::{
    CheckedCustomLoop, CheckedFrame, CheckedHeap, CheckedLoop, CheckedNativeStream,
    CheckedPairLoop, CheckedStack, CheckedWhile, Scratch,
};
use std::{
    fs,
    path::{Path, PathBuf},
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Bundle profile tag identifying manifest metadata and staging directory prefix.
///
/// Topic: input-loop bundle verification
#[derive(Clone, Copy)]
enum Profile {
    Bounded,
    Custom,
    Pair,
    While,
    WhileMachine,
    StackMachine,
    FrameMachine,
    HeapMachine,
    NativeStream,
}
impl Profile {
    /// Return `(header_version, verification_line, backend_line)` for `manifest`.
    ///
    /// Topic: input-loop bundle verification
    fn manifest_fields(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Self::Bounded => (
                "niyam-input-loop-v2",
                "abstract-bounded-loop-and-exact-regeneration",
                "compact-direct-elf-encoder-and-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::Custom => (
                "niyam-custom-loop-v2",
                "abstract-custom-invariant-loop-and-exact-regeneration",
                "compact-direct-elf-encoder-and-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::Pair => (
                "niyam-pair-loop-v2",
                "abstract-conservation-loop-and-exact-regeneration",
                "compact-direct-elf-encoder-and-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::While => (
                "niyam-while-loop-v2",
                "abstract-termination-decoded-loop-core-and-exact-regeneration",
                "compact-direct-elf-encoder-and-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::WhileMachine => (
                "niyam-while-machine-v2",
                "decoded-instruction-model-termination-and-exact-regeneration",
                "compact-direct-elf-core-model-verified-source-region-and-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::StackMachine => (
                "niyam-stack-machine-v2",
                "decoded-stack-model-memory-safety-and-exact-regeneration",
                "compact-direct-elf-stack-core-model-verified-source-region-and-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::FrameMachine => (
                "niyam-frame-machine-v2",
                "decoded-variable-frame-lease-and-memory-model-and-exact-regeneration",
                "compact-direct-elf-frame-core-model-verified-source-region-and-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::HeapMachine => (
                "niyam-heap-machine-v2",
                "decoded-heap-abi-block-ownership-model-and-exact-regeneration",
                "compact-direct-elf-heap-contract-model-source-region-kernel-decimal-adapters-decoded-block-model-abi-trusted",
            ),
            Self::NativeStream => (
                "niyam-native-stream-v2",
                "decoded-register-stream-model-and-exact-regeneration",
                "compact-direct-elf-stream-core-model-source-cpu-decimal-adapters-decoded-block-model-abi-trusted",
            ),
        }
    }

    /// Return the published bundle directory prefix for `build_files`.
    ///
    /// Topic: input-loop bundle verification
    fn stage_prefix(self) -> &'static str {
        match self {
            Self::Bounded => "input-loop-build",
            Self::Custom => "custom-loop-build",
            Self::Pair => "pair-loop-build",
            Self::While => "while-loop-build",
            Self::WhileMachine => "while-machine-build",
            Self::StackMachine => "stack-machine-build",
            Self::FrameMachine => "frame-machine-build",
            Self::HeapMachine => "heap-machine-build",
            Self::NativeStream => "stream-machine-build",
        }
    }
}

/// Format the canonical v2 bundle manifest recording profile metadata, binary
/// size budget, and SHA-256 digests for all five bundle artifacts.
///
/// Topic: input-loop bundle verification
fn manifest(dir: &Path, len: usize, budget: u64, profile: Profile) -> Result<String> {
    let (header, verification, backend) = profile.manifest_fields();
    let mut text = format!(
        "{header}\nverification={verification}\nbackend={backend}\nlean=4.19.0-6caaee842e94\ntarget=x86_64-linux\nbytes={len}\nbudget={budget}\nio=independent-decoded-parser-printer-block-model\n"
    );
    for name in [
        "program.nym",
        "loop.lean",
        "io.lean",
        "size.lean",
        "program",
    ] {
        text.push_str(&format!("{name}={}\n", digest(&dir.join(name))?));
    }
    Ok(text)
}

/// Build a portable bounded-loop compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build(proof: &CheckedLoop, budget: u64) -> Result<PathBuf> {
    build_files(
        proof.source(),
        proof.text(),
        compact::loop_image(proof)?,
        budget,
        Profile::Bounded,
    )
}

/// Build a portable custom-invariant-loop compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_custom(proof: &CheckedCustomLoop, budget: u64) -> Result<PathBuf> {
    build_files(
        proof.source(),
        proof.text(),
        compact::custom_loop_image(proof)?,
        budget,
        Profile::Custom,
    )
}

/// Build a portable pair-conservation-loop compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_pair(proof: &CheckedPairLoop, budget: u64) -> Result<PathBuf> {
    build_files(
        proof.source(),
        proof.text(),
        compact::pair_loop_image(proof)?,
        budget,
        Profile::Pair,
    )
}

/// Build a portable `while` compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_while(proof: &CheckedWhile, budget: u64) -> Result<PathBuf> {
    let (image, core) = compact::while_image(proof)?;
    let text = proof.certify_core(image.get(core).ok_or("E_WHILE_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::While)
}

/// Build a portable M8.4 `while-machine` compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_while_machine(proof: &CheckedWhile, budget: u64) -> Result<PathBuf> {
    let (image, core) = compact::while_image(proof)?;
    let text = proof.certify_machine(image.get(core).ok_or("E_WHILE_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::WhileMachine)
}

/// Build a portable M8.5 `stack-machine` compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_stack_machine(proof: &CheckedStack, budget: u64) -> Result<PathBuf> {
    let (image, core) = compact::stack_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_STACK_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::StackMachine)
}

/// Build a portable M8.6 `frame-machine` compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_frame_machine(proof: &CheckedFrame, budget: u64) -> Result<PathBuf> {
    let (image, core) = compact::frame_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_FRAME_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::FrameMachine)
}

/// Build a portable M8.7/M8.8 `heap-machine` compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_heap_machine(proof: &CheckedHeap, budget: u64) -> Result<PathBuf> {
    let (image, core) = compact::heap_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_HEAP_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::HeapMachine)
}

/// Build a portable E3 `stream-machine` compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn build_stream(proof: &CheckedNativeStream, budget: u64) -> Result<PathBuf> {
    let (image, core) = compact::stream_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_STREAM_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::NativeStream)
}
/// Write the staged executable `program`, set owner-executable permissions on
/// Unix, and verify readback bytes match `image` exactly; called by `build_files`.
///
/// Topic: input-loop bundle verification
fn stage_executable(dir: &Path, image: &[u8]) -> Result<()> {
    let executable = dir.join("program");
    fs::write(&executable, image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o700))?;
    }
    if tiny::bytes(&executable)? != image {
        return Err("E_NATIVE_BYTES: staged loop image differs".into());
    }
    Ok(())
}

/// Certify binary size and IO1 compact adapters, stage all verified bundle
/// artifacts atomically, and publish the finished bundle directory.
///
/// Topic: input-loop bundle verification
fn build_files(
    source: &str,
    text: &str,
    image: Vec<u8>,
    budget: u64,
    profile: Profile,
) -> Result<PathBuf> {
    niyam_proof::validate_direct_elf64(&image, budget)?;
    let size = niyam_proof::check_binary_size(&image, budget)?;
    let io = niyam_proof::check_compact_io(&image)?;
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".loop-stage")?;
    let dir = stage.path();
    fs::write(dir.join("program.nym"), tiny::canonical_lf(source))?;
    fs::write(dir.join("loop.lean"), text)?;
    fs::write(dir.join("io.lean"), io)?;
    fs::write(dir.join("size.lean"), size)?;
    stage_executable(dir, &image)?;
    fs::write(
        dir.join("manifest.txt"),
        manifest(dir, image.len(), budget, profile)?,
    )?;
    let stage_name = dir
        .file_name()
        .ok_or("E_IO: missing stage name")?
        .to_string_lossy();
    let dest = root.join(stage_name.replacen(".loop-stage", profile.stage_prefix(), 1));
    if dest.exists() {
        return Err("E_IO: bundle already exists".into());
    }
    fs::rename(dir, &dest)?;
    Ok(dest)
}

/// Read `program.nym` and fail closed on CRLF endings after verifying the
/// bundle manifest header version and canonical LF line endings.
///
/// Topic: input-loop bundle verification
fn read_bundle_source(dir: &Path, profile: Profile) -> Result<String> {
    let _ = tiny::check_manifest_header(dir, profile.manifest_fields().0)?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    if source.contains('\r') {
        return Err("E_BUNDLE: program.nym must use canonical LF line endings".into());
    }
    Ok(source)
}

/// Independently verify a bounded-loop compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn verify(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::Bounded)?;
    let proof = niyam_proof::check_loop(&source)?;
    verify_files(
        dir,
        proof.text(),
        compact::loop_image(&proof)?,
        budget,
        Profile::Bounded,
    )
}

/// Independently verify a custom-invariant-loop compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn verify_custom(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::Custom)?;
    let proof = niyam_proof::check_custom_loop(&source)?;
    verify_files(
        dir,
        proof.text(),
        compact::custom_loop_image(&proof)?,
        budget,
        Profile::Custom,
    )
}

/// Independently verify a pair-conservation-loop compact direct-ELF bundle.
///
/// Topic: input-loop bundle verification
pub fn verify_pair(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::Pair)?;
    let proof = niyam_proof::check_pair_loop(&source)?;
    verify_files(
        dir,
        proof.text(),
        compact::pair_loop_image(&proof)?,
        budget,
        Profile::Pair,
    )
}
/// Profile metadata passed to `verify_decoded_machine` for fail-closed bundle checks.
///
/// Topic: input-loop bundle verification
struct MachineCheckSpec {
    budget: u64,
    profile: Profile,
    bytes_err: &'static str,
    core_err: &'static str,
}

/// Shared fail-closed verification helper for decoded machine-core profiles
/// (`while`, `while-machine`, `stack-machine`, `frame-machine`, `heap-machine`,
/// and `stream-machine`): compares exact regenerated executable bytes, certifies
/// the actual core byte slice with pinned Lean, and verifies `io.lean`,
/// `loop.lean`, `size.lean`, and `manifest.txt`.
///
/// Topic: input-loop bundle verification
fn verify_decoded_machine<F>(
    dir: &Path,
    image: Vec<u8>,
    core: std::ops::Range<usize>,
    spec: MachineCheckSpec,
    certify: F,
) -> Result<()>
where
    F: FnOnce(&[u8]) -> std::result::Result<String, niyam_syntax::Diagnostic>,
{
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != image {
        return Err(spec.bytes_err.into());
    }
    let slice = actual.get(core).ok_or(spec.core_err)?;
    let text = certify(slice)?;
    verify_files(dir, &text, image, spec.budget, spec.profile)
}

/// Independently verify a `while` bundle by replaying source proof, core byte
/// decode, IO1 adapters, size budget, and manifest digests.
///
/// Topic: input-loop bundle verification
pub fn verify_while(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::While)?;
    let proof = niyam_proof::check_while(&source)?;
    let (image, core) = compact::while_image(&proof)?;
    verify_decoded_machine(
        dir,
        image,
        core,
        MachineCheckSpec {
            budget,
            profile: Profile::While,
            bytes_err: "E_NATIVE_BYTES: while executable differs from regenerated bytes",
            core_err: "E_WHILE_CORE: invalid core range",
        },
        |slice| proof.certify_core(slice),
    )
}

/// Independently verify an M8.4 `while-machine` bundle (instruction-step
/// decode, exact regenerated ELF, IO1 adapters, and manifest); reused pattern
/// for all decoded machine profiles including `verify_heap_machine`.
///
/// Topic: input-loop bundle verification
pub fn verify_while_machine(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::WhileMachine)?;
    let proof = niyam_proof::check_while(&source)?;
    let (image, core) = compact::while_image(&proof)?;
    verify_decoded_machine(
        dir,
        image,
        core,
        MachineCheckSpec {
            budget,
            profile: Profile::WhileMachine,
            bytes_err: "E_NATIVE_BYTES: while machine executable differs from regenerated bytes",
            core_err: "E_WHILE_CORE: invalid core range",
        },
        |slice| proof.certify_machine(slice),
    )
}

/// Independently verify an M8.5 `stack-machine` bundle via `verify_decoded_machine`.
///
/// Topic: input-loop bundle verification
pub fn verify_stack_machine(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::StackMachine)?;
    let proof = niyam_proof::check_stack(&source)?;
    let (image, core) = compact::stack_image(&proof)?;
    verify_decoded_machine(
        dir,
        image,
        core,
        MachineCheckSpec {
            budget,
            profile: Profile::StackMachine,
            bytes_err: "E_NATIVE_BYTES: stack machine executable differs from regenerated bytes",
            core_err: "E_STACK_CORE: invalid core range",
        },
        |slice| proof.certify(slice),
    )
}

/// Independently verify an M8.6 `frame-machine` bundle via `verify_decoded_machine`.
///
/// Topic: input-loop bundle verification
pub fn verify_frame_machine(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::FrameMachine)?;
    let proof = niyam_proof::check_frame(&source)?;
    let (image, core) = compact::frame_image(&proof)?;
    verify_decoded_machine(
        dir,
        image,
        core,
        MachineCheckSpec {
            budget,
            profile: Profile::FrameMachine,
            bytes_err: "E_NATIVE_BYTES: frame machine executable differs from regenerated bytes",
            core_err: "E_FRAME_CORE: invalid core range",
        },
        |slice| proof.certify(slice),
    )
}

/// Independently verify an M8.7/M8.8 `heap-machine` bundle: replays M2
/// ownership/cleanup (`proofs/Memory.lean`), M8.7/M8.8 heap bounds and
/// machine-core decoding (`proofs/HeapMachine.lean`), IO1 decimal adapters
/// (`proofs/NativeIO.lean`), exact regenerated ELF bytes, and manifest digests.
///
/// Topic: input-loop bundle verification
pub fn verify_heap_machine(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::HeapMachine)?;
    let proof = niyam_proof::check_heap(&source)?;
    let (image, core) = compact::heap_image(&proof)?;
    verify_decoded_machine(
        dir,
        image,
        core,
        MachineCheckSpec {
            budget,
            profile: Profile::HeapMachine,
            bytes_err: "E_NATIVE_BYTES: heap machine executable differs from regenerated bytes",
            core_err: "E_HEAP_CORE: invalid core range",
        },
        |slice| proof.certify(slice),
    )
}

/// Independently verify an E3 `stream-machine` bundle via `verify_decoded_machine`.
///
/// Topic: input-loop bundle verification
pub fn verify_stream(dir: &Path, budget: u64) -> Result<()> {
    let source = read_bundle_source(dir, Profile::NativeStream)?;
    let proof = niyam_proof::check_native_stream(&source)?;
    let (image, core) = compact::stream_image(&proof)?;
    verify_decoded_machine(
        dir,
        image,
        core,
        MachineCheckSpec {
            budget,
            profile: Profile::NativeStream,
            bytes_err: "E_NATIVE_BYTES: stream executable differs from regenerated bytes",
            core_err: "E_STREAM_CORE: invalid core range",
        },
        |slice| proof.certify(slice),
    )
}

/// Compare regenerated executable bytes, ELF64 layout invariants, IO1 adapter
/// proof, profile certificate, binary size certificate, and bundle manifest
/// against on-disk files.
///
/// Topic: input-loop bundle verification
fn verify_files(
    dir: &Path,
    text: &str,
    expected: Vec<u8>,
    budget: u64,
    profile: Profile,
) -> Result<()> {
    let recorded_manifest = tiny::check_manifest_header(dir, profile.manifest_fields().0)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != expected {
        return Err("E_NATIVE_BYTES: loop executable differs from regenerated bytes".into());
    }
    niyam_proof::validate_direct_elf64(&actual, budget)?;
    let size = niyam_proof::check_binary_size(&actual, budget)?;
    let io = niyam_proof::check_compact_io(&actual)?;
    if read_source(&dir.join("io.lean"), 262_144)? != io
        || read_source(&dir.join("loop.lean"), 524_288)? != text
        || read_source(&dir.join("size.lean"), 4096)? != size
        || recorded_manifest != manifest(dir, actual.len(), budget, profile)?
    {
        return Err("E_BUNDLE: loop proof, budget or manifest mismatch".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// Verify every `Profile` emits a unique manifest header and staging prefix.
    ///
    /// Topic: tests
    #[test]
    fn profile_metadata_headers_and_prefixes_are_unique() {
        let profiles = [
            Profile::Bounded,
            Profile::Custom,
            Profile::Pair,
            Profile::While,
            Profile::WhileMachine,
            Profile::StackMachine,
            Profile::FrameMachine,
            Profile::HeapMachine,
            Profile::NativeStream,
        ];
        let mut headers = BTreeSet::new();
        let mut prefixes = BTreeSet::new();
        for p in profiles {
            let (header, verification, backend) = p.manifest_fields();
            assert!(!verification.is_empty() && !backend.is_empty());
            assert!(headers.insert(header), "duplicate header {header}");
            assert!(prefixes.insert(p.stage_prefix()), "duplicate prefix");
        }
    }

    /// Verify `stage_executable` writes exact bytes and `manifest` records
    /// matching SHA-256 digests and metadata for all five bundle files.
    ///
    /// Topic: tests
    #[test]
    fn stage_executable_and_manifest_record_exact_digests() {
        let scratch = Scratch::create(&std::env::temp_dir(), "niyam-il-unit").unwrap();
        let dir = scratch.path();
        let image = b"\x7fELF-test-image";
        stage_executable(dir, image).unwrap();
        assert_eq!(tiny::bytes(&dir.join("program")).unwrap(), image);
        for name in ["program.nym", "loop.lean", "io.lean", "size.lean"] {
            fs::write(dir.join(name), format!("content-{name}\n")).unwrap();
        }
        let text = manifest(dir, image.len(), 512, Profile::HeapMachine).unwrap();
        assert!(text.starts_with("niyam-heap-machine-v2\n"));
        assert!(text.contains(&format!("bytes={}\n", image.len())));
        assert!(text.contains("budget=512\n"));
        for name in [
            "program.nym",
            "loop.lean",
            "io.lean",
            "size.lean",
            "program",
        ] {
            let expected = format!("{name}={}\n", digest(&dir.join(name)).unwrap());
            assert!(text.contains(&expected), "missing {expected}");
        }
    }

    /// Verify `verify_decoded_machine` fails closed on mismatched executable
    /// bytes, invalid core ranges, and rejected core certification.
    ///
    /// Topic: tests
    #[test]
    fn verify_decoded_machine_rejects_bytes_range_and_cert_errors() {
        let scratch = Scratch::create(&std::env::temp_dir(), "niyam-il-verify").unwrap();
        let dir = scratch.path();
        let image = vec![1u8, 2, 3, 4, 5, 6];
        stage_executable(dir, &image).unwrap();
        let spec = MachineCheckSpec {
            budget: 512,
            profile: Profile::HeapMachine,
            bytes_err: "E_NATIVE_BYTES: mismatch",
            core_err: "E_HEAP_CORE: bad range",
        };
        let err_bytes = verify_decoded_machine(
            dir,
            vec![9u8, 2, 3, 4, 5, 6],
            1..4,
            MachineCheckSpec { ..spec },
            |_| Ok(String::new()),
        )
        .unwrap_err()
        .to_string();
        assert_eq!(err_bytes, "E_NATIVE_BYTES: mismatch");
        let err_range = verify_decoded_machine(
            dir,
            image.clone(),
            2..99,
            MachineCheckSpec { ..spec },
            |_| Ok(String::new()),
        )
        .unwrap_err()
        .to_string();
        assert_eq!(err_range, "E_HEAP_CORE: bad range");
        let mut observed = Vec::new();
        let err_cert = verify_decoded_machine(dir, image, 1..4, spec, |slice| {
            observed.extend_from_slice(slice);
            Err(niyam_syntax::Diagnostic::new(
                "E_PROOF_REJECTED",
                niyam_syntax::Span { start: 0, end: 0 },
                "synthetic reject",
            ))
        })
        .unwrap_err()
        .to_string();
        assert_eq!(observed, vec![2, 3, 4]);
        assert!(err_cert.contains("E_PROOF_REJECTED"));
    }
}
