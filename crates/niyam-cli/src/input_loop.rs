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
fn manifest(dir: &Path, len: usize, budget: u64, profile: Profile) -> Result<String> {
    let mut text = format!(
        "niyam-input-loop-v1\nverification=abstract-bounded-loop-and-exact-regeneration\nbackend=compact-direct-elf-encoder-and-adapters-trusted\nlean=4.19.0-6caaee842e94\ntarget=x86_64-linux\nbytes={len}\nbudget={budget}\n"
    );
    if matches!(profile, Profile::Custom) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-custom-loop-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "abstract-custom-invariant-loop-and-exact-regeneration",
            );
    }
    if matches!(profile, Profile::Pair) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-pair-loop-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "abstract-conservation-loop-and-exact-regeneration",
            );
    }
    if matches!(profile, Profile::While) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-while-loop-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "abstract-termination-decoded-loop-core-and-exact-regeneration",
            );
    }
    if matches!(profile, Profile::WhileMachine) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-while-machine-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "decoded-instruction-model-termination-and-exact-regeneration",
            )
            .replace(
                "compact-direct-elf-encoder-and-adapters-trusted",
                "compact-direct-elf-core-model-verified-source-region-and-adapters-trusted",
            );
    }
    if matches!(profile, Profile::StackMachine) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-stack-machine-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "decoded-stack-model-memory-safety-and-exact-regeneration",
            )
            .replace(
                "compact-direct-elf-encoder-and-adapters-trusted",
                "compact-direct-elf-stack-core-model-verified-source-region-and-adapters-trusted",
            );
    }
    if matches!(profile, Profile::FrameMachine) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-frame-machine-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "decoded-variable-frame-lease-and-memory-model-and-exact-regeneration",
            )
            .replace(
                "compact-direct-elf-encoder-and-adapters-trusted",
                "compact-direct-elf-frame-core-model-verified-source-region-and-adapters-trusted",
            );
    }
    if matches!(profile, Profile::HeapMachine) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-heap-machine-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "decoded-heap-abi-block-ownership-model-and-exact-regeneration",
            )
            .replace(
                "compact-direct-elf-encoder-and-adapters-trusted",
                "compact-direct-elf-heap-contract-model-source-region-kernel-adapters-trusted",
            );
    }
    if matches!(profile, Profile::NativeStream) {
        text = text
            .replace("niyam-input-loop-v1", "niyam-native-stream-v1")
            .replace(
                "abstract-bounded-loop-and-exact-regeneration",
                "decoded-register-stream-model-and-exact-regeneration",
            )
            .replace(
                "compact-direct-elf-encoder-and-adapters-trusted",
                "compact-direct-elf-stream-core-model-source-cpu-adapters-trusted",
            );
    }
    // v2 adds an independent proof of the common adapters. Older bundles
    // omit io.lean and must be rebuilt rather than silently downgraded.
    text = text.replace("-v1\n", "-v2\n").replace(
        "adapters-trusted",
        "decimal-adapters-decoded-block-model-abi-trusted",
    );
    text.push_str("io=independent-decoded-parser-printer-block-model\n");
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

pub fn build(proof: &CheckedLoop, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    build_files(
        proof.source(),
        proof.text(),
        compact::loop_image(proof)?,
        budget,
        Profile::Bounded,
    )
}
pub fn build_custom(proof: &CheckedCustomLoop, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    build_files(
        proof.source(),
        proof.text(),
        compact::custom_loop_image(proof)?,
        budget,
        Profile::Custom,
    )
}
pub fn build_pair(proof: &CheckedPairLoop, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    build_files(
        proof.source(),
        proof.text(),
        compact::pair_loop_image(proof)?,
        budget,
        Profile::Pair,
    )
}
pub fn build_while(proof: &CheckedWhile, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    let (image, core) = compact::while_image(proof)?;
    let text = proof.certify_core(image.get(core).ok_or("E_WHILE_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::While)
}
pub fn build_while_machine(proof: &CheckedWhile, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    let (image, core) = compact::while_image(proof)?;
    let text = proof.certify_machine(image.get(core).ok_or("E_WHILE_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::WhileMachine)
}
pub fn build_stack_machine(proof: &CheckedStack, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    let (image, core) = compact::stack_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_STACK_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::StackMachine)
}
pub fn build_frame_machine(proof: &CheckedFrame, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    let (image, core) = compact::frame_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_FRAME_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::FrameMachine)
}
pub fn build_heap_machine(proof: &CheckedHeap, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    let (image, core) = compact::heap_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_HEAP_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::HeapMachine)
}
pub fn build_stream(proof: &CheckedNativeStream, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    let (image, core) = compact::stream_image(proof)?;
    let text = proof.certify(image.get(core).ok_or("E_STREAM_CORE: invalid core range")?)?;
    build_files(proof.source(), &text, image, budget, Profile::NativeStream)
}
fn build_files(
    source: &str,
    text: &str,
    image: Vec<u8>,
    budget: u64,
    profile: Profile,
) -> Result<PathBuf> {
    let size = niyam_proof::check_binary_size(&image, budget)?;
    let io = niyam_proof::check_compact_io(&image)?;
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".loop-stage")?;
    let dir = stage.path();
    fs::write(dir.join("program.nym"), source)?;
    fs::write(dir.join("loop.lean"), text)?;
    fs::write(dir.join("io.lean"), io)?;
    fs::write(dir.join("size.lean"), size)?;
    let executable = dir.join("program");
    fs::write(&executable, &image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o700))?;
    }
    if tiny::bytes(&executable)? != image {
        return Err("E_NATIVE_BYTES: staged loop image differs".into());
    }
    fs::write(
        dir.join("manifest.txt"),
        manifest(dir, image.len(), budget, profile)?,
    )?;
    let dest = root.join(
        dir.file_name()
            .ok_or("E_IO: missing stage name")?
            .to_string_lossy()
            .replacen(
                ".loop-stage",
                match profile {
                    Profile::Bounded => "input-loop-build",
                    Profile::Custom => "custom-loop-build",
                    Profile::Pair => "pair-loop-build",
                    Profile::While => "while-loop-build",
                    Profile::WhileMachine => "while-machine-build",
                    Profile::StackMachine => "stack-machine-build",
                    Profile::FrameMachine => "frame-machine-build",
                    Profile::HeapMachine => "heap-machine-build",
                    Profile::NativeStream => "stream-machine-build",
                },
                1,
            ),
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
    let proof = niyam_proof::check_loop(&source)?;
    verify_files(
        dir,
        proof.text(),
        compact::loop_image(&proof)?,
        budget,
        Profile::Bounded,
    )
}
pub fn verify_custom(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_custom_loop(&source)?;
    verify_files(
        dir,
        proof.text(),
        compact::custom_loop_image(&proof)?,
        budget,
        Profile::Custom,
    )
}
pub fn verify_pair(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_pair_loop(&source)?;
    verify_files(
        dir,
        proof.text(),
        compact::pair_loop_image(&proof)?,
        budget,
        Profile::Pair,
    )
}
pub fn verify_while(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_while(&source)?;
    let (image, core) = compact::while_image(&proof)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != image {
        return Err("E_NATIVE_BYTES: while executable differs from regenerated bytes".into());
    }
    let text = proof.certify_core(actual.get(core).ok_or("E_WHILE_CORE: invalid core range")?)?;
    verify_files(dir, &text, image, budget, Profile::While)
}
pub fn verify_while_machine(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_while(&source)?;
    let (image, core) = compact::while_image(&proof)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != image {
        return Err(
            "E_NATIVE_BYTES: while machine executable differs from regenerated bytes".into(),
        );
    }
    let text =
        proof.certify_machine(actual.get(core).ok_or("E_WHILE_CORE: invalid core range")?)?;
    verify_files(dir, &text, image, budget, Profile::WhileMachine)
}
pub fn verify_stack_machine(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_stack(&source)?;
    let (image, core) = compact::stack_image(&proof)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != image {
        return Err(
            "E_NATIVE_BYTES: stack machine executable differs from regenerated bytes".into(),
        );
    }
    let text = proof.certify(actual.get(core).ok_or("E_STACK_CORE: invalid core range")?)?;
    verify_files(dir, &text, image, budget, Profile::StackMachine)
}
pub fn verify_frame_machine(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_frame(&source)?;
    let (image, core) = compact::frame_image(&proof)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != image {
        return Err(
            "E_NATIVE_BYTES: frame machine executable differs from regenerated bytes".into(),
        );
    }
    let text = proof.certify(actual.get(core).ok_or("E_FRAME_CORE: invalid core range")?)?;
    verify_files(dir, &text, image, budget, Profile::FrameMachine)
}
pub fn verify_heap_machine(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_heap(&source)?;
    let (image, core) = compact::heap_image(&proof)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != image {
        return Err(
            "E_NATIVE_BYTES: heap machine executable differs from regenerated bytes".into(),
        );
    }
    let text = proof.certify(actual.get(core).ok_or("E_HEAP_CORE: invalid core range")?)?;
    verify_files(dir, &text, image, budget, Profile::HeapMachine)
}
pub fn verify_stream(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    let proof = niyam_proof::check_native_stream(&source)?;
    let (image, core) = compact::stream_image(&proof)?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != image {
        return Err("E_NATIVE_BYTES: stream executable differs from regenerated bytes".into());
    }
    let text = proof.certify(
        actual
            .get(core)
            .ok_or("E_STREAM_CORE: invalid core range")?,
    )?;
    verify_files(dir, &text, image, budget, Profile::NativeStream)
}
fn verify_files(
    dir: &Path,
    text: &str,
    expected: Vec<u8>,
    budget: u64,
    profile: Profile,
) -> Result<()> {
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != expected {
        return Err("E_NATIVE_BYTES: loop executable differs from regenerated bytes".into());
    }
    let size = niyam_proof::check_binary_size(&actual, budget)?;
    let io = niyam_proof::check_compact_io(&actual)?;
    if read_source(&dir.join("io.lean"), 262_144)? != io
        || read_source(&dir.join("loop.lean"), 262_144)? != text
        || read_source(&dir.join("size.lean"), 4096)? != size
        || read_source(&dir.join("manifest.txt"), 4096)?
            != manifest(dir, actual.len(), budget, profile)?
    {
        return Err("E_BUNDLE: loop proof, budget or manifest mismatch".into());
    }
    Ok(())
}
