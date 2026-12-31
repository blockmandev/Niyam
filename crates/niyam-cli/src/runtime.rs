//! Native x86-64 encoding of the checked structured stack code.
//! Model equivalence is checked; instruction semantics/ABI are trusted.
use crate::{
    native::{digest, read_source},
    tiny,
};
use niyam_eval::Value;
use niyam_proof::{
    CheckedProof, Scratch,
    runtime::{Code, check_runtime},
};
use niyam_syntax::Op;
use std::{
    fs,
    path::{Path, PathBuf},
};
/// Result alias shared by direct-ELF stack encoding and bundle commands.
///
/// Topic: direct ELF stack encoding
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Map a stack slot count to an x86-64 `u32` byte displacement with checked
/// multiplication; called by `Encoder::lower_load` and
/// `Encoder::lower_drop_below`.
///
/// Topic: direct ELF stack encoding
fn stack_disp(slots: usize) -> Result<u32> {
    Ok(u32::try_from(
        slots.checked_mul(8).ok_or("E_RUNTIME_LIMIT: stack depth")?,
    )?)
}

/// Map an unsigned comparison operator to its x86-64 `setcc` secondary opcode
/// byte; called by `Encoder::lower_binary`.
///
/// Topic: direct ELF stack encoding
fn cmp_setcc_opcode(op: Op) -> Result<u8> {
    match op {
        Op::Eq => Ok(0x94),
        Op::Ne => Ok(0x95),
        Op::Lt => Ok(0x92),
        Op::Le => Ok(0x96),
        Op::Gt => Ok(0x97),
        Op::Ge => Ok(0x93),
        _ => Err("E_RUNTIME_CODE: comparison".into()),
    }
}

/// Incremental x86-64 machine-code buffer and fault-branch relocation table for
/// structured `runtime::Code`; used by `image_with_boundary` and
/// `input_image_inner`.
///
/// Topic: direct ELF stack encoding
#[derive(Default)]
struct Encoder {
    code: Vec<u8>,
    faults: Vec<usize>,
}
impl Encoder {
    /// Append raw x86-64 instruction bytes to the code buffer; called across
    /// all `Encoder` lowering helpers.
    ///
    /// Topic: direct ELF stack encoding
    fn emit(&mut self, b: &[u8]) {
        self.code.extend_from_slice(b);
    }

    /// Emit a branch opcode followed by a 4-byte placeholder relative offset
    /// and return its patch site; paired with `Encoder::patch`.
    ///
    /// Topic: direct ELF stack encoding
    fn rel(&mut self, opcode: &[u8]) -> usize {
        self.emit(opcode);
        let p = self.code.len();
        self.emit(&[0; 4]);
        p
    }

    /// Patch a 4-byte PC-relative branch displacement at `p` to jump to
    /// `target`; paired with `Encoder::rel`.
    ///
    /// Topic: direct ELF stack encoding
    fn patch(&mut self, p: usize, target: usize) -> Result<()> {
        let rel = i32::try_from(target as i64 - (p as i64 + 4))?;
        self.code
            .get_mut(p..p + 4)
            .ok_or("E_RUNTIME_CODE: invalid relocation")?
            .copy_from_slice(&rel.to_le_bytes());
        Ok(())
    }

    /// Emit a conditional jump (`0f cc rel32`) recorded for patching to the
    /// shared checked-fault exit stub in `Encoder::finish`.
    ///
    /// Topic: direct ELF stack encoding
    fn fault_if(&mut self, cc: u8) {
        let p = self.rel(&[0x0f, cc]);
        self.faults.push(p);
    }

    /// Emit the shortest x86-64 push sequence for an unsigned 64-bit constant;
    /// called by `Encoder::lower` and `Encoder::finish`.
    ///
    /// Topic: direct ELF stack encoding
    fn push(&mut self, n: u64) {
        if n <= 127 {
            self.emit(&[0x6a, n as u8]); // sign-extended imm8, nonnegative
        } else if n <= i32::MAX as u64 {
            self.emit(&[0x68]);
            self.emit(&(n as u32).to_le_bytes());
        } else {
            self.emit(&[0x48, 0xb8]);
            self.emit(&n.to_le_bytes());
            self.emit(&[0x50]);
        }
    }

    /// Emit `push qword ptr [rsp + disp]` for `Code::Load`; called by
    /// `Encoder::lower`.
    ///
    /// Topic: direct ELF stack encoding
    fn lower_load(&mut self, depth: usize) -> Result<()> {
        let disp = stack_disp(depth)?;
        self.emit(&[0xff, 0xb4, 0x24]);
        self.emit(&disp.to_le_bytes());
        Ok(())
    }

    /// Emit stack-slot drop below top-of-stack for `Code::DropBelow`; called by
    /// `Encoder::lower`.
    ///
    /// Topic: direct ELF stack encoding
    fn lower_drop_below(&mut self, count: usize) -> Result<()> {
        let disp = stack_disp(count)?;
        self.emit(&[0x58, 0x48, 0x81, 0xc4]);
        self.emit(&disp.to_le_bytes());
        self.emit(&[0x50]);
        Ok(())
    }

    /// Emit a structured two-way forward branch for `Code::Branch`, patching
    /// both paths around the false arm; called by `Encoder::lower`.
    ///
    /// Topic: direct ELF stack encoding
    fn lower_branch(&mut self, then_branch: &Code, else_branch: &Code) -> Result<()> {
        self.emit(&[0x58, 0x48, 0x85, 0xc0]); // pop/test condition
        let no = self.rel(&[0x0f, 0x84]);
        self.lower(then_branch)?;
        let end = self.rel(&[0xe9]);
        self.patch(no, self.code.len())?;
        self.lower(else_branch)?;
        self.patch(end, self.code.len())
    }

    /// Emit a checked binary arithmetic or unsigned comparison sequence for
    /// `Code::Binary`, delegating comparison condition codes to
    /// `cmp_setcc_opcode`; called by `Encoder::lower`.
    ///
    /// Topic: direct ELF stack encoding
    fn lower_binary(&mut self, op: Op) -> Result<()> {
        self.emit(&[0x59, 0x58]); // pop right into rcx, left into rax
        match op {
            Op::Add => {
                self.emit(&[0x48, 0x01, 0xc8]);
                self.fault_if(0x82);
            }
            Op::Sub => {
                self.emit(&[0x48, 0x29, 0xc8]);
                self.fault_if(0x82);
            }
            Op::Mul => {
                self.emit(&[0x48, 0xf7, 0xe1]);
                self.fault_if(0x82);
            }
            Op::Div | Op::Rem => {
                self.emit(&[0x48, 0x85, 0xc9]);
                self.fault_if(0x84);
                self.emit(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]);
                if op == Op::Rem {
                    self.emit(&[0x48, 0x89, 0xd0]);
                }
            }
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                let cc = cmp_setcc_opcode(op)?;
                self.emit(&[0x48, 0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
            }
            Op::And | Op::Or => {
                return Err("E_RUNTIME_CODE: eager Boolean operators unsupported".into());
            }
        }
        self.emit(&[0x50]);
        Ok(())
    }

    /// Lower checked stack IR `Code` into guarded x86-64 machine bytes within
    /// the 512-byte code budget; called by `image_with_boundary`,
    /// `input_image_inner`, and `Encoder::lower_proven_body`.
    ///
    /// Topic: direct ELF stack encoding
    fn lower(&mut self, c: &Code) -> Result<()> {
        // Bound emitted work, including unreachable code; later size proof
        // checks the complete ELF, not merely instructions.
        if self.code.len() > 512 {
            return Err("E_RUNTIME_LIMIT: instruction budget exceeded".into());
        }
        match c {
            Code::Num(n) => {
                self.push(*n);
                Ok(())
            }
            Code::Bool(b) => {
                self.push(u64::from(*b));
                Ok(())
            }
            Code::Load(d) => self.lower_load(*d),
            Code::DropBelow(n) => self.lower_drop_below(*n),
            Code::Not => {
                self.emit(&[0x58, 0x48, 0x83, 0xf0, 1, 0x50]);
                Ok(())
            }
            Code::Seq(a, b) => {
                self.lower(a)?;
                self.lower(b)
            }
            Code::Branch(a, b) => self.lower_branch(a, b),
            Code::Binary(op) => self.lower_binary(*op),
        }
    }

    /// Lower the overflow-free body of `CheckedOptimizedInput` or
    /// `CheckedRewrittenInput` without arithmetic carry checks; called only by
    /// `input_image_inner` after guarded precondition emission.
    ///
    /// Topic: direct ELF stack encoding
    fn lower_proven_body(&mut self, c: &Code) -> Result<()> {
        if self.code.len() > 512 {
            return Err("E_RUNTIME_LIMIT: instruction budget exceeded".into());
        }
        match c {
            Code::Num(_) | Code::Load(_) => self.lower(c)?,
            Code::Seq(a, b) => {
                self.lower_proven_body(a)?;
                self.lower_proven_body(b)?;
            }
            Code::Binary(op @ (Op::Add | Op::Sub | Op::Mul)) => {
                self.emit(&[0x59, 0x58]);
                self.emit(match op {
                    Op::Add => &[0x48, 0x01, 0xc8],
                    Op::Sub => &[0x48, 0x29, 0xc8],
                    Op::Mul => &[0x48, 0xf7, 0xe1],
                    _ => unreachable!(),
                });
                self.emit(&[0x50]);
            }
            _ => return Err("E_RUNTIME_CODE: unsupported proven body instruction".into()),
        }
        Ok(())
    }

    /// Emit the decimal or boolean stdout formatter, exit syscall, and shared
    /// fault exit stub, patch all fault jumps, and wrap the bytes in a direct
    /// ELF64 image via `tiny::elf`; called by `image_with_boundary` and
    /// `input_image_inner`.
    ///
    /// Topic: direct ELF stack encoding
    fn finish(mut self, value: Value) -> Result<Vec<u8>> {
        // Use the *type* only, not the proved runtime value. Decimal formatting
        // converts the actual RAX result at runtime, including zero and MAX.
        self.emit(&[0x58]);
        match value {
            Value::U64(_) => {
                self.emit(&[
                    0x48, 0x83, 0xec, 32, // reserve 32 stack bytes
                    0x48, 0x8d, 0x74, 0x24, 31, // lea rsi,[rsp+31]
                    0xc6, 0x06, 10, // newline
                    0x49, 0x89, 0xf0, // mov r8,rsi
                    0xb9, 10, 0, 0, 0, // mov ecx,10
                ]);
                let loop_start = self.code.len();
                self.emit(&[
                    0x31, 0xd2, 0x48, 0xf7, 0xf1, // xor edx,edx; div rcx
                    0x80, 0xc2, 48, 0x48, 0xff, 0xce, 0x88, 0x16, // digit, dec rsi, store
                    0x48, 0x85, 0xc0, // test rax
                ]);
                let again = self.rel(&[0x0f, 0x85]);
                self.patch(again, loop_start)?;
                self.emit(&[0x4c, 0x89, 0xc2, 0x48, 0x29, 0xf2, 0x48, 0xff, 0xc2]); // rdx=r8-rsi+1
            }
            Value::Bool(_) => {
                self.emit(&[0x48, 0x85, 0xc0]);
                let no = self.rel(&[0x0f, 0x84]);
                self.push(u64::from_le_bytes(*b"true\n\0\0\0"));
                self.emit(&[0xba, 5, 0, 0, 0]);
                let end = self.rel(&[0xe9]);
                self.patch(no, self.code.len())?;
                self.push(u64::from_le_bytes(*b"false\n\0\0"));
                self.emit(&[0xba, 6, 0, 0, 0]);
                self.patch(end, self.code.len())?;
                self.emit(&[0x48, 0x89, 0xe6]); // mov rsi,rsp
            }
        }
        self.emit(&[
            0xb8, 1, 0, 0, 0, 0xbf, 1, 0, 0, 0, 0x0f, 0x05, // write
            0x48, 0x39, 0xd0, 0x40, 0x0f, 0x95, 0xc7, 0x40, 0x0f, 0xb6, 0xff, 0xb8, 60, 0, 0, 0,
            0x0f, 0x05, // exit status for write
        ]);
        let fail = self.code.len();
        self.emit(&[0xbf, 2, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]); // checked arithmetic fault
        for p in std::mem::take(&mut self.faults) {
            self.patch(p, fail)?;
        }
        Ok(tiny::elf(&self.code))
    }
}

/// Encode a guarded one-argument decimal `U64` direct-ELF64 executable image;
/// called by `input::build` and `input::verify`.
///
/// Topic: direct ELF stack encoding
pub(crate) fn input_image(proof: &niyam_proof::CheckedInput) -> Result<Vec<u8>> {
    input_image_inner(proof, proof.body(), false)
}

/// Encode a guard-eliminated one-argument decimal `U64` direct-ELF64 image;
/// called by `input::build_opt` and `input::verify_opt`.
///
/// Topic: direct ELF stack encoding
pub(crate) fn optimized_input_image(proof: &niyam_proof::CheckedOptimizedInput) -> Result<Vec<u8>> {
    input_image_inner(proof.input(), proof.input().body(), true)
}

/// Encode a rewritten one-argument decimal `U64` direct-ELF64 executable image;
/// called by `input::build_rewritten` and `input::verify_rewritten`.
///
/// Topic: direct ELF stack encoding
pub(crate) fn rewritten_input_image(proof: &niyam_proof::CheckedRewrittenInput) -> Result<Vec<u8>> {
    input_image_inner(proof.input(), proof.body(), true)
}

/// Lower the Linux x86-64 `argv[1]` decimal parser, checked admission guards,
/// and guarded or proven-overflow-free body into a direct ELF64 image; called
/// by `input_image`, `optimized_input_image`, and `rewritten_input_image`.
///
/// Topic: direct ELF stack encoding
fn input_image_inner(
    proof: &niyam_proof::CheckedInput,
    body: &Code,
    optimized: bool,
) -> Result<Vec<u8>> {
    let mut enc = Encoder::default();
    // argc must equal two (program name plus exactly one argument).
    enc.emit(&[0x48, 0x83, 0x3c, 0x24, 2]);
    enc.fault_if(0x85);
    // RSI = argv[1], RAX = accumulator, R8D = digit count, RCX = 10.
    enc.emit(&[
        0x48, 0x8b, 0x74, 0x24, 16, 0x31, 0xc0, 0x45, 0x31, 0xc0, 0xb9, 10, 0, 0, 0,
    ]);
    let start = enc.code.len();
    enc.emit(&[0x0f, 0xb6, 0x16, 0x84, 0xd2]); // movzx edx,[rsi]; test dl,dl
    let done = enc.rel(&[0x0f, 0x84]);
    enc.emit(&[0x41, 0x83, 0xf8, 20]); // cmp r8d,20
    enc.fault_if(0x83); // unsigned count >= 20
    enc.emit(&[0x83, 0xea, 48, 0x83, 0xfa, 9]); // sub edx,'0'; cmp edx,9
    enc.fault_if(0x87); // unsigned > 9, including bytes below '0'
    enc.emit(&[0x41, 0x89, 0xd1, 0x48, 0xf7, 0xe1]); // mov r9d,edx; mul rcx
    enc.fault_if(0x82);
    enc.emit(&[0x4c, 0x01, 0xc8]); // add rax,r9
    enc.fault_if(0x82);
    enc.emit(&[0x48, 0xff, 0xc6, 0x41, 0xff, 0xc0]); // inc rsi; inc r8d
    let again = enc.rel(&[0xe9]);
    enc.patch(again, start)?;
    enc.patch(done, enc.code.len())?;
    enc.emit(&[0x45, 0x85, 0xc0]); // reject empty argument
    enc.fault_if(0x84);
    enc.emit(&[0x50]); // persistent stack slot for parameter
    for guard in proof.guards() {
        enc.lower(guard)?;
        enc.emit(&[0x58, 0x48, 0x85, 0xc0]);
        enc.fault_if(0x84);
    }
    if optimized {
        enc.lower_proven_body(body)?;
    } else {
        enc.lower(body)?;
    }
    // Remove the original parameter while preserving the result.
    enc.lower(&Code::DropBelow(1))?;
    enc.finish(Value::U64(0))
}

/// Encode closed `Code` into a direct ELF64 executable image; called by
/// `build`, `verify`, and unit tests.
///
/// Topic: direct ELF stack encoding
fn image(c: &Code, value: Value) -> Result<Vec<u8>> {
    Ok(image_with_boundary(c, value)?.0)
}

/// Encode closed `Code` into a direct ELF64 image and return the byte offset
/// separating the stack-machine body from the output adapter; called by
/// `image` and `native_checked`.
///
/// Topic: direct ELF stack encoding
pub(crate) fn image_with_boundary(c: &Code, value: Value) -> Result<(Vec<u8>, usize)> {
    let mut enc = Encoder::default();
    enc.lower(c)?;
    let boundary = 176 + enc.code.len();
    Ok((enc.finish(value)?, boundary))
}

/// Bundle files hashed into every direct-ELF runtime manifest.
///
/// Topic: direct ELF bundle verification
const FILES: [&str; 4] = ["program.nym", "runtime.lean", "size.lean", "program"];

/// Format the canonical LF `manifest.txt` for a runtime-stack direct-ELF
/// bundle; called by `write_staged_runtime_bundle` and
/// `verify_runtime_certificates`.
///
/// Topic: direct ELF bundle verification
fn manifest(dir: &Path, len: usize, budget: u64) -> Result<String> {
    let mut s = format!(
        "niyam-runtime-v1\nverification=source-model-stack-result-and-exact-byte-count\nbackend=direct-elf-stack-code-trusted\nlean=4.19.0-6caaee842e94\ntarget=x86_64-linux\nbytes={len}\nbudget={budget}\n"
    );
    for f in FILES {
        s.push_str(&format!("{f}={}\n", digest(&dir.join(f))?));
    }
    Ok(s)
}

/// Write canonical LF `program.nym`, `runtime.lean`, `size.lean`, `program`,
/// and `manifest.txt` into a staged runtime bundle directory and verify the
/// staged program bytes; called by `build`.
///
/// Topic: direct ELF bundle verification
fn write_staged_runtime_bundle(
    dir: &Path,
    proof: &CheckedProof,
    runtime: &str,
    size: &str,
    image: &[u8],
    budget: u64,
) -> Result<()> {
    fs::write(dir.join("program.nym"), tiny::canonical_lf(proof.source()))?;
    fs::write(dir.join("runtime.lean"), runtime)?;
    fs::write(dir.join("size.lean"), size)?;
    let path = dir.join("program");
    fs::write(&path, image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
    }
    if tiny::bytes(&path)? != image {
        return Err("E_RUNTIME_CODE: staged bytes differ".into());
    }
    fs::write(
        dir.join("manifest.txt"),
        manifest(dir, image.len(), budget)?,
    )?;
    Ok(())
}

/// Atomically publish a staged runtime bundle directory to its final unique
/// path under `root`; called by `build`.
///
/// Topic: direct ELF bundle verification
fn commit_staged_runtime_bundle(root: &Path, dir: &Path) -> Result<PathBuf> {
    let dest = root.join(
        dir.file_name()
            .ok_or("E_IO: missing stage name")?
            .to_string_lossy()
            .replacen(".runtime-stage", "runtime-build", 1),
    );
    if dest.exists() {
        return Err("E_IO: bundle already exists".into());
    }
    fs::rename(dir, &dest)?;
    Ok(dest)
}

/// Build a portable direct-ELF64 runtime-stack bundle, enforcing independent
/// ELF64 header/segment/non-WX/budget invariants, Lean stack-runtime and
/// size proofs, and canonical LF serialization across all host platforms.
///
/// Topic: direct ELF bundle verification
pub fn build(proof: &CheckedProof, budget: u64) -> Result<PathBuf> {
    let (code, runtime) = check_runtime(proof)?;
    let image = image(&code, proof.value())?;
    niyam_proof::validate_direct_elf64(&image, budget)?;
    let size = niyam_proof::check_binary_size(&image, budget)?;
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".runtime-stage")?;
    let dir = stage.path();
    write_staged_runtime_bundle(dir, proof, &runtime, &size, &image, budget)?;
    commit_staged_runtime_bundle(&root, dir)
}

/// Verify `runtime.lean`, `size.lean`, and `manifest.txt` against freshly
/// regenerated proofs and digests for a runtime bundle; called by `verify`.
///
/// Topic: direct ELF bundle verification
fn verify_runtime_certificates(
    dir: &Path,
    runtime: &str,
    actual: &[u8],
    budget: u64,
    recorded_manifest: &str,
) -> Result<()> {
    let size = niyam_proof::check_binary_size(actual, budget)?;
    if read_source(&dir.join("runtime.lean"), 524_288)? != runtime {
        return Err("E_BUNDLE: runtime proof, budget or manifest mismatch".into());
    }
    if read_source(&dir.join("size.lean"), 4096)? != size {
        return Err("E_BUNDLE: runtime proof, budget or manifest mismatch".into());
    }
    if recorded_manifest != manifest(dir, actual.len(), budget)? {
        return Err("E_BUNDLE: runtime proof, budget or manifest mismatch".into());
    }
    Ok(())
}

/// Independently verify a direct-ELF64 runtime-stack bundle fail-closed across
/// all host platforms: check manifest version/LF header, source/runtime proof
/// replay, exact regenerated ELF bytes, ELF64 invariants, size, and digests.
///
/// Topic: direct ELF bundle verification
pub fn verify(dir: &Path, budget: u64) -> Result<()> {
    let recorded_manifest = tiny::check_manifest_header(dir, "niyam-runtime-v1")?;
    let source = read_source(&dir.join("program.nym"), 65_536)?;
    if source.contains('\r') {
        return Err("E_BUNDLE: program.nym must use canonical LF line endings".into());
    }
    let proof = niyam_proof::check_source(&source)?;
    let (code, runtime) = check_runtime(&proof)?;
    let expected = image(&code, proof.value())?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != expected {
        return Err("E_RUNTIME_CODE: executable differs from regenerated bytes".into());
    }
    niyam_proof::validate_direct_elf64(&actual, budget)?;
    verify_runtime_certificates(dir, &runtime, &actual, budget, &recorded_manifest)
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::test_native::{execute, install};
    use std::process::Command;

    /// Exercise the direct-ELF encoder across arithmetic, comparison, and
    /// checked-fault paths on Linux x86-64 hosts.
    ///
    /// Topic: tests
    #[test]
    fn opcode_differential_and_faults() {
        use Code::*;
        let dir = Scratch::create(&std::env::temp_dir(), "niyam-runtime-opcodes").unwrap();
        let path = dir.path().join("program");
        let cases = [
            (Op::Add, 20, 22, Value::U64(42), true),
            (Op::Sub, 44, 2, Value::U64(42), true),
            (Op::Mul, 7, 6, Value::U64(42), true),
            (Op::Div, 85, 2, Value::U64(42), true),
            (Op::Rem, 85, 43, Value::U64(42), true),
            (Op::Add, u64::MAX, 0, Value::U64(u64::MAX), true),
            (Op::Div, u64::MAX, 1, Value::U64(u64::MAX), true),
            (Op::Eq, 1, 1, Value::Bool(true), true),
            (Op::Ne, 1, 1, Value::Bool(false), true),
            (Op::Lt, 1, u64::MAX, Value::Bool(true), true),
            (Op::Le, u64::MAX, u64::MAX, Value::Bool(true), true),
            (Op::Gt, u64::MAX, 1, Value::Bool(true), true),
            (Op::Ge, 1, u64::MAX, Value::Bool(false), true),
            (Op::Add, u64::MAX, 1, Value::U64(0), false),
            (Op::Sub, 0, 1, Value::U64(0), false),
            (Op::Mul, u64::MAX, 2, Value::U64(0), false),
            (Op::Div, 1, 0, Value::U64(0), false),
            (Op::Rem, 1, 0, Value::U64(0), false),
        ];
        for (op, a, b, value, valid) in cases {
            let code = Seq(
                Box::new(Seq(Box::new(Num(a)), Box::new(Num(b)))),
                Box::new(Binary(op)),
            );
            let data = image(&code, value).unwrap();
            install(&path, &data);
            let out = execute(&mut Command::new(&path));
            if valid {
                assert!(out.status.success(), "{op:?} {a} {b}");
                assert_eq!(out.stdout, format!("{value}\n").as_bytes());
            } else {
                assert_eq!(out.status.code(), Some(2), "{op:?}");
                assert!(out.stdout.is_empty());
            }
        }
    }
}
