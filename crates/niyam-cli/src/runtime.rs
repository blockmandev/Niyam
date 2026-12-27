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
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Default)]
struct Encoder {
    code: Vec<u8>,
    faults: Vec<usize>,
}
impl Encoder {
    fn emit(&mut self, b: &[u8]) {
        self.code.extend_from_slice(b);
    }
    fn rel(&mut self, opcode: &[u8]) -> usize {
        self.emit(opcode);
        let p = self.code.len();
        self.emit(&[0; 4]);
        p
    }
    fn patch(&mut self, p: usize, target: usize) -> Result<()> {
        let rel = i32::try_from(target as i64 - (p as i64 + 4))?;
        self.code
            .get_mut(p..p + 4)
            .ok_or("E_RUNTIME_CODE: invalid relocation")?
            .copy_from_slice(&rel.to_le_bytes());
        Ok(())
    }
    fn fault_if(&mut self, cc: u8) {
        let p = self.rel(&[0x0f, cc]);
        self.faults.push(p);
    }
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
    fn lower(&mut self, c: &Code) -> Result<()> {
        // Bound emitted work, including unreachable code; later size proof
        // checks the complete ELF, not merely instructions.
        if self.code.len() > 512 {
            return Err("E_RUNTIME_LIMIT: instruction budget exceeded".into());
        }
        match c {
            Code::Num(n) => self.push(*n),
            Code::Bool(b) => self.push(u64::from(*b)),
            Code::Load(d) => {
                let disp = u32::try_from(d.checked_mul(8).ok_or("E_RUNTIME_LIMIT: stack depth")?)?;
                self.emit(&[0xff, 0xb4, 0x24]);
                self.emit(&disp.to_le_bytes());
            }
            Code::DropBelow(n) => {
                let disp = u32::try_from(n.checked_mul(8).ok_or("E_RUNTIME_LIMIT: stack depth")?)?;
                self.emit(&[0x58, 0x48, 0x81, 0xc4]);
                self.emit(&disp.to_le_bytes());
                self.emit(&[0x50]);
            }
            Code::Not => self.emit(&[0x58, 0x48, 0x83, 0xf0, 1, 0x50]),
            Code::Seq(a, b) => {
                self.lower(a)?;
                self.lower(b)?;
            }
            Code::Branch(a, b) => {
                self.emit(&[0x58, 0x48, 0x85, 0xc0]); // pop/test condition
                let no = self.rel(&[0x0f, 0x84]);
                self.lower(a)?;
                let end = self.rel(&[0xe9]);
                self.patch(no, self.code.len())?;
                self.lower(b)?;
                self.patch(end, self.code.len())?;
            }
            Code::Binary(op) => {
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
                        if *op == Op::Rem {
                            self.emit(&[0x48, 0x89, 0xd0]);
                        }
                    }
                    Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                        let cc = match op {
                            Op::Eq => 0x94,
                            Op::Ne => 0x95,
                            Op::Lt => 0x92,
                            Op::Le => 0x96,
                            Op::Gt => 0x97,
                            Op::Ge => 0x93,
                            _ => return Err("E_RUNTIME_CODE: comparison".into()),
                        };
                        self.emit(&[0x48, 0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
                    }
                    Op::And | Op::Or => {
                        return Err("E_RUNTIME_CODE: eager Boolean operators unsupported".into());
                    }
                }
                self.emit(&[0x50]);
            }
        }
        Ok(())
    }
    // Only called with the body of CheckedOptimizedInput. Keep parser and
    // precondition lowering on the ordinary guarded path.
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
/// One decimal U64 argv argument under Linux x86-64 process-entry ABI.
pub(crate) fn input_image(proof: &niyam_proof::CheckedInput) -> Result<Vec<u8>> {
    input_image_inner(proof, proof.body(), false)
}
pub(crate) fn optimized_input_image(proof: &niyam_proof::CheckedOptimizedInput) -> Result<Vec<u8>> {
    input_image_inner(proof.input(), proof.input().body(), true)
}
pub(crate) fn rewritten_input_image(proof: &niyam_proof::CheckedRewrittenInput) -> Result<Vec<u8>> {
    input_image_inner(proof.input(), proof.body(), true)
}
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
fn image(c: &Code, value: Value) -> Result<Vec<u8>> {
    Ok(image_with_boundary(c, value)?.0)
}
pub(crate) fn image_with_boundary(c: &Code, value: Value) -> Result<(Vec<u8>, usize)> {
    let mut enc = Encoder::default();
    enc.lower(c)?;
    let boundary = 176 + enc.code.len();
    Ok((enc.finish(value)?, boundary))
}

const FILES: [&str; 4] = ["program.nym", "runtime.lean", "size.lean", "program"];
fn manifest(dir: &Path, len: usize, budget: u64) -> Result<String> {
    let mut s = format!(
        "niyam-runtime-v1\nverification=source-model-stack-result-and-exact-byte-count\nbackend=direct-elf-stack-code-trusted\nlean=4.19.0-6caaee842e94\ntarget=x86_64-linux\nbytes={len}\nbudget={budget}\n"
    );
    for f in FILES {
        s.push_str(&format!("{f}={}\n", digest(&dir.join(f))?));
    }
    Ok(s)
}
pub fn build(proof: &CheckedProof, budget: u64) -> Result<PathBuf> {
    tiny::target()?;
    let (code, runtime) = check_runtime(proof)?;
    let image = image(&code, proof.value())?;
    let size = niyam_proof::check_binary_size(&image, budget)?;
    let root = PathBuf::from("target/niyam");
    fs::create_dir_all(&root)?;
    let stage = Scratch::create(&root, ".runtime-stage")?;
    let dir = stage.path();
    fs::write(dir.join("program.nym"), proof.source())?;
    fs::write(dir.join("runtime.lean"), runtime)?;
    fs::write(dir.join("size.lean"), size)?;
    let path = dir.join("program");
    fs::write(&path, &image)?;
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
pub fn verify(dir: &Path, budget: u64) -> Result<()> {
    tiny::target()?;
    let proof = niyam_proof::check_source(&read_source(&dir.join("program.nym"), 65_536)?)?;
    let (code, runtime) = check_runtime(&proof)?;
    let expected = image(&code, proof.value())?;
    let actual = tiny::bytes(&dir.join("program"))?;
    if actual != expected {
        return Err("E_RUNTIME_CODE: executable differs from regenerated bytes".into());
    }
    let size = niyam_proof::check_binary_size(&actual, budget)?;
    if read_source(&dir.join("runtime.lean"), 524_288)? != runtime
        || read_source(&dir.join("size.lean"), 4096)? != size
        || read_source(&dir.join("manifest.txt"), 4096)? != manifest(dir, actual.len(), budget)?
    {
        return Err("E_BUNDLE: runtime proof, budget or manifest mismatch".into());
    }
    Ok(())
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use std::{os::unix::fs::PermissionsExt, process::Command};

    // Test the encoder directly, including paths invalid source proofs would
    // never publish; verifies runtime fault exit behavior on the host.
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
            fs::write(&path, data).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
            let out = Command::new(&path).output().unwrap();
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
