//! M7.7 compact direct ELF: selected arithmetic plan and minimal native
//! argv/U64/decimal stdout/exit routines. The plan is Lean checked; actual
//! calculation opcodes/register usage and admission guards remain profile-specific.
//! All compact builds independently decode the common decimal adapters;
//! CPU/ABI conformance and the source/calculation boundary remain trusted.
use crate::tiny;
use niyam_proof::{
    BranchArmPlan, CheckedCompactInput, CheckedCustomLoop, CheckedFrame, CheckedHeap, CheckedLoop,
    CheckedNativeStream, CheckedPairLoop, CheckedStack, CheckedWhile, CompactPlan, FrameOp,
    HeapIndex, HeapPlan, LoopPlan, LoopStep, LoopTree, MultiBranchPlan, MultiLoopPlan, PairAction,
    PairSide, PairStep, StackPlan, StackSlot, runtime::Code,
};
use niyam_syntax::Op;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Default)]
struct Native {
    code: Vec<u8>,
}
impl Native {
    fn emit(&mut self, code: &[u8]) {
        self.code.extend_from_slice(code);
    }
    fn pos(&self) -> usize {
        self.code.len()
    }
    fn short(&mut self, opcode: u8) -> usize {
        self.emit(&[opcode, 0]);
        self.pos() - 1
    }
    fn patch_short(&mut self, at: usize, target: usize) -> Result<()> {
        let d = i8::try_from(target as i64 - (at as i64 + 1))
            .map_err(|_| "E_COMPACT_BRANCH: short relocation out of range")?;
        *self
            .code
            .get_mut(at)
            .ok_or("E_COMPACT_BRANCH: bad relocation")? = d as u8;
        Ok(())
    }
    /// Emit a placeholder near `call rel32` instruction and return the byte
    /// offset of its 4-byte displacement for later patching by `patch_rel32`.
    ///
    /// Topic: compact ELF emission
    fn call_rel32(&mut self) -> usize {
        self.emit(&[0xe8, 0, 0, 0, 0]);
        self.pos() - 4
    }
    /// Patch a 4-byte little-endian signed relative displacement emitted by `call_rel32`.
    ///
    /// Topic: compact ELF emission
    fn patch_rel32(&mut self, at: usize, target: usize) -> Result<()> {
        let d = i32::try_from(target as i64 - (at as i64 + 4))
            .map_err(|_| "E_COMPACT_BRANCH: rel32 relocation out of range")?;
        let slot = self
            .code
            .get_mut(at..at + 4)
            .ok_or("E_COMPACT_BRANCH: bad rel32 relocation")?;
        slot.copy_from_slice(&d.to_le_bytes());
        Ok(())
    }
    /// Emit `mov [r14 + idx], rax` for checked mapping-0 word writes.
    ///
    /// Topic: compact ELF emission
    fn emit_store_m0(&mut self, idx: HeapIndex) {
        match idx {
            HeapIndex::Const(0) => self.emit(&[0x49, 0x89, 0x06]),
            HeapIndex::Const(c) => self.emit(&[0x49, 0x89, 0x46, c * 8]),
            HeapIndex::InputPlus(0) => self.emit(&[0x49, 0x89, 0x04, 0xde]),
            HeapIndex::InputPlus(c) => self.emit(&[0x49, 0x89, 0x44, 0xde, c * 8]),
        }
    }
    /// Emit `mov rax, [r14 + idx]` for checked mapping-0 word reads.
    ///
    /// Topic: compact ELF emission
    fn emit_load_m0(&mut self, idx: HeapIndex) {
        match idx {
            HeapIndex::Const(0) => self.emit(&[0x49, 0x8b, 0x06]),
            HeapIndex::Const(c) => self.emit(&[0x49, 0x8b, 0x46, c * 8]),
            HeapIndex::InputPlus(0) => self.emit(&[0x49, 0x8b, 0x04, 0xde]),
            HeapIndex::InputPlus(c) => self.emit(&[0x49, 0x8b, 0x44, 0xde, c * 8]),
        }
    }
    /// Emit `mov [r15 + idx], rax` for checked mapping-1 word writes.
    ///
    /// Topic: compact ELF emission
    fn emit_store_m1(&mut self, idx: HeapIndex) {
        match idx {
            HeapIndex::Const(0) => self.emit(&[0x49, 0x89, 0x07]),
            HeapIndex::Const(c) => self.emit(&[0x49, 0x89, 0x47, c * 8]),
            HeapIndex::InputPlus(0) => self.emit(&[0x49, 0x89, 0x04, 0xdf]),
            HeapIndex::InputPlus(c) => self.emit(&[0x49, 0x89, 0x44, 0xdf, c * 8]),
        }
    }
    /// Emit `add rax, [r15 + idx]` for checked mapping-1 read-and-sum.
    ///
    /// Topic: compact ELF emission
    fn emit_add_m1(&mut self, idx: HeapIndex) {
        match idx {
            HeapIndex::Const(0) => self.emit(&[0x49, 0x03, 0x07]),
            HeapIndex::Const(c) => self.emit(&[0x49, 0x03, 0x47, c * 8]),
            HeapIndex::InputPlus(0) => self.emit(&[0x49, 0x03, 0x04, 0xdf]),
            HeapIndex::InputPlus(c) => self.emit(&[0x49, 0x03, 0x44, 0xdf, c * 8]),
        }
    }
    /// Emit one M8.8 conditional branch arm writing and reading both mappings.
    ///
    /// Topic: compact ELF emission
    fn emit_branch_arm(&mut self, arm: BranchArmPlan) {
        self.emit(&[0x48, 0x8d, 0x43, arm.k0]); // lea rax, [rbx + k0]
        self.emit_store_m0(arm.idx0);
        self.emit(&[0x48, 0x8d, 0x43, arm.k1]); // lea rax, [rbx + k1]
        self.emit_store_m1(arm.idx1);
        self.emit_load_m0(arm.idx0);
        self.emit_add_m1(arm.idx1);
    }
    /// Emit the shared M8.8 two-mapping allocation prefix (`m0` -> `r14`,
    /// `m1` -> `r15`, byte lengths saved on stack) and return patch sites for
    /// `(call_mmap0, jae_alloc_fail, call_mmap1, jae_unwind_m0)`.
    ///
    /// Topic: compact ELF emission
    fn emit_multi_heap_allocs(&mut self, pad0: u8, pad1: u8) -> (usize, usize, usize, usize) {
        self.emit(&[0x48, 0x93]); // xchg rax, rbx (save n in rbx)
        self.emit(&[0x48, 0x8d, 0x73, pad0]); // lea rsi, [rbx + pad0]
        let call0 = self.call_rel32();
        let alloc_fail = self.short(0x73); // jae alloc_fail
        self.emit(&[0x56, 0x49, 0x89, 0xc6]); // push rsi; mov r14, rax
        self.emit(&[0x48, 0x8d, 0x73, pad1]); // lea rsi, [rbx + pad1]
        let call1 = self.call_rel32();
        let unwind_m0 = self.short(0x73); // jae unwind_m0
        self.emit(&[0x56, 0x49, 0x89, 0xc7]); // push rsi; mov r15, rax
        (call0, alloc_fail, call1, unwind_m0)
    }
    /// Emit the shared M8.8 LIFO `munmap` join, partial-alloc unwind handler,
    /// exit(3)/exit(4) stubs, `do_mmap`, and `do_munmap` subroutines, patching
    /// all allocation and cleanup relocations.
    ///
    /// Topic: compact ELF emission
    fn emit_multi_heap_epilogue(
        &mut self,
        call0: usize,
        alloc_fail_jcc: usize,
        call1: usize,
        unwind_jcc: usize,
    ) -> Result<()> {
        // join: preserve scalar result in rbx, unmap m1 then m0, restore rax.
        self.emit(&[0x48, 0x93, 0x4c, 0x89, 0xff, 0x5e]); // xchg rax,rbx; mov rdi,r15; pop rsi
        let unmap1 = self.call_rel32();
        self.emit(&[0x4c, 0x89, 0xf7, 0x5e]); // mov rdi,r14; pop rsi
        let unmap0 = self.call_rel32();
        self.emit(&[0x48, 0x93]); // xchg rax,rbx
        let done = self.short(0xeb); // jmp done

        // unwind_m0: second mmap failed; unmap m0 deterministically before exit(3).
        let unwind_pos = self.pos();
        self.patch_short(unwind_jcc, unwind_pos)?;
        self.emit(&[0x4c, 0x89, 0xf7, 0x5e]); // mov rdi,r14; pop rsi
        let unmap_unwind = self.call_rel32();

        // alloc_fail (exit 3) and release_fail (exit 4).
        let alloc_fail_pos = self.pos();
        self.patch_short(alloc_fail_jcc, alloc_fail_pos)?;
        self.emit(&[
            0x6a, 3, 0x5f, // push 3; pop rdi
            0x6a, 60, 0x58, 0x0f, 0x05, // push 60; pop rax; syscall
        ]);
        let release_fail_pos = self.pos();
        self.emit(&[0x6a, 4, 0x5f, 0xeb, 0xf6]); // push 4; pop rdi; jmp do_exit

        // do_mmap: rsi = word count -> shl rsi,3; anonymous private RW mmap; cmp -4095; ret
        let do_mmap_pos = self.pos();
        self.patch_rel32(call0, do_mmap_pos)?;
        self.patch_rel32(call1, do_mmap_pos)?;
        self.emit(&[
            0x48, 0xc1, 0xe6, 3, // shl rsi, 3
            0x31, 0xff, // xor edi, edi
            0x6a, 3, 0x5a, // push 3; pop rdx (PROT_READ|PROT_WRITE)
            0x6a, 0x22, 0x41, 0x5a, // push 0x22; pop r10 (MAP_PRIVATE|MAP_ANONYMOUS)
            0x6a, 0xff, 0x41, 0x58, // push -1; pop r8 (fd = -1)
            0x45, 0x31, 0xc9, // xor r9d, r9d (offset = 0)
            0x6a, 9, 0x58, // push 9; pop rax (SYS_mmap)
            0x0f, 0x05, // syscall
            0x48, 0x3d, 1, 0xf0, 0xff, 0xff, // cmp rax, -4095
            0xc3, // ret
        ]);

        // do_munmap: rdi = base, rsi = len -> munmap; test rax,rax; jnz release_fail; ret
        let do_munmap_pos = self.pos();
        self.patch_rel32(unmap1, do_munmap_pos)?;
        self.patch_rel32(unmap0, do_munmap_pos)?;
        self.patch_rel32(unmap_unwind, do_munmap_pos)?;
        self.emit(&[0x6a, 11, 0x58, 0x0f, 0x05, 0x48, 0x85, 0xc0]);
        let rel_fail_jcc = self.short(0x75);
        self.patch_short(rel_fail_jcc, release_fail_pos)?;
        self.emit(&[0xc3]); // ret

        let done_pos = self.pos();
        self.patch_short(done, done_pos)?;
        Ok(())
    }
    // Choose the shortest valid conditional branch to an existing label.
    fn condition(&mut self, cc: u8, target: usize) -> Result<()> {
        if let Ok(d) = i8::try_from(target as i64 - (self.pos() as i64 + 2)) {
            self.emit(&[0x70 + cc, d as u8]);
        } else {
            let d = i32::try_from(target as i64 - (self.pos() as i64 + 6))?;
            self.emit(&[0x0f, 0x80 + cc]);
            self.emit(&d.to_le_bytes());
        }
        Ok(())
    }
    // Minimal native library: argc, bounded decimal U64 parser, shared
    // checked-input failure exit. Exactly the previous admission grammar.
    fn parse_u64(&mut self) -> Result<usize> {
        let skip = self.short(0xeb);
        let fail = self.pos();
        self.emit(&[0x6a, 2, 0x5f, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(2)
        self.patch_short(skip, self.pos())?;
        self.emit(&[0x48, 0x83, 0x3c, 0x24, 2]); // cmp qword [rsp],2
        self.condition(5, fail)?;
        self.emit(&[
            0x48, 0x8b, 0x74, 0x24, 16, // mov rsi,[rsp+16]
            0x31, 0xc0, // xor eax,eax
            0x45, 0x31, 0xc0, // xor r8d,r8d
            0x6a, 10, 0x59, // push 10; pop rcx
        ]);
        let start = self.pos();
        self.emit(&[0x0f, 0xb6, 0x16, 0x84, 0xd2]); // movzx edx,[rsi]; test dl,dl
        let done = self.short(0x74);
        self.emit(&[0x41, 0x83, 0xf8, 20]); // no more than 20 digits
        self.condition(3, fail)?;
        self.emit(&[0x83, 0xea, 48, 0x83, 0xfa, 9]); // unsigned digit range
        self.condition(7, fail)?;
        self.emit(&[0x41, 0x89, 0xd1, 0x48, 0xf7, 0xe1]); // save digit; mul rcx
        self.condition(2, fail)?;
        self.emit(&[0x4c, 0x01, 0xc8]); // add rax,r9
        self.condition(2, fail)?;
        self.emit(&[0x48, 0xff, 0xc6, 0x41, 0xff, 0xc0]); // inc rsi; inc r8d
        let again = self.short(0xeb);
        self.patch_short(again, start)?;
        self.patch_short(done, self.pos())?;
        self.emit(&[0x45, 0x85, 0xc0]); // reject empty input
        self.condition(4, fail)?;
        Ok(fail)
    }
    // mov rcx, value using a zero-extending imm32 where applicable.
    fn literal_rcx(&mut self, n: u64) {
        if let Ok(n) = u32::try_from(n) {
            self.emit(&[0xb9]);
            self.emit(&n.to_le_bytes());
        } else {
            self.emit(&[0x48, 0xb9]);
            self.emit(&n.to_le_bytes());
        }
    }
    fn literal_rax(&mut self, n: u64) {
        if n == 0 {
            self.emit(&[0x31, 0xc0]);
        } else if signed8(n) {
            self.emit(&[0x6a, n as u8, 0x58]); // sign-extended immediate
        } else if let Ok(n) = u32::try_from(n) {
            self.emit(&[0xb8]);
            self.emit(&n.to_le_bytes());
        } else {
            self.emit(&[0x48, 0xb8]);
            self.emit(&n.to_le_bytes());
        }
    }
    // Lower precisely the existing guard shape, without changing or dropping
    // any source precondition. RAX is preserved; compare unsigned words.
    fn guard(&mut self, guard: &Code, fail: usize) -> Result<()> {
        let Code::Seq(ab, o) = guard else {
            return Err("E_COMPACT_GUARD: unexpected guard".into());
        };
        let Code::Seq(a, b) = ab.as_ref() else {
            return Err("E_COMPACT_GUARD: unexpected operands".into());
        };
        let (Code::Load(0), Code::Num(n), Code::Binary(op)) = (a.as_ref(), b.as_ref(), o.as_ref())
        else {
            return Err("E_COMPACT_GUARD: unexpected guard shape".into());
        };
        if signed8(*n) {
            self.emit(&[0x48, 0x83, 0xf8, *n as u8]);
        } else if signed32(*n) {
            self.emit(&[0x48, 0x3d]);
            self.emit(&(*n as u32).to_le_bytes());
        } else {
            self.literal_rcx(*n);
            self.emit(&[0x48, 0x39, 0xc8]);
        }
        let failure = match op {
            Op::Eq => 5, // jne
            Op::Lt => 3, // jae
            Op::Le => 7, // ja
            Op::Gt => 6, // jbe
            Op::Ge => 2, // jb
            _ => return Err("E_COMPACT_GUARD: unsupported predicate".into()),
        };
        self.condition(failure, fail)
    }
    fn register(&mut self, o: Op, input_right: bool) -> Result<()> {
        self.emit(match (o, input_right) {
            (Op::Add, false) => &[0x48, 0x01, 0xc8], // add rax,rcx
            (Op::Sub, false) => &[0x48, 0x29, 0xc8],
            (Op::Mul, false) => &[0x48, 0xf7, 0xe1], // mul rcx
            (Op::Add, true) => &[0x48, 0x01, 0xf8],  // add rax,rdi
            (Op::Sub, true) => &[0x48, 0x29, 0xf8],
            (Op::Mul, true) => &[0x48, 0xf7, 0xe7], // mul rdi
            _ => return Err("E_COMPACT_CODE: unsupported arithmetic".into()),
        });
        Ok(())
    }
    fn immediate(&mut self, o: Op, n: u64) -> Result<()> {
        // x86-64 sign-extends immediate encodings. Negative representations
        // are allowed only when their full 64-bit word is identical.
        if signed8(n) {
            let opcode: &[u8] = match o {
                Op::Add => &[0x48, 0x83, 0xc0],
                Op::Sub => &[0x48, 0x83, 0xe8],
                Op::Mul => &[0x48, 0x6b, 0xc0], // IMUL low word
                _ => return Err("E_COMPACT_CODE: unsupported arithmetic".into()),
            };
            self.emit(opcode);
            self.emit(&[n as u8]);
        } else if signed32(n) {
            let opcode: &[u8] = match o {
                Op::Add => &[0x48, 0x05],
                Op::Sub => &[0x48, 0x2d],
                Op::Mul => &[0x48, 0x69, 0xc0],
                _ => return Err("E_COMPACT_CODE: unsupported arithmetic".into()),
            };
            self.emit(opcode);
            self.emit(&(n as u32).to_le_bytes());
        } else {
            self.literal_rcx(n);
            self.register(o, false)?;
        }
        Ok(())
    }
    // RDI holds the immutable parameter; RAX holds results. Nested
    // nontrivial right operands spill only the preceding left result.
    fn body(&mut self, p: &CompactPlan) -> Result<()> {
        if self.pos() > 512 {
            return Err("E_COMPACT_LIMIT: instruction budget exceeded".into());
        }
        match p {
            CompactPlan::Input => self.emit(&[0x48, 0x89, 0xf8]), // mov rax,rdi
            CompactPlan::Literal(n) => self.literal_rax(*n),
            CompactPlan::Immediate(o, a, n) => {
                self.body(a)?;
                self.immediate(*o, *n)?;
            }
            CompactPlan::InputRight(o, a) => {
                self.body(a)?;
                self.register(*o, true)?;
            }
            CompactPlan::Binary(o, a, b) => {
                self.body(a)?;
                self.emit(&[0x50]); // push rax
                self.body(b)?;
                self.emit(&[0x48, 0x89, 0xc1, 0x58]); // mov rcx,rax; pop rax
                self.register(*o, false)?;
            }
        }
        Ok(())
    }
    // Minimal native library: format actual RAX into a 32-byte stack
    // buffer, issue write(1, ...), and exit(0 iff all bytes were written).
    fn write_u64(mut self) -> Result<Vec<u8>> {
        self.emit(&[
            0x48, 0x83, 0xec, 32, // sub rsp,32
            0x48, 0x8d, 0x74, 0x24, 31, // lea rsi,[rsp+31]
            0xc6, 0x06, 10, // newline
            0x49, 0x89, 0xf0, // mov r8,rsi
            0x6a, 10, 0x59, // push 10; pop rcx
        ]);
        let start = self.pos();
        self.emit(&[
            0x31, 0xd2, 0x48, 0xf7, 0xf1, // xor edx,edx; div rcx
            0x80, 0xc2, 48, 0x48, 0xff, 0xce, 0x88, 0x16, // digit
            0x48, 0x85, 0xc0, // test rax
        ]);
        let again = self.short(0x75);
        self.patch_short(again, start)?;
        self.emit(&[
            0x49, 0x8d, 0x50, 1, 0x48, 0x29, 0xf2, // rdx = r8+1-rsi
            0x6a, 1, 0x58, 0x89, 0xc7, 0x0f, 0x05, // write
            0x31, 0xff, 0x48, 0x39, 0xd0, 0x40, 0x0f, 0x95, 0xc7, // status
            0x6a, 60, 0x58, 0x0f, 0x05, // exit
        ]);
        Ok(tiny::elf(&self.code))
    }
}
fn signed8(n: u64) -> bool {
    n as i8 as i64 as u64 == n
}
fn signed32(n: u64) -> bool {
    n as i32 as i64 as u64 == n
}
fn has_input(p: &CompactPlan) -> bool {
    match p {
        CompactPlan::Input | CompactPlan::InputRight(_, _) => true,
        CompactPlan::Literal(_) => false,
        CompactPlan::Immediate(_, a, _) => has_input(a),
        CompactPlan::Binary(_, a, b) => has_input(a) || has_input(b),
    }
}

pub(crate) fn image(proof: &CheckedCompactInput) -> Result<Vec<u8>> {
    image_plan(proof.input().guards(), proof.plan())
}
/// Emit the actual bounded recurrence with a backwards branch. The Lean
/// theorem describes the abstract word plan, not these machine opcodes.
pub(crate) fn loop_image(proof: &CheckedLoop) -> Result<Vec<u8>> {
    loop_plan_image(proof.plan())
}
fn loop_plan_image(p: LoopPlan) -> Result<Vec<u8>> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(p.limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    m.emit(&[0x49, 0x89, 0xc0]); // mov r8,rax (remaining count)
    m.literal_rax(u64::from(p.seed));
    m.literal_rcx(u64::from(p.pivot));
    m.emit(&[0x41, 0xb9]); // mov r9d, increment
    m.emit(&p.increment.to_le_bytes());
    m.emit(&[0x41, 0xba]); // mov r10d, decrement
    m.emit(&p.decrement.to_le_bytes());
    m.emit(&[0x4d, 0x85, 0xc0]); // test r8,r8
    let done = m.short(0x74);
    let head = m.pos();
    m.emit(&[0x48, 0x39, 0xc8]); // cmp rax,rcx
    let subtract = m.short(0x73); // jae
    m.emit(&[0x4c, 0x01, 0xc8]); // add rax,r9
    let join = m.short(0xeb);
    m.patch_short(subtract, m.pos())?;
    m.emit(&[0x4c, 0x29, 0xd0]); // sub rax,r10
    m.patch_short(join, m.pos())?;
    m.emit(&[0x49, 0xff, 0xc8]); // dec r8 (only reached if nonzero)
    m.condition(5, head)?; // jnz
    m.patch_short(done, m.pos())?;
    m.write_u64()
}
fn custom_tree(t: &LoopTree) -> CompactPlan {
    match t {
        LoopTree::State => CompactPlan::Input,
        LoopTree::Literal(n) => CompactPlan::Literal(*n),
        LoopTree::Sub(a, n) => CompactPlan::Immediate(Op::Sub, Box::new(custom_tree(a)), *n),
        LoopTree::Add(a, b) | LoopTree::Mul(a, b) => {
            let op = if matches!(t, LoopTree::Add(..)) {
                Op::Add
            } else {
                Op::Mul
            };
            let lhs = Box::new(custom_tree(a));
            match b.as_ref() {
                LoopTree::Literal(n) => CompactPlan::Immediate(op, lhs, *n),
                LoopTree::State => CompactPlan::InputRight(op, lhs),
                _ => CompactPlan::Binary(op, lhs, Box::new(custom_tree(b))),
            }
        }
    }
}
// Forward branches have a fixed-width relocation; backwards branches reuse
// the compact encoder's checked displacement. Neither is formally decoded yet.
fn near(m: &mut Native, opcode: &[u8]) -> usize {
    m.emit(opcode);
    let at = m.pos();
    m.emit(&[0; 4]);
    at
}
fn patch_near(m: &mut Native, at: usize, target: usize) -> Result<()> {
    let displacement = i32::try_from(target as i64 - (at as i64 + 4))?;
    m.code
        .get_mut(at..at + 4)
        .ok_or("E_CUSTOM_LOOP_BRANCH: bad relocation")?
        .copy_from_slice(&displacement.to_le_bytes());
    Ok(())
}

pub(crate) fn custom_loop_image(proof: &CheckedCustomLoop) -> Result<Vec<u8>> {
    custom_loop_plan_image(proof.count_limit(), proof.seed(), proof.step())
}
fn custom_loop_plan_image(limit: u64, seed: u64, step: &LoopStep) -> Result<Vec<u8>> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    m.emit(&[0x49, 0x89, 0xc0]); // R8 = countdown, never clobbered by body
    m.literal_rax(seed);
    m.emit(&[0x4d, 0x85, 0xc0]); // test r8,r8
    let done = near(&mut m, &[0x0f, 0x84]);
    let head = m.pos();
    m.emit(&[0x48, 0x89, 0xc7]); // RDI = previous state, immutable during expression
    match step {
        LoopStep::Assign(t) => m.body(&custom_tree(t))?,
        LoopStep::Choose(p, a, b) => {
            m.literal_rcx(*p);
            m.emit(&[0x48, 0x39, 0xc8]); // unsigned cmp rax,rcx
            let otherwise = near(&mut m, &[0x0f, 0x83]); // jae
            m.body(&custom_tree(a))?;
            let join = near(&mut m, &[0xe9]);
            let label = m.pos();
            patch_near(&mut m, otherwise, label)?;
            m.body(&custom_tree(b))?;
            let label = m.pos();
            patch_near(&mut m, join, label)?;
        }
    }
    m.emit(&[0x49, 0xff, 0xc8]); // dec r8, only if nonzero
    m.condition(5, head)?;
    let label = m.pos();
    patch_near(&mut m, done, label)?;
    m.write_u64()
}
// Both state registers are updated as one abstract transition. No runtime
// checks in the body: the admitted transfer is proved safe for both words.
fn pair_action(m: &mut Native, action: PairAction) {
    match action {
        PairAction::Hold => {}
        PairAction::Swap => m.emit(&[0x4d, 0x87, 0xd1]),
        PairAction::MoveLR(k) => {
            m.literal_rcx(k);
            m.emit(&[0x49, 0x29, 0xc9, 0x49, 0x01, 0xca]);
        }
        PairAction::MoveRL(k) => {
            m.literal_rcx(k);
            m.emit(&[0x49, 0x29, 0xca, 0x49, 0x01, 0xc9]);
        }
        PairAction::Reset(l, r) => {
            m.literal_rax(l);
            m.emit(&[0x49, 0x89, 0xc1]);
            m.literal_rax(r);
            m.emit(&[0x49, 0x89, 0xc2]);
        }
    }
}
pub(crate) fn pair_loop_image(proof: &CheckedPairLoop) -> Result<Vec<u8>> {
    pair_loop_plan_image(
        proof.count_limit(),
        proof.seed(),
        proof.step(),
        proof.projection(),
    )
}
fn pair_loop_plan_image(
    limit: u64,
    seed: (u64, u64),
    step: PairStep,
    projection: PairSide,
) -> Result<Vec<u8>> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    m.emit(&[0x49, 0x89, 0xc0]); // R8 countdown
    pair_action(&mut m, PairAction::Reset(seed.0, seed.1)); // R9 left, R10 right
    m.emit(&[0x4d, 0x85, 0xc0]);
    let done = near(&mut m, &[0x0f, 0x84]);
    let head = m.pos();
    match step {
        PairStep::Plain(action) => pair_action(&mut m, action),
        PairStep::Choose(side, pivot, a, b) => {
            m.literal_rcx(pivot);
            m.emit(match side {
                PairSide::Left => &[0x49, 0x39, 0xc9],
                PairSide::Right => &[0x49, 0x39, 0xca],
            });
            let otherwise = near(&mut m, &[0x0f, 0x83]);
            pair_action(&mut m, a);
            let join = near(&mut m, &[0xe9]);
            let label = m.pos();
            patch_near(&mut m, otherwise, label)?;
            pair_action(&mut m, b);
            let label = m.pos();
            patch_near(&mut m, join, label)?;
        }
    }
    m.emit(&[0x49, 0xff, 0xc8]);
    m.condition(5, head)?;
    let label = m.pos();
    patch_near(&mut m, done, label)?;
    m.emit(match projection {
        PairSide::Left => &[0x4c, 0x89, 0xc8],
        PairSide::Right => &[0x4c, 0x89, 0xd0],
    });
    m.write_u64()
}
/// Emit the restricted while profile. The returned ELF region is separately
/// decoded by Lean, including both backward edges of the nested variant.
pub(crate) fn while_image(proof: &CheckedWhile) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    while_plan_image(proof.limit(), proof.stride(), proof.batch())
}
fn while_plan_image(
    limit: u64,
    stride: u64,
    batch: u64,
) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    let start = m.pos();
    m.emit(&[0x45, 0x31, 0xc9]); // xor r9d,r9d: outer iteration count
    let outer = m.pos();
    m.emit(&[0x48, 0x85, 0xc0]); // test rax,rax
    let done = m.short(0x74);
    m.emit(&[0x49, 0xff, 0xc1]); // inc r9
    if batch > 1 {
        m.emit(&[0x41, 0xb8]); // mov r8d, batch
        m.emit(&u32::try_from(batch)?.to_le_bytes());
    }
    let inner = m.pos();
    let k = u32::try_from(stride)?.to_le_bytes();
    m.emit(&[0x48, 0x3d]);
    m.emit(&k); // cmp rax,k
    let zero = m.short(0x72);
    m.emit(&[0x48, 0x2d]);
    m.emit(&k); // sub rax,k
    let join = m.short(0xeb);
    m.patch_short(zero, m.pos())?;
    m.emit(&[0x31, 0xc0]); // saturation to zero
    m.patch_short(join, m.pos())?;
    if batch > 1 {
        m.emit(&[0x49, 0xff, 0xc8]); // dec r8
        m.condition(5, inner)?;
    }
    let again = m.short(0xeb);
    m.patch_short(again, outer)?;
    m.patch_short(done, m.pos())?;
    m.emit(&[0x4c, 0x89, 0xc8]); // mov rax,r9: return actual count
    let end = m.pos();
    let range = (tiny::ENTRY as usize + start)..(tiny::ENTRY as usize + end);
    Ok((m.write_u64()?, range))
}

/// Native M8.5 calculation region: allocate two stack slots, initialize,
/// load both branches, and share one release. The exact bytes are checked
/// independently by Lean; shared I/O is certified separately.
pub(crate) fn stack_image(proof: &CheckedStack) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    stack_plan_image(proof.plan())
}
fn stack_plan_image(p: StackPlan) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(p.limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    let start = m.pos();
    m.emit(&[0x48, 0x83, 0xec, 16]); // sub rsp,16
    m.emit(&[0x48, 0x89, 0x44, 0x24, StackSlot::First.offset()]);
    m.emit(&[0x48, 0x05]);
    m.emit(&u32::try_from(p.increment)?.to_le_bytes());
    m.emit(&[0x48, 0x89, 0x44, 0x24, StackSlot::Second.offset()]);
    m.emit(&[0x48, 0x8b, 0x44, 0x24, p.guard.offset()]);
    m.emit(&[0x48, 0x3d]);
    m.emit(&u32::try_from(p.pivot)?.to_le_bytes());
    let otherwise = m.short(0x73); // unsigned JAE
    m.emit(&[0x48, 0x8b, 0x44, 0x24, p.then_slot.offset()]);
    let join = m.short(0xeb);
    m.patch_short(otherwise, m.pos())?;
    m.emit(&[0x48, 0x8b, 0x44, 0x24, p.else_slot.offset()]);
    m.patch_short(join, m.pos())?;
    m.emit(&[0x48, 0x83, 0xc4, 16]); // add rsp,16
    let end = m.pos();
    Ok((
        m.write_u64()?,
        (tiny::ENTRY as usize + start)..(tiny::ENTRY as usize + end),
    ))
}
/// M8.6: actual variable-size owned frame and explicit RAX/RCX word
/// spills. The body and matched allocation/release are independently decoded.
pub(crate) fn frame_image(proof: &CheckedFrame) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    frame_plan_image(proof.limit(), proof.frame_bytes(), proof.ops())
}
fn frame_plan_image(
    limit: u64,
    frame: u8,
    ops: &[FrameOp],
) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    let start = m.pos();
    m.emit(&[0x48, 0x83, 0xec, frame, 0x31, 0xc9]); // allocate; xor ecx,ecx
    for op in ops {
        match *op {
            FrameOp::LoadA(d) => m.emit(&[0x48, 0x8b, 0x44, 0x24, d]),
            FrameOp::LoadC(d) => m.emit(&[0x48, 0x8b, 0x4c, 0x24, d]),
            FrameOp::StoreA(d) => m.emit(&[0x48, 0x89, 0x44, 0x24, d]),
            FrameOp::AddImmediate(k) => {
                m.emit(&[0x48, 0x05]);
                m.emit(&k.to_le_bytes());
            }
            FrameOp::AddC => m.emit(&[0x48, 0x01, 0xc8]),
            FrameOp::Literal(k) => {
                m.emit(&[0xb8]);
                m.emit(&k.to_le_bytes());
            }
        }
    }
    m.emit(&[0x48, 0x83, 0xc4, frame]);
    let end = m.pos();
    Ok((
        m.write_u64()?,
        (tiny::ENTRY as usize + start)..(tiny::ENTRY as usize + end),
    ))
}
/// M8.7/M8.8: direct Linux mmap/munmap ABI block emitter dispatching single-
/// mapping, multi-mapping conditional branch, and multi-mapping loop plans.
/// Every emitted ELF stays within the 512-byte IO1 compact envelope and is
/// independently decoded by Lean; kernel/CPU ABI remains trusted.
///
/// Topic: compact ELF emission
pub(crate) fn heap_image(proof: &CheckedHeap) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    match proof.plan() {
        HeapPlan::Single { increment } => heap_plan_image(proof.limit(), increment),
        HeapPlan::MultiBranch(plan) => multi_branch_plan_image(proof.limit(), plan),
        HeapPlan::MultiLoop(plan) => multi_loop_plan_image(proof.limit(), plan),
    }
}

/// Emit the M8.8 two-mapping conditional branching ELF (`<= 512` bytes) matching
/// `NiyamHeapMachine.encodeMultiBranchCore` byte-for-byte.
///
/// Topic: compact ELF emission
fn multi_branch_plan_image(
    limit: u64,
    p: MultiBranchPlan,
) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    let start = m.pos();
    let (call0, alloc_fail, call1, unwind_m0) = m.emit_multi_heap_allocs(p.pad0, p.pad1);
    if p.pivot <= 127 {
        m.emit(&[0x48, 0x83, 0xfb, p.pivot as u8]); // cmp rbx, imm8
    } else {
        m.emit(&[0x48, 0x81, 0xfb]); // cmp rbx, imm32
        m.emit(&p.pivot.to_le_bytes());
    }
    let else_jcc = m.short(0x73); // jae else_lbl
    m.emit_branch_arm(p.then_arm);
    let join_jmp = m.short(0xeb); // jmp join_lbl
    let else_pos = m.pos();
    m.patch_short(else_jcc, else_pos)?;
    m.emit_branch_arm(p.else_arm);
    let join_pos = m.pos();
    m.patch_short(join_jmp, join_pos)?;
    m.emit_multi_heap_epilogue(call0, alloc_fail, call1, unwind_m0)?;
    let end = m.pos();
    Ok((
        m.write_u64()?,
        (tiny::ENTRY as usize + start)..(tiny::ENTRY as usize + end),
    ))
}

/// Emit the M8.8 two-mapping bounded loop ELF (`<= 512` bytes) matching
/// `NiyamHeapMachine.encodeMultiLoopCore` byte-for-byte.
///
/// Topic: compact ELF emission
fn multi_loop_plan_image(
    limit: u64,
    p: MultiLoopPlan,
) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    let start = m.pos();
    let (call0, alloc_fail, call1, unwind_m0) = m.emit_multi_heap_allocs(p.pad0, p.pad1);
    m.emit(&[0x49, 0x89, 0xdc]); // mov r12, rbx (remaining iterations)
    if p.seed == 0 {
        m.emit(&[0x31, 0xc0]); // xor eax, eax
    } else {
        m.emit(&[0x6a, p.seed, 0x58]); // push seed; pop rax
    }
    m.emit(&[0x4d, 0x85, 0xe4]); // test r12, r12
    let loop_done = m.short(0x74); // jz post_off
    let loop_head = m.pos();
    m.emit(&[
        0x48, 0x83, 0xf8, p.pivot, // cmp rax, pivot
        0x73, 6, // jae loop_else
        0x48, 0x83, 0xc0, p.inc, // add rax, inc
        0xeb, 4, // jmp loop_step
        0x48, 0x83, 0xe8, p.dec, // sub rax, dec
        0x49, 0x89, 0x04, 0xc6, // mov [r14 + rax*8], rax
        0x49, 0xff, 0xcc, // dec r12
    ]);
    let loop_again = m.short(0x75); // jnz loop_head
    m.patch_short(loop_again, loop_head)?;
    let post_pos = m.pos();
    m.patch_short(loop_done, post_pos)?;
    m.emit(&[
        0x48, 0x8d, 0x50, p.k0, // lea rdx, [rax + k0]
        0x49, 0x89, 0x14, 0xc6, // mov [r14 + rax*8], rdx
        0x48, 0x8d, 0x53, p.k1, // lea rdx, [rbx + k1]
        0x49, 0x89, 0x14, 0xdf, // mov [r15 + rbx*8], rdx
        0x49, 0x8b, 0x04, 0xc6, // mov rax, [r14 + rax*8]
        0x49, 0x03, 0x04, 0xdf, // add rax, [r15 + rbx*8]
    ]);
    m.emit_multi_heap_epilogue(call0, alloc_fail, call1, unwind_m0)?;
    let end = m.pos();
    Ok((
        m.write_u64()?,
        (tiny::ENTRY as usize + start)..(tiny::ENTRY as usize + end),
    ))
}
fn heap_plan_image(limit: u64, k: u32) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    let mut m = Native::default();
    let fail = m.parse_u64()?;
    m.guard(
        &Code::Seq(
            Box::new(Code::Seq(
                Box::new(Code::Load(0)),
                Box::new(Code::Num(limit)),
            )),
            Box::new(Code::Binary(Op::Le)),
        ),
        fail,
    )?;
    let start = m.pos();
    m.emit(&[
        0x49, 0x89, 0xc4, // mov r12,rax
        0x4d, 0x89, 0xe5, 0x49, 0xff, 0xc5, 0x49, 0xc1, 0xe5, 3, // len=(n+1)*8
        0x31, 0xff, 0x4c, 0x89, 0xee, // addr=0,len=r13
        0xba, 3, 0, 0, 0, // PROT_READ|PROT_WRITE
        0x41, 0xba, 0x22, 0, 0, 0, // MAP_PRIVATE|MAP_ANONYMOUS
        0x49, 0xc7, 0xc0, 255, 255, 255, 255, // fd=-1
        0x45, 0x31, 0xc9, // offset=0
        0xb8, 9, 0, 0, 0, 0x0f, 5, // mmap
        0x48, 0x3d, 1, 0xf0, 255, 255, // cmp rax,-4095 (unsigned)
    ]);
    let alloc_fail = m.short(0x73); // Linux raw errno range
    m.emit(&[
        0x49, 0x89, 0xc6, // R14 base
        0x4d, 0x89, 0xe7, 0x49, 0xc1, 0xe7, 3, 0x4d, 0x01, 0xf7, // R15 = base+8*n
        0x4c, 0x89, 0xe0, 0x48, 0x05, // RAX=n+k
    ]);
    m.emit(&k.to_le_bytes());
    m.emit(&[
        0x49, 0x89, 0x07, // mov [r15],rax
        0x4d, 0x8b, 0x27, // mov r12,[r15] scalar survives munmap
        0x4c, 0x89, 0xf7, 0x4c, 0x89, 0xee, // same base/length
        0xb8, 11, 0, 0, 0, 0x0f, 5, // munmap
        0x48, 0x85, 0xc0, // test result
    ]);
    let release_fail = m.short(0x75);
    m.emit(&[0x4c, 0x89, 0xe0]); // return read value only on successful unmap
    let done = m.short(0xeb);
    m.patch_short(alloc_fail, m.pos())?;
    m.emit(&[0x6a, 3, 0x5f, 0x6a, 60, 0x58, 0x0f, 5]); // exit(3)
    m.patch_short(release_fail, m.pos())?;
    m.emit(&[0x6a, 4, 0x5f, 0x6a, 60, 0x58, 0x0f, 5]); // exit(4)
    m.patch_short(done, m.pos())?;
    let end = m.pos();
    Ok((
        m.write_u64()?,
        (tiny::ENTRY as usize + start)..(tiny::ENTRY as usize + end),
    ))
}
/// E3 bounded stream: machine core holds limit, divisor, root and square
/// in registers. Includes its own decoded runtime bound and failure exit.
pub(crate) fn stream_image(
    proof: &CheckedNativeStream,
) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    stream_plan_image(proof.limit(), proof.divisor())
}
fn stream_plan_image(limit: u32, divisor: u64) -> Result<(Vec<u8>, std::ops::Range<usize>)> {
    if divisor == 0 {
        return Err("E_STREAM_DIVISOR: zero divisor".into());
    }
    let mut m = Native::default();
    m.parse_u64()?;
    let start = m.pos();
    m.emit(&[0x48, 0x89, 0xc7, 0x41, 0xba]); // mov rdi,rax; mov r10d,limit
    m.emit(&limit.to_le_bytes());
    m.emit(&[0x4c, 0x39, 0xd7]); // cmp rdi,r10
    let reject = m.short(0x77); // ja reject
    m.emit(&[0x48, 0xb9]); // mov rcx,divisor
    m.emit(&divisor.to_le_bytes());
    m.emit(&[0x45, 0x31, 0xc0]); // xor r8d,r8d
    let head = m.pos();
    m.emit(&[0x49, 0x39, 0xf8]); // cmp r8,rdi
    let miss = m.short(0x73);
    m.emit(&[
        0x49, 0xff, 0xc0, // inc r8
        0x4c, 0x89, 0xc0, // mov rax,r8
        0x49, 0xf7, 0xe0, // mul r8, high word zero by bound
        0x49, 0x89, 0xc1, // mov r9,rax
        0x48, 0xf7, 0xf1, // div rcx
        0x48, 0x85, 0xd2, // test rdx,rdx
    ]);
    let again = m.short(0x75);
    m.patch_short(again, head)?;
    m.emit(&[0x4c, 0x89, 0xc8]); // mov rax,r9 (first matching square)
    let found = m.short(0xeb);
    m.patch_short(miss, m.pos())?;
    m.emit(&[0x31, 0xc0]); // zero sentinel, no positive root matched
    let empty = m.short(0xeb);
    m.patch_short(reject, m.pos())?;
    m.emit(&[0xbf, 2, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]); // exit(2); no stack access
    let end = m.pos();
    m.patch_short(found, end)?;
    m.patch_short(empty, end)?;
    Ok((
        m.write_u64()?,
        (tiny::ENTRY as usize + start)..(tiny::ENTRY as usize + end),
    ))
}

fn image_plan(guards: &[Code], plan: &CompactPlan) -> Result<Vec<u8>> {
    let mut native = Native::default();
    let fail = native.parse_u64()?;
    for guard in guards {
        native.guard(guard, fail)?;
    }
    // Identity already resides in RAX after admission, no body instructions.
    if !matches!(plan, CompactPlan::Input) {
        if has_input(plan) {
            native.emit(&[0x48, 0x89, 0xc7]); // mov rdi,rax
        }
        native.body(plan)?;
    }
    native.write_u64()
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::test_native::{execute, install};
    use niyam_proof::Scratch;
    use std::{fs, path::Path, process::Command};

    fn program(path: &Path, guards: &[Code], p: &CompactPlan) {
        install(path, &image_plan(guards, p).unwrap());
    }
    fn run(path: &Path, x: u64, y: u64) {
        let out = execute(Command::new(path).arg(x.to_string()));
        assert!(out.status.success(), "input {x}");
        assert_eq!(out.stdout, format!("{y}\n").as_bytes());
    }
    fn guard(op: Op, k: u64) -> Code {
        Code::Seq(
            Box::new(Code::Seq(Box::new(Code::Load(0)), Box::new(Code::Num(k)))),
            Box::new(Code::Binary(op)),
        )
    }

    #[test]
    fn loop_countdown_and_unsigned_constants() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-loop-native").unwrap();
        let path = temp.path().join("program");
        for p in [
            LoopPlan {
                limit: 100,
                seed: 7,
                pivot: 50,
                increment: 9,
                decrement: 40,
                bound: 100,
            },
            LoopPlan {
                limit: 100,
                seed: u32::MAX - 1,
                pivot: u32::MAX - 2,
                increment: 2,
                decrement: u32::MAX - 2,
                bound: u32::MAX,
            },
            LoopPlan {
                limit: 0,
                seed: 0,
                pivot: 0,
                increment: 0,
                decrement: 0,
                bound: 1,
            },
        ] {
            install(&path, &loop_plan_image(p).unwrap());
            for n in [0, 1, 2, 100] {
                if n > p.limit {
                    assert_eq!(
                        execute(Command::new(&path).arg(n.to_string()))
                            .status
                            .code(),
                        Some(2)
                    );
                    continue;
                }
                let mut x = u64::from(p.seed);
                for _ in 0..n {
                    x = if x < u64::from(p.pivot) {
                        x + u64::from(p.increment)
                    } else {
                        x - u64::from(p.decrement)
                    };
                }
                run(&path, n, x);
            }
        }
    }

    #[test]
    fn custom_loop_native_expression_boundaries() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-custom-native").unwrap();
        let path = temp.path().join("program");
        let t = LoopTree::Add(
            Box::new(LoopTree::Mul(
                Box::new(LoopTree::State),
                Box::new(LoopTree::Literal(0)),
            )),
            Box::new(LoopTree::Add(
                Box::new(LoopTree::Literal(u64::MAX - 1)),
                Box::new(LoopTree::Literal(1)),
            )),
        );
        install(
            &path,
            &custom_loop_plan_image(100, 3, &LoopStep::Assign(t)).unwrap(),
        );
        run(&path, 0, 3);
        run(&path, 1, u64::MAX);
        run(&path, 100, u64::MAX);
        // A long branch exercises near forward relocation and backward countdown.
        let mut long = LoopTree::Literal(0);
        for _ in 0..16 {
            long = LoopTree::Add(Box::new(long), Box::new(LoopTree::Literal(1u64 << 32)));
        }
        let step = LoopStep::Choose(1, long, LoopTree::Literal(0));
        install(&path, &custom_loop_plan_image(100, 0, &step).unwrap());
        run(&path, 1, 16u64 << 32);
        run(&path, 2, 0);
        run(&path, 99, 16u64 << 32);
        assert_eq!(
            execute(Command::new(&path).arg("101")).status.code(),
            Some(2)
        );
    }

    #[test]
    fn pair_loop_native_transitions() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-pair-native").unwrap();
        let path = temp.path().join("program");
        for projection in [PairSide::Left, PairSide::Right] {
            {
                let (side, pivot) = (PairSide::Left, 50);
                let step =
                    PairStep::Choose(side, pivot, PairAction::MoveRL(3), PairAction::MoveLR(7));
                install(
                    &path,
                    &pair_loop_plan_image(100, (20, 80), step, projection).unwrap(),
                );
                let (mut l, mut r) = (20, 80);
                for n in 0..=100 {
                    run(&path, n, if projection == PairSide::Left { l } else { r });
                    if l < pivot {
                        l += 3;
                        r -= 3;
                    } else {
                        l -= 7;
                        r += 7;
                    }
                }
            }
            let step = PairStep::Choose(
                PairSide::Right,
                50,
                PairAction::MoveLR(3),
                PairAction::MoveRL(7),
            );
            install(
                &path,
                &pair_loop_plan_image(100, (80, 20), step, projection).unwrap(),
            );
            run(&path, 10, 50);
            for action in [
                PairAction::Hold,
                PairAction::Swap,
                PairAction::Reset(1, u64::MAX - 1),
            ] {
                install(
                    &path,
                    &pair_loop_plan_image(100, (u64::MAX, 0), PairStep::Plain(action), projection)
                        .unwrap(),
                );
                run(
                    &path,
                    0,
                    if projection == PairSide::Left {
                        u64::MAX
                    } else {
                        0
                    },
                );
                let (l, r) = match action {
                    PairAction::Hold => (u64::MAX, 0),
                    PairAction::Swap => (0, u64::MAX),
                    _ => (1, u64::MAX - 1),
                };
                run(&path, 1, if projection == PairSide::Left { l } else { r });
            }
        }
    }

    #[test]
    fn while_native_matches_independent_reference() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-while-native").unwrap();
        let path = temp.path().join("program");
        for (k, b) in [(1, 1), (3, 1), (7, 4), (10000000, 1000)] {
            let (image, range) = while_plan_image(100, k, b).unwrap();
            assert_eq!(range.len(), if b == 1 { 34 } else { 45 });
            install(&path, &image);
            for n in 0..=100 {
                run(&path, n, n.div_ceil(k * b));
            }
        }
    }

    #[test]
    fn stack_locals_native_boundaries() {
        let tmp = Scratch::create(&std::env::temp_dir(), "niyam-stack-native").unwrap();
        let path = tmp.path().join("program");
        for guard in [StackSlot::First, StackSlot::Second] {
            for then_slot in [StackSlot::First, StackSlot::Second] {
                for else_slot in [StackSlot::First, StackSlot::Second] {
                    let p = StackPlan {
                        limit: u64::MAX - 1,
                        increment: 1,
                        pivot: 10,
                        guard,
                        then_slot,
                        else_slot,
                    };
                    let (image, region) = stack_plan_image(p).unwrap();
                    assert_eq!(region.len(), 49);
                    install(&path, &image);
                    for n in [0, 1, 8, 9, 10, 11, u64::MAX - 1] {
                        let val = |s| if s == StackSlot::First { n } else { n + 1 };
                        run(
                            &path,
                            n,
                            val(if val(guard) < 10 {
                                then_slot
                            } else {
                                else_slot
                            }),
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn variable_frames_native_spills() {
        let tmp = Scratch::create(&std::env::temp_dir(), "niyam-frame-native").unwrap();
        let path = tmp.path().join("program");
        for slots in 1..=8u8 {
            let mut ops = vec![FrameOp::StoreA(0)];
            for j in 1..slots {
                ops.extend([
                    FrameOp::LoadA((j - 1) * 8),
                    FrameOp::LoadC(0),
                    FrameOp::AddC,
                    FrameOp::StoreA(j * 8),
                ]);
            }
            ops.push(FrameOp::LoadA((slots - 1) * 8));
            let (image, _) = frame_plan_image(100, slots * 8, &ops).unwrap();
            install(&path, &image);
            for n in [0, 1, 37, 100] {
                run(&path, n, n * u64::from(slots));
            }
        }
    }

    #[test]
    fn dynamic_heap_native_bounds() {
        let tmp = Scratch::create(&std::env::temp_dir(), "niyam-heap-native").unwrap();
        let path = tmp.path().join("program");
        for (limit, k) in [(31, 0), (1048575, 7), (1048575, 2147483647)] {
            let (image, region) = heap_plan_image(limit, k).unwrap();
            assert_eq!(region.len(), 121);
            install(&path, &image);
            for n in [0, 1, limit] {
                run(&path, n, n + u64::from(k));
            }
            let out = execute(Command::new(&path).arg((limit + 1).to_string()));
            assert_eq!(out.status.code(), Some(2));
            assert!(out.stdout.is_empty());
        }
    }

    /// Verify native Linux x86-64 execution parity across boundary inputs for
    /// M8.8 multi-mapping conditional branch and bounded loop ELFs.
    ///
    /// Topic: tests
    #[test]
    fn dynamic_multi_heap_branch_and_loop_native_bounds() {
        let tmp = Scratch::create(&std::env::temp_dir(), "niyam-multi-heap-native").unwrap();
        let path = tmp.path().join("program");
        let branch = MultiBranchPlan {
            pad0: 2,
            pad1: 2,
            pivot: 16,
            then_arm: BranchArmPlan {
                idx0: HeapIndex::Const(0),
                k0: 5,
                idx1: HeapIndex::InputPlus(0),
                k1: 9,
            },
            else_arm: BranchArmPlan {
                idx0: HeapIndex::InputPlus(0),
                k0: 3,
                idx1: HeapIndex::Const(1),
                k1: 12,
            },
        };
        let (image, region) = multi_branch_plan_image(1023, branch).unwrap();
        assert!(image.len() <= 512, "multi-branch ELF {} > 512", image.len());
        assert!(region.len() <= 190);
        install(&path, &image);
        for n in [0, 1, 15, 16, 17, 1023] {
            run(&path, n, branch.eval(n).unwrap());
        }
        let out = execute(Command::new(&path).arg("1024"));
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());

        let loop_plan = MultiLoopPlan {
            pad0: 16,
            pad1: 2,
            seed: 0,
            lo: 0,
            hi: 15,
            pivot: 8,
            inc: 1,
            dec: 1,
            k0: 5,
            k1: 7,
        };
        let (image, region) = multi_loop_plan_image(1023, loop_plan).unwrap();
        assert!(image.len() <= 512, "multi-loop ELF {} > 512", image.len());
        assert!(region.len() <= 190);
        install(&path, &image);
        for n in [0, 1, 7, 8, 9, 25, 1023] {
            run(&path, n, loop_plan.eval(n).unwrap());
        }
        let out = execute(Command::new(&path).arg("1024"));
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }

    #[test]
    fn native_stream_boundaries_and_reference() {
        let tmp = Scratch::create(&std::env::temp_dir(), "niyam-stream-native").unwrap();
        let path = tmp.path().join("program");
        for (limit, d) in [
            (0, 1),
            (100, 1),
            (100, 9),
            (100, 17),
            (100, 9999),
            (3333, 9999),
            (100, u64::MAX),
            (u32::MAX, 1),
        ] {
            let (image, region) = stream_plan_image(limit, d).unwrap();
            assert_eq!(region.len(), 73);
            install(&path, &image);
            for n in [0, 1, 2, 10, 100, 3332, 3333, u64::from(limit)]
                .into_iter()
                .filter(|&n| n <= u64::from(limit))
            {
                let expected = (1..=n)
                    .map(|i| i * i)
                    .find(|v| v.is_multiple_of(d))
                    .unwrap_or(0);
                run(&path, n, expected);
            }
            let rejected = execute(Command::new(&path).arg((u64::from(limit) + 1).to_string()));
            assert_eq!(rejected.status.code(), Some(2));
            assert!(rejected.stdout.is_empty());
        }
    }

    // Direct opcode differential tests (test-only unproved plans) also
    // exercise machine-word boundary encodings that source proofs restrict.
    #[test]
    fn selected_opcodes_and_immediate_widths() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-compact-opcodes").unwrap();
        let path = temp.path().join("program");
        for n in [
            0,
            1,
            127,
            128,
            255,
            32768,
            i32::MAX as u64,
            2147483648,
            u32::MAX as u64,
            4294967296,
            u64::MAX - 128,
            u64::MAX - 127,
            u64::MAX,
        ] {
            program(&path, &[], &CompactPlan::Literal(n));
            run(&path, 1, n);
            for op in [Op::Add, Op::Sub, Op::Mul] {
                let p = CompactPlan::Immediate(op, Box::new(CompactPlan::Input), n);
                program(&path, &[], &p);
                for x in [0u64, 3, u64::MAX] {
                    let expected = match op {
                        Op::Add => x.wrapping_add(n),
                        Op::Sub => x.wrapping_sub(n),
                        Op::Mul => x.wrapping_mul(n),
                        _ => unreachable!(),
                    };
                    run(&path, x, expected);
                }
            }
        }
        // Ensure noncommutative operand order and nested spill preservation.
        let p = CompactPlan::Binary(
            Op::Sub,
            Box::new(CompactPlan::InputRight(
                Op::Mul,
                Box::new(CompactPlan::Input),
            )),
            Box::new(CompactPlan::Binary(
                Op::Add,
                Box::new(CompactPlan::Immediate(
                    Op::Mul,
                    Box::new(CompactPlan::Input),
                    3,
                )),
                Box::new(CompactPlan::Immediate(
                    Op::Add,
                    Box::new(CompactPlan::Input),
                    2,
                )),
            )),
        );
        program(&path, &[], &p);
        for x in [0u64, 7, 41, u64::MAX] {
            run(
                &path,
                x,
                x.wrapping_mul(x)
                    .wrapping_sub(x.wrapping_mul(3).wrapping_add(x.wrapping_add(2))),
            );
        }
    }

    #[test]
    fn decimal_io_native_roundtrip_boundaries() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-io-reference").unwrap();
        let path = temp.path().join("program");
        program(&path, &[], &CompactPlan::Input);
        let mut values = vec![0, 1, u64::MAX, u64::MAX - 1];
        for pow in 1..=19 {
            let n = 10u64.pow(pow);
            values.extend([n - 1, n, n + 1]);
        }
        let mut random = 0x5136_2048_aca7_b339u64;
        for _ in 0..128 {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            values.push(random);
        }
        for n in values {
            run(&path, n, n);
            let padded = format!("{n:020}");
            let out = execute(Command::new(&path).arg(padded));
            assert!(out.status.success());
            assert_eq!(out.stdout, format!("{n}\n").as_bytes());
        }
        for arg in [
            "18446744073709551616",
            "99999999999999999999",
            "184467440737095516150",
            "000000000000000000000",
            "00000000000000000000x",
            "1\n",
            "1\t",
            "0x01",
            "18446744073709551620",
            "018446744073709551615",
        ] {
            let out = execute(Command::new(&path).arg(arg));
            assert_eq!(out.status.code(), Some(2), "{arg:?}");
            assert!(out.stdout.is_empty());
        }
    }

    #[test]
    #[ignore = "requires pinned Lean: independent pre-publication adapter check"]
    fn decimal_io_mutated_emitter_bytes_fail_proof() {
        let original = image_plan(&[], &CompactPlan::Input).unwrap();
        assert_eq!(original.len(), 317);
        let cert = niyam_proof::check_compact_io(&original).unwrap();
        assert!(cert.contains("theorem exact_io_decode"));
        assert!(cert.contains("theorem printer_ok"));
        let parser = tiny::ENTRY as usize;
        let printer = original.len() - 64;
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-io-bad-printer").unwrap();
        let path = temp.path().join("program");
        // Corrupt the ADD DL,48 instruction before a bundle is published.
        let mut bad = original.clone();
        bad[printer + 25] = 49;
        crate::test_native::install(&path, &bad);
        let out = execute(Command::new(&path).arg("42"));
        assert!(out.status.success());
        assert_eq!(out.stdout, b"53\n");
        assert_eq!(
            niyam_proof::check_compact_io(&bad).unwrap_err().code,
            "E_PROOF_REJECTED"
        );
        for (offset, byte) in [
            (parser + 14, 3),    // argc
            (parser + 40, 21),   // digit count
            (parser + 45, 47),   // ASCII subtraction
            (parser + 58, 198),  // overflow branch displacement
            (printer + 16, 9),   // decimal divisor
            (printer + 11, 13),  // newline
            (printer + 35, 237), // backwards branch
            (printer + 44, 2),   // write syscall
            (24, 177),           // ELF entry
        ] {
            let mut changed = original.clone();
            assert_ne!(changed[offset], byte);
            changed[offset] = byte;
            assert_eq!(
                niyam_proof::check_compact_io(&changed).unwrap_err().code,
                "E_PROOF_REJECTED",
                "offset {offset}"
            );
        }
    }

    #[test]
    fn minimal_library_admission_and_output_faults() {
        let temp = Scratch::create(&std::env::temp_dir(), "niyam-compact-guards").unwrap();
        let path = temp.path().join("program");
        program(&path, &[], &CompactPlan::Input);
        for x in [0, 1, 10, u64::MAX] {
            run(&path, x, x);
        }
        for args in [
            vec![],
            vec![""],
            vec!["-1"],
            vec!["+1"],
            vec!["1x"],
            vec!["١"],
            vec![" 1"],
            vec!["1", "2"],
            vec!["18446744073709551616"],
            vec!["000000000000000000001"],
        ] {
            let out = execute(Command::new(&path).args(args));
            assert_eq!(out.status.code(), Some(2));
            assert!(out.stdout.is_empty());
        }
        let out = execute(Command::new(&path).arg("00000000000000000001"));
        assert_eq!(out.stdout, b"1\n");
        if let Ok(full) = fs::OpenOptions::new().write(true).open("/dev/full") {
            let status = execute(Command::new(&path).arg("42").stdout(full)).status;
            assert_eq!(status.code(), Some(1));
        }
        for op in [Op::Eq, Op::Lt, Op::Le, Op::Gt, Op::Ge] {
            for k in [0, 127, 128, 2147483648, u64::MAX] {
                program(&path, &[guard(op, k)], &CompactPlan::Input);
                for x in [0, 127, 128, 2147483648, u64::MAX] {
                    let ok = match op {
                        Op::Eq => x == k,
                        Op::Lt => x < k,
                        Op::Le => x <= k,
                        Op::Gt => x > k,
                        Op::Ge => x >= k,
                        _ => unreachable!(),
                    };
                    let out = execute(Command::new(&path).arg(x.to_string()));
                    assert_eq!(
                        out.status.code(),
                        Some(if ok { 0 } else { 2 }),
                        "{op:?} {x} {k}"
                    );
                    if ok {
                        assert_eq!(out.stdout, format!("{x}\n").as_bytes());
                    } else {
                        assert!(out.stdout.is_empty());
                    }
                }
            }
        }
        // Enough guards to force a near backward failure branch.
        let mut guards = (0..12).map(|_| guard(Op::Ge, 0)).collect::<Vec<_>>();
        guards.push(guard(Op::Lt, 10));
        program(&path, &guards, &CompactPlan::Input);
        run(&path, 9, 9);
        let out = execute(Command::new(&path).arg("10"));
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
}

#[cfg(test)]
mod portable_heap_tests;
