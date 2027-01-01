//! Portable M8.8 compact ELF layout, safe-Rust x86-64 instruction/syscall
//! parity, and Lean 4.19.0 end-to-end certificate replay tests.
use super::*;

/// Sample M8.8 multi-mapping conditional branch program used to certify emitted ELFs.
///
/// Topic: tests
const MULTI_BRANCH_SRC: &str = r#"fn main(n: U64) -> U64
    requires n <= 1023
    ensures result <= 2068
{
    let a0 = alloc_words(n + 2);
    let b0 = alloc_words(n + 2);
    let a1 = move(a0);
    let b1 = move(b0);
    let out = if n < 16 {
        let a2 = write_word(a1, 0, n + 5);
        let b2 = write_word(b1, n, n + 9);
        let ba = borrow_shared(a2);
        let va = read_word(ba, 0);
        let ea = end_borrow(ba);
        let vb = read_word(b2, n);
        let fa = free(a2);
        let fb = free(b2);
        va + vb
    } else {
        let a2 = write_word(a1, n, n + 3);
        let b2 = write_word(b1, 1, n + 11);
        let bm = borrow_mut(b2);
        let wm = write_word(bm, 1, n + 12);
        let vb = read_word(bm, 1);
        let eb = end_borrow(bm);
        let va = read_word(a2, n);
        let fa = free(a2);
        let fb = free(b2);
        va + vb
    };
    out
}
"#;

/// Sample M8.8 multi-mapping bounded loop program used to certify emitted ELFs.
///
/// Topic: tests
const MULTI_LOOP_SRC: &str = r#"fn main(n: U64) -> U64
    requires n <= 1023
    ensures result <= 1050
{
    let a0 = alloc_words(n + 16);
    let b0 = alloc_words(n + 2);
    let a1 = move(a0);
    let b1 = move(b0);
    let idx = repeat_verified(n, 0, state >= 0 && state <= 15, if state < 8 { state + 1 } else { state - 1 });
    let a2 = write_word(a1, idx, idx + 5);
    let b2 = write_word(b1, n, n + 7);
    let ba = borrow_shared(a2);
    let va = read_word(ba, idx);
    let ea = end_borrow(ba);
    let vb = read_word(b2, n);
    let fa = free(a2);
    let fb = free(b2);
    va + vb
}
"#;

/// Verify portable deterministic compact ELF layout, 512-byte IO1 budget
/// compliance, and reference parity for M8.8 multi-mapping branch and loop
/// emitters on both Windows and Linux hosts.
///
/// Topic: tests
#[test]
fn portable_m8_8_elf_layout_and_size_budget() {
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
    let (b_img, b_core) = multi_branch_plan_image(1023, branch).unwrap();
    assert_eq!(&b_img[..4], b"\x7fELF");
    assert!(
        (317..=512).contains(&b_img.len()),
        "multi-branch ELF len {} out of IO1 range 317..=512",
        b_img.len()
    );
    assert_eq!(b_img, multi_branch_plan_image(1023, branch).unwrap().0);
    assert!(b_core.start >= tiny::ENTRY as usize + 77);
    assert!(b_core.end + 64 <= b_img.len());
    assert_eq!(branch.eval(0), Some(14));
    assert_eq!(branch.eval(15), Some(44));
    assert_eq!(branch.eval(16), Some(47));

    let lp = MultiLoopPlan {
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
    let (l_img, l_core) = multi_loop_plan_image(1023, lp).unwrap();
    assert_eq!(&l_img[..4], b"\x7fELF");
    assert!(
        (317..=512).contains(&l_img.len()),
        "multi-loop ELF len {} out of IO1 range 317..=512",
        l_img.len()
    );
    assert_eq!(l_img, multi_loop_plan_image(1023, lp).unwrap().0);
    assert!(l_core.start >= tiny::ENTRY as usize + 77);
    assert!(l_core.end + 64 <= l_img.len());
    assert_eq!(lp.eval(0), Some(12));
    assert_eq!(lp.eval(8), Some(28));
    assert_eq!(lp.eval(9), Some(28));
}

/// Fault injection schedule for the x86-64 ELF ABI test simulator.
///
/// Topic: tests
#[derive(Clone, Copy, Default)]
struct FaultPlan {
    fail_mmap_call: Option<usize>,
    fail_munmap_call: Option<usize>,
}

/// Result returned by executing a raw compact ELF binary inside the
/// deterministic x86-64 instruction/syscall verifier.
///
/// Topic: tests
#[derive(Debug)]
struct SimResult {
    exit_code: u64,
    stdout: Vec<u8>,
    live_mappings: usize,
    mmap_calls: usize,
    munmap_calls: usize,
    entry_rsp: u64,
    exit_rsp: u64,
}

/// Decoded ModRM/REX operand metadata passed between `SimCpu` helpers.
///
/// Topic: tests
#[derive(Clone, Copy)]
struct RexOp {
    w: bool,
    sub: u8,
    reg: usize,
    dst: usize,
    ea: Option<u64>,
}

/// Minimal deterministic safe-Rust x86-64 CPU + Linux syscall state for
/// verifying emitted compact ELF binaries byte-by-byte without `unsafe`.
///
/// Topic: tests
struct SimCpu<'a> {
    elf: &'a [u8],
    r: [u64; 16],
    zf: bool,
    cf: bool,
    rip: usize,
    stack: Vec<u8>,
    arg_mem: Vec<u8>,
    mappings: std::collections::BTreeMap<u64, Vec<u8>>,
    next_mmap_base: u64,
    mmap_calls: usize,
    munmap_calls: usize,
    stdout: Vec<u8>,
    entry_rsp: u64,
    faults: FaultPlan,
}
impl<'a> SimCpu<'a> {
    /// Simulated user stack virtual base address.
    ///
    /// Topic: tests
    const STACK_BASE: u64 = 0x7fff_0000;
    /// Simulated user stack allocation size in bytes (64 KiB).
    ///
    /// Topic: tests
    const STACK_SIZE: usize = 65536;
    /// Simulated argv string page virtual base address.
    ///
    /// Topic: tests
    const ARG_BASE: u64 = 0x7ffe_0000;

    /// Initialize a fresh x86-64 process image at `e_entry = 176` with Linux
    /// initial stack layout (`[rsp]=argc`, `[rsp+16]=argv[1]`).
    ///
    /// Topic: tests
    fn new(elf: &'a [u8], argv1: Option<&str>, faults: FaultPlan) -> Self {
        assert_eq!(&elf[..4], b"\x7fELF");
        let entry = u64::from_le_bytes(elf[24..32].try_into().unwrap()) as usize;
        assert_eq!(entry, tiny::ENTRY as usize);
        let entry_rsp = Self::STACK_BASE + Self::STACK_SIZE as u64 - 256;
        let mut cpu = Self {
            elf,
            r: [0u64; 16],
            zf: false,
            cf: false,
            rip: entry,
            stack: vec![0u8; Self::STACK_SIZE],
            arg_mem: vec![0u8; 4096],
            mappings: std::collections::BTreeMap::new(),
            next_mmap_base: 0x1000_0000,
            mmap_calls: 0,
            munmap_calls: 0,
            stdout: Vec::new(),
            entry_rsp,
            faults,
        };
        cpu.r[4] = entry_rsp;
        let argc = if argv1.is_some() { 2 } else { 1 };
        cpu.write_u64(entry_rsp, argc);
        if let Some(arg) = argv1 {
            let bytes = arg.as_bytes();
            cpu.arg_mem[..bytes.len()].copy_from_slice(bytes);
            cpu.arg_mem[bytes.len()] = 0;
            cpu.write_u64(entry_rsp + 16, Self::ARG_BASE);
        }
        cpu
    }

    /// Read one byte from `arg_mem` or `stack`, panicking on unmapped access.
    ///
    /// Topic: tests
    fn read_byte(&self, addr: u64) -> u8 {
        if (Self::ARG_BASE..Self::ARG_BASE + self.arg_mem.len() as u64).contains(&addr) {
            self.arg_mem[(addr - Self::ARG_BASE) as usize]
        } else if (Self::STACK_BASE..Self::STACK_BASE + self.stack.len() as u64).contains(&addr) {
            self.stack[(addr - Self::STACK_BASE) as usize]
        } else {
            panic!("byte read from unmapped address {addr:#x}")
        }
    }

    /// Write one byte to `stack`, panicking on out-of-stack writes.
    ///
    /// Topic: tests
    fn write_byte(&mut self, addr: u64, val: u8) {
        assert!(
            (Self::STACK_BASE..Self::STACK_BASE + self.stack.len() as u64).contains(&addr),
            "byte write outside stack: {addr:#x}"
        );
        self.stack[(addr - Self::STACK_BASE) as usize] = val;
    }

    /// Read a little-endian `u64` from `stack` or a live `mmap` region,
    /// panicking on any out-of-bounds or unmapped access.
    ///
    /// Topic: tests
    fn read_u64(&self, addr: u64) -> u64 {
        if (Self::STACK_BASE..Self::STACK_BASE + self.stack.len() as u64).contains(&addr) {
            let off = (addr - Self::STACK_BASE) as usize;
            return u64::from_le_bytes(self.stack[off..off + 8].try_into().unwrap());
        }
        for (&base, buf) in &self.mappings {
            if addr >= base && addr + 8 <= base + buf.len() as u64 {
                let off = (addr - base) as usize;
                return u64::from_le_bytes(buf[off..off + 8].try_into().unwrap());
            }
        }
        panic!("u64 read from unmapped or out-of-bounds address {addr:#x}");
    }

    /// Write a little-endian `u64` to `stack` or a live `mmap` region,
    /// panicking on any out-of-bounds or unmapped access.
    ///
    /// Topic: tests
    fn write_u64(&mut self, addr: u64, val: u64) {
        if (Self::STACK_BASE..Self::STACK_BASE + self.stack.len() as u64).contains(&addr) {
            let off = (addr - Self::STACK_BASE) as usize;
            self.stack[off..off + 8].copy_from_slice(&val.to_le_bytes());
            return;
        }
        for (&base, buf) in &mut self.mappings {
            if addr >= base && addr + 8 <= base + buf.len() as u64 {
                let off = (addr - base) as usize;
                buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
                return;
            }
        }
        panic!("u64 write to unmapped or out-of-bounds address {addr:#x}");
    }

    /// Evaluate an unsigned x86-64 condition code (`cc` 2..=7).
    ///
    /// Topic: tests
    fn cc_taken(&self, cc: u8) -> bool {
        match cc {
            2 => self.cf,
            3 => !self.cf,
            4 => self.zf,
            5 => !self.zf,
            6 => self.cf || self.zf,
            7 => !self.cf && !self.zf,
            _ => panic!("unsupported jcc {cc}"),
        }
    }

    /// Execute Linux x86-64 `mmap(9)` syscall with optional fault injection.
    ///
    /// Topic: tests
    fn sys_mmap(&mut self) {
        assert_eq!(self.r[7], 0);
        assert_eq!(self.r[2], 3);
        assert_eq!(self.r[10], 0x22);
        assert_eq!(self.r[8], u64::MAX);
        assert_eq!(self.r[9], 0);
        assert!(self.r[6] > 0 && self.r[6].is_multiple_of(8));
        let call_idx = self.mmap_calls;
        self.mmap_calls += 1;
        if self.faults.fail_mmap_call == Some(call_idx) {
            self.r[0] = (-12i64) as u64;
        } else {
            let base = self.next_mmap_base;
            let len = usize::try_from(self.r[6]).unwrap();
            let stride = self.r[6].div_ceil(4096) * 4096 + 4096;
            self.next_mmap_base += stride;
            self.mappings.insert(base, vec![0u8; len]);
            self.r[0] = base;
        }
    }

    /// Execute Linux x86-64 `munmap(11)` syscall checking exact base/length.
    ///
    /// Topic: tests
    fn sys_munmap(&mut self) {
        let base = self.r[7];
        let len = usize::try_from(self.r[6]).unwrap();
        let call_idx = self.munmap_calls;
        self.munmap_calls += 1;
        let buf = self
            .mappings
            .get(&base)
            .unwrap_or_else(|| panic!("munmap unknown base {base:#x}"));
        assert_eq!(buf.len(), len, "munmap length mismatch");
        if self.faults.fail_munmap_call == Some(call_idx) {
            self.r[0] = (-22i64) as u64;
        } else {
            self.mappings.remove(&base);
            self.r[0] = 0;
        }
    }

    /// Dispatch Linux x86-64 `write(1)`, `mmap(9)`, `munmap(11)`, or `exit(60)`.
    ///
    /// Topic: tests
    fn exec_syscall(&mut self) -> Option<SimResult> {
        self.r[1] = 0xdead_beef_cafe_0001;
        self.r[11] = 0xdead_beef_cafe_0002;
        match self.r[0] {
            1 => {
                assert_eq!(self.r[7], 1);
                for i in 0..self.r[2] {
                    let b = self.read_byte(self.r[6] + i);
                    self.stdout.push(b);
                }
                self.r[0] = self.r[2];
                None
            }
            9 => {
                self.sys_mmap();
                None
            }
            11 => {
                self.sys_munmap();
                None
            }
            60 => Some(SimResult {
                exit_code: self.r[7],
                stdout: std::mem::take(&mut self.stdout),
                live_mappings: self.mappings.len(),
                mmap_calls: self.mmap_calls,
                munmap_calls: self.munmap_calls,
                entry_rsp: self.entry_rsp,
                exit_rsp: self.r[4],
            }),
            other => panic!("unexpected syscall {other}"),
        }
    }

    /// Decode ModRM (+ optional SIB/displacement) and return `(ea, next_pos)`.
    ///
    /// Topic: tests
    fn decode_ea(&self, modrm: u8, rx: usize, rb: usize, mut pos: usize) -> (Option<u64>, usize) {
        let md = modrm >> 6;
        if md == 3 {
            return (None, pos);
        }
        let rm_low = (modrm & 7) as usize;
        let base_val = if rm_low == 4 {
            let sib = self.elf[pos];
            pos += 1;
            let scale = 1u64 << (sib >> 6);
            let idx_low = ((sib >> 3) & 7) as usize;
            let base_low = (sib & 7) as usize;
            let idx_val = if idx_low == 4 && rx == 0 {
                0
            } else {
                self.r[rx + idx_low]
            };
            self.r[rb + base_low].wrapping_add(idx_val.wrapping_mul(scale))
        } else {
            self.r[rb + rm_low]
        };
        let disp: i64 = match md {
            0 => 0,
            1 => {
                let d = self.elf[pos] as i8 as i64;
                pos += 1;
                d
            }
            2 => {
                let d = i32::from_le_bytes(self.elf[pos..pos + 4].try_into().unwrap()) as i64;
                pos += 4;
                d
            }
            _ => unreachable!(),
        };
        (Some(base_val.wrapping_add(disp as u64)), pos)
    }

    /// Execute REX register/memory ALU operations (`add`, `sub`, `xor`, `cmp`, `test`).
    ///
    /// Topic: tests
    fn step_rex_alu(&mut self, op: u8, rop: RexOp) {
        match op {
            0x01 | 0x03 => {
                let (target, rhs) = if op == 0x01 {
                    (rop.dst, self.r[rop.reg])
                } else {
                    (rop.reg, self.read_u64(rop.ea.unwrap()))
                };
                let (res, carry) = self.r[target].overflowing_add(rhs);
                self.r[target] = res;
                self.cf = carry;
                self.zf = res == 0;
            }
            0x29 | 0x39 => {
                let (res, borrow) = self.r[rop.dst].overflowing_sub(self.r[rop.reg]);
                if op == 0x29 {
                    self.r[rop.dst] = res;
                }
                self.cf = borrow;
                self.zf = res == 0;
            }
            0x31 => {
                if rop.w {
                    self.r[rop.dst] ^= self.r[rop.reg];
                    self.zf = self.r[rop.dst] == 0;
                } else {
                    let v = (self.r[rop.dst] as u32) ^ (self.r[rop.reg] as u32);
                    self.r[rop.dst] = u64::from(v);
                    self.zf = v == 0;
                }
                self.cf = false;
            }
            0x85 => {
                let v = if rop.w {
                    self.r[rop.dst] & self.r[rop.reg]
                } else {
                    u64::from((self.r[rop.dst] as u32) & (self.r[rop.reg] as u32))
                };
                self.zf = v == 0;
                self.cf = false;
            }
            _ => unreachable!(),
        }
    }

    /// Execute REX immediate instructions (`0x81`, `0x83`, `0xc1`, `0xc7`),
    /// returning the advanced instruction offset.
    ///
    /// Topic: tests
    fn step_rex_imm(&mut self, op: u8, rop: RexOp, mut pos: usize) -> usize {
        match op {
            0x81 => {
                let imm =
                    i32::from_le_bytes(self.elf[pos..pos + 4].try_into().unwrap()) as i64 as u64;
                pos += 4;
                assert_eq!(rop.sub, 7);
                let (res, borrow) = self.r[rop.dst].overflowing_sub(imm);
                self.cf = borrow;
                self.zf = res == 0;
            }
            0x83 => {
                let imm = self.elf[pos] as i8 as i64 as u64;
                pos += 1;
                self.step_rex_83(rop, imm);
            }
            0xc1 => {
                let sh = self.elf[pos] & 63;
                pos += 1;
                assert_eq!(rop.sub, 4);
                self.r[rop.dst] <<= sh;
            }
            0xc7 => {
                self.r[rop.dst] =
                    i32::from_le_bytes(self.elf[pos..pos + 4].try_into().unwrap()) as i64 as u64;
                pos += 4;
            }
            _ => unreachable!(),
        }
        pos
    }

    /// Execute REX `0x83` immediate ALU/compare (`add`, `sub`, `cmp`).
    ///
    /// Topic: tests
    fn step_rex_83(&mut self, rop: RexOp, imm: u64) {
        let lhs = if let Some(addr) = rop.ea {
            self.read_u64(addr)
        } else if rop.w {
            self.r[rop.dst]
        } else {
            u64::from(self.r[rop.dst] as u32)
        };
        match rop.sub {
            0 => {
                let (res, carry) = lhs.overflowing_add(imm);
                self.r[rop.dst] = res;
                self.cf = carry;
                self.zf = res == 0;
            }
            5 => {
                let (res, borrow) = lhs.overflowing_sub(imm);
                self.r[rop.dst] = res;
                self.cf = borrow;
                self.zf = res == 0;
            }
            7 => {
                let (res, borrow) = if rop.w || rop.ea.is_some() {
                    lhs.overflowing_sub(imm)
                } else {
                    let (v, b) = (lhs as u32).overflowing_sub(imm as u32);
                    (u64::from(v), b)
                };
                self.cf = borrow;
                self.zf = res == 0;
            }
            other => panic!("unsupported REX 0x83 /{other}"),
        }
    }

    /// Execute REX memory/unary instructions (`mov`, `lea`, `mul`/`div`, `inc`/`dec`).
    ///
    /// Topic: tests
    fn step_rex_mem_unary(&mut self, op: u8, rop: RexOp) {
        match op {
            0x89 => match rop.ea {
                Some(addr) => self.write_u64(addr, self.r[rop.reg]),
                None if rop.w => self.r[rop.dst] = self.r[rop.reg],
                None => self.r[rop.dst] = u64::from(self.r[rop.reg] as u32),
            },
            0x8b => self.r[rop.reg] = self.read_u64(rop.ea.unwrap()),
            0x8d => self.r[rop.reg] = rop.ea.unwrap(),
            0xf7 => self.step_rex_f7(rop.sub, self.r[rop.dst]),
            0xff => self.step_rex_ff(rop.sub, rop.dst, rop.w),
            _ => unreachable!(),
        }
    }

    /// Execute REX `0xf7` unsigned `mul` (`/4`) or `div` (`/6`).
    ///
    /// Topic: tests
    fn step_rex_f7(&mut self, sub: u8, src: u64) {
        match sub {
            4 => {
                let prod = u128::from(self.r[0]) * u128::from(src);
                self.r[0] = prod as u64;
                self.r[2] = (prod >> 64) as u64;
                self.cf = self.r[2] != 0;
            }
            6 => {
                let num = (u128::from(self.r[2]) << 64) | u128::from(self.r[0]);
                self.r[0] = (num / u128::from(src)) as u64;
                self.r[2] = (num % u128::from(src)) as u64;
            }
            other => panic!("unsupported 0xf7 /{other}"),
        }
    }

    /// Execute REX `0xff` `inc` (`/0`) or `dec` (`/1`).
    ///
    /// Topic: tests
    fn step_rex_ff(&mut self, sub: u8, dst: usize, w: bool) {
        match sub {
            0 => {
                self.r[dst] = if w {
                    self.r[dst].wrapping_add(1)
                } else {
                    u64::from((self.r[dst] as u32).wrapping_add(1))
                };
                self.zf = self.r[dst] == 0;
            }
            1 => {
                self.r[dst] = self.r[dst].wrapping_sub(1);
                self.zf = self.r[dst] == 0;
            }
            other => panic!("unsupported 0xff /{other}"),
        }
    }

    /// Decode and dispatch a REX-prefixed ModRM instruction.
    ///
    /// Topic: tests
    fn step_rex_modrm(&mut self, rex: u8, op: u8) {
        let rr = usize::from((rex & 4) != 0) * 8;
        let rx = usize::from((rex & 2) != 0) * 8;
        let rb = usize::from((rex & 1) != 0) * 8;
        let modrm = self.elf[self.rip + 2];
        let (ea, pos) = self.decode_ea(modrm, rx, rb, self.rip + 3);
        let rop = RexOp {
            w: (rex & 8) != 0,
            sub: (modrm >> 3) & 7,
            reg: rr + ((modrm >> 3) & 7) as usize,
            dst: rb + (modrm & 7) as usize,
            ea,
        };
        let next_pos = match op {
            0x01 | 0x03 | 0x29 | 0x31 | 0x39 | 0x85 => {
                self.step_rex_alu(op, rop);
                pos
            }
            0x81 | 0x83 | 0xc1 | 0xc7 => self.step_rex_imm(op, rop, pos),
            0x89 | 0x8b | 0x8d | 0xf7 | 0xff => {
                self.step_rex_mem_unary(op, rop);
                pos
            }
            other => panic!("unsupported REX {rex:#x} op {other:#x} at {}", self.rip),
        };
        self.rip = next_pos;
    }

    /// Execute a REX-prefixed instruction starting at `self.rip`.
    ///
    /// Topic: tests
    fn step_rex(&mut self, rex: u8) {
        let rb = usize::from((rex & 1) != 0) * 8;
        let op = self.elf[self.rip + 1];
        match op {
            0x58..=0x5f => {
                self.r[rb + (op - 0x58) as usize] = self.read_u64(self.r[4]);
                self.r[4] += 8;
                self.rip += 2;
            }
            0x90..=0x97 => {
                self.r.swap(0, rb + (op - 0x90) as usize);
                self.rip += 2;
            }
            0x05 | 0x3d => {
                let imm =
                    i32::from_le_bytes(self.elf[self.rip + 2..self.rip + 6].try_into().unwrap())
                        as i64 as u64;
                let (res, flag) = if op == 0x05 {
                    let (v, c) = self.r[0].overflowing_add(imm);
                    self.r[0] = v;
                    (v, c)
                } else {
                    self.r[0].overflowing_sub(imm)
                };
                self.cf = flag;
                self.zf = res == 0;
                self.rip += 6;
            }
            0x0f if self.elf[self.rip + 2] == 0x95 => {
                assert_eq!(self.elf[self.rip + 3], 0xc7);
                self.r[7] = (self.r[7] & !0xff) | u64::from(!self.zf);
                self.rip += 4;
            }
            0xba => {
                self.r[rb + (op - 0xb8) as usize] = u64::from(u32::from_le_bytes(
                    self.elf[self.rip + 2..self.rip + 6].try_into().unwrap(),
                ));
                self.rip += 6;
            }
            _ => self.step_rex_modrm(rex, op),
        }
    }

    /// Execute a two-byte `0x0f` opcode (`syscall`, `movzx`, or near `jcc`).
    ///
    /// Topic: tests
    fn step_0f(&mut self) -> Option<SimResult> {
        match self.elf[self.rip + 1] {
            0x05 => {
                let out = self.exec_syscall();
                self.rip += 2;
                out
            }
            0xb6 => {
                assert_eq!(self.elf[self.rip + 2], 0x16);
                self.r[2] = u64::from(self.read_byte(self.r[6]));
                self.rip += 3;
                None
            }
            0x80..=0x8f => {
                let cc = self.elf[self.rip + 1] - 0x80;
                let d = i32::from_le_bytes(self.elf[self.rip + 2..self.rip + 6].try_into().unwrap())
                    as isize;
                self.rip = if self.cc_taken(cc) {
                    (self.rip as isize + 6 + d) as usize
                } else {
                    self.rip + 6
                };
                None
            }
            other => panic!("unsupported 0x0f {other:#x} at {}", self.rip),
        }
    }

    /// Execute non-REX control-flow and stack opcodes (`jmp`, `call`, `ret`,
    /// short `jcc`, `push`, `pop`).
    ///
    /// Topic: tests
    fn step_ctrl_stack(&mut self, b0: u8) {
        match b0 {
            0xeb => {
                let d = self.elf[self.rip + 1] as i8 as isize;
                self.rip = (self.rip as isize + 2 + d) as usize;
            }
            0xe8 => {
                let d = i32::from_le_bytes(self.elf[self.rip + 1..self.rip + 5].try_into().unwrap())
                    as isize;
                self.r[4] -= 8;
                self.write_u64(self.r[4], (self.rip + 5) as u64);
                self.rip = (self.rip as isize + 5 + d) as usize;
            }
            0xc3 => {
                let ret = self.read_u64(self.r[4]) as usize;
                self.r[4] += 8;
                self.rip = ret;
            }
            0x70..=0x7f => {
                let d = self.elf[self.rip + 1] as i8 as isize;
                self.rip = if self.cc_taken(b0 - 0x70) {
                    (self.rip as isize + 2 + d) as usize
                } else {
                    self.rip + 2
                };
            }
            0x6a => {
                let imm = self.elf[self.rip + 1] as i8 as i64 as u64;
                self.r[4] -= 8;
                self.write_u64(self.r[4], imm);
                self.rip += 2;
            }
            0x50..=0x57 => {
                self.r[4] -= 8;
                self.write_u64(self.r[4], self.r[(b0 - 0x50) as usize]);
                self.rip += 1;
            }
            0x58..=0x5f => {
                self.r[(b0 - 0x58) as usize] = self.read_u64(self.r[4]);
                self.r[4] += 8;
                self.rip += 1;
            }
            _ => unreachable!(),
        }
    }

    /// Execute non-REX 32-bit/8-bit ALU and move opcodes (`0x31`, `0x80`,
    /// `0x83`, `0x84`, `0x88`, `0x89`, `0xb8..=0xbf`, `0xc6`).
    ///
    /// Topic: tests
    fn step_scalar_op(&mut self, b0: u8) {
        match b0 {
            0x31 => {
                let modrm = self.elf[self.rip + 1];
                assert_eq!(modrm >> 6, 3);
                let dst = (modrm & 7) as usize;
                let src = ((modrm >> 3) & 7) as usize;
                let v = (self.r[dst] as u32) ^ (self.r[src] as u32);
                self.r[dst] = u64::from(v);
                self.zf = v == 0;
                self.cf = false;
                self.rip += 2;
            }
            0x80 => {
                assert_eq!(self.elf[self.rip + 1], 0xc2);
                let v = (self.r[2] as u8).wrapping_add(self.elf[self.rip + 2]);
                self.r[2] = (self.r[2] & !0xff) | u64::from(v);
                self.rip += 3;
            }
            0x83 => {
                let modrm = self.elf[self.rip + 1];
                let dst = (modrm & 7) as usize;
                let imm = self.elf[self.rip + 2] as i8 as i32 as u32;
                let (res, borrow) = (self.r[dst] as u32).overflowing_sub(imm);
                if ((modrm >> 3) & 7) == 5 {
                    self.r[dst] = u64::from(res);
                } else {
                    assert_eq!((modrm >> 3) & 7, 7);
                }
                self.cf = borrow;
                self.zf = res == 0;
                self.rip += 3;
            }
            0x84 => {
                assert_eq!(self.elf[self.rip + 1], 0xd2);
                self.zf = (self.r[2] as u8) == 0;
                self.cf = false;
                self.rip += 2;
            }
            0x88 => {
                assert_eq!(self.elf[self.rip + 1], 0x16);
                self.write_byte(self.r[6], self.r[2] as u8);
                self.rip += 2;
            }
            0x89 => {
                assert_eq!(self.elf[self.rip + 1], 0xc7);
                self.r[7] = u64::from(self.r[0] as u32);
                self.rip += 2;
            }
            0xb8..=0xbf => {
                self.r[(b0 - 0xb8) as usize] = u64::from(u32::from_le_bytes(
                    self.elf[self.rip + 1..self.rip + 5].try_into().unwrap(),
                ));
                self.rip += 5;
            }
            0xc6 => {
                assert_eq!(self.elf[self.rip + 1], 0x06);
                self.write_byte(self.r[6], self.elf[self.rip + 2]);
                self.rip += 3;
            }
            _ => unreachable!(),
        }
    }

    /// Execute one instruction at `self.rip`, returning `Some(SimResult)` on `exit`.
    ///
    /// Topic: tests
    fn step(&mut self) -> Option<SimResult> {
        let b0 = self.elf[self.rip];
        match b0 {
            0xeb | 0xe8 | 0xc3 | 0x70..=0x7f | 0x6a | 0x50..=0x57 | 0x58..=0x5f => {
                self.step_ctrl_stack(b0);
            }
            0x31 | 0x80 | 0x83 | 0x84 | 0x88 | 0x89 | 0xb8..=0xbf | 0xc6 => {
                self.step_scalar_op(b0);
            }
            0x0f => return self.step_0f(),
            0x40..=0x4f => self.step_rex(b0),
            other => panic!("unsupported opcode {other:#x} at {}", self.rip),
        }
        None
    }

    /// Run bounded instruction simulation up to 200,000 steps until `exit`.
    ///
    /// Topic: tests
    fn run(mut self) -> SimResult {
        for _ in 0..200_000 {
            if let Some(res) = self.step() {
                return res;
            }
        }
        panic!("x86-64 ELF simulation exceeded step bound");
    }
}

/// Execute a compact ELF image via `SimCpu` and return its exit status,
/// stdout bytes, and syscall/mapping counts.
///
/// Topic: tests
fn simulate_compact_elf(elf: &[u8], argv1: Option<&str>, faults: FaultPlan) -> SimResult {
    SimCpu::new(elf, argv1, faults).run()
}

/// Verify M8.8 MultiBranch ELF instruction parity across valid inputs,
/// rejected inputs, first-mmap failure, second-mmap partial unwind, unwind
/// munmap failure, and normal munmap failure.
///
/// Topic: tests
#[test]
fn portable_m8_8_branch_elf_instruction_and_syscall_parity() {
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
    let (b_elf, _) = multi_branch_plan_image(1023, branch).unwrap();
    for n in [0u64, 1, 15, 16, 17, 1023] {
        let res = simulate_compact_elf(&b_elf, Some(&n.to_string()), FaultPlan::default());
        assert_eq!(res.exit_code, 0, "branch n={n}");
        assert_eq!(
            res.stdout,
            format!("{}\n", branch.eval(n).unwrap()).as_bytes()
        );
        assert_eq!(res.live_mappings, 0);
        assert_eq!(res.mmap_calls, 2);
        assert_eq!(res.munmap_calls, 2);
        assert_eq!(res.exit_rsp + 32, res.entry_rsp);
    }
    for bad in [None, Some(""), Some("1024"), Some("-1")] {
        let res = simulate_compact_elf(&b_elf, bad, FaultPlan::default());
        assert_eq!(res.exit_code, 2);
        assert!(res.stdout.is_empty());
        assert_eq!(res.mmap_calls, 0);
        assert_eq!(res.live_mappings, 0);
    }
    let f0 = simulate_compact_elf(
        &b_elf,
        Some("5"),
        FaultPlan {
            fail_mmap_call: Some(0),
            fail_munmap_call: None,
        },
    );
    assert_eq!(
        (
            f0.exit_code,
            f0.mmap_calls,
            f0.munmap_calls,
            f0.live_mappings
        ),
        (3, 1, 0, 0)
    );
    assert!(f0.stdout.is_empty());
    let f1 = simulate_compact_elf(
        &b_elf,
        Some("5"),
        FaultPlan {
            fail_mmap_call: Some(1),
            fail_munmap_call: None,
        },
    );
    assert_eq!(
        (
            f1.exit_code,
            f1.mmap_calls,
            f1.munmap_calls,
            f1.live_mappings
        ),
        (3, 2, 1, 0)
    );
    assert!(f1.stdout.is_empty());
    let f1u = simulate_compact_elf(
        &b_elf,
        Some("5"),
        FaultPlan {
            fail_mmap_call: Some(1),
            fail_munmap_call: Some(0),
        },
    );
    assert_eq!(f1u.exit_code, 4);
    assert!(f1u.stdout.is_empty());
    for fail_u in [0usize, 1] {
        let fr = simulate_compact_elf(
            &b_elf,
            Some("20"),
            FaultPlan {
                fail_mmap_call: None,
                fail_munmap_call: Some(fail_u),
            },
        );
        assert_eq!(fr.exit_code, 4, "branch fail_munmap={fail_u}");
        assert!(fr.stdout.is_empty());
    }
}

/// Verify M8.8 MultiLoop and M8.7 Single ELF instruction parity across
/// normal iterations, boundary inputs, and second-mmap unwind cleanup.
///
/// Topic: tests
#[test]
fn portable_m8_8_loop_and_single_elf_instruction_parity() {
    let lp = MultiLoopPlan {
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
    let (l_elf, _) = multi_loop_plan_image(1023, lp).unwrap();
    for n in [0u64, 1, 7, 8, 9, 25, 1023] {
        let res = simulate_compact_elf(&l_elf, Some(&n.to_string()), FaultPlan::default());
        assert_eq!(res.exit_code, 0, "loop n={n}");
        assert_eq!(res.stdout, format!("{}\n", lp.eval(n).unwrap()).as_bytes());
        assert_eq!(res.live_mappings, 0);
        assert_eq!(res.mmap_calls, 2);
        assert_eq!(res.munmap_calls, 2);
        assert_eq!(res.exit_rsp + 32, res.entry_rsp);
    }
    let lf1 = simulate_compact_elf(
        &l_elf,
        Some("12"),
        FaultPlan {
            fail_mmap_call: Some(1),
            fail_munmap_call: None,
        },
    );
    assert_eq!(
        (lf1.exit_code, lf1.munmap_calls, lf1.live_mappings),
        (3, 1, 0)
    );
    assert!(lf1.stdout.is_empty());

    let (s_elf, _) = heap_plan_image(1048575, 7).unwrap();
    for n in [0u64, 1, 512, 1048575] {
        let res = simulate_compact_elf(&s_elf, Some(&n.to_string()), FaultPlan::default());
        assert_eq!(res.exit_code, 0, "single n={n}");
        assert_eq!(res.stdout, format!("{}\n", n + 7).as_bytes());
        assert_eq!(res.live_mappings, 0);
    }
}

/// Build an M8.8 proof and compact ELF image, asserting the 512-byte IO1 bound.
///
/// Topic: tests
fn build_m8_8_checked_image(
    label: &str,
    src: &str,
) -> (niyam_proof::CheckedHeap, Vec<u8>, std::ops::Range<usize>) {
    let proof =
        niyam_proof::check_heap(src).unwrap_or_else(|e| panic!("{label} check_heap failed: {e}"));
    let (image, core) =
        heap_image(&proof).unwrap_or_else(|e| panic!("{label} heap_image failed: {e}"));
    assert!(
        image.len() <= 512,
        "{label} ELF length {} exceeds 512",
        image.len()
    );
    (proof, image, core)
}

/// Replay positive heap/IO/size certificates and three IO1 bit-flip tamper cases
/// sequentially against pinned Lean with zero nested threads.
///
/// Topic: tests
fn assert_m8_8_positive_and_io_tamper(label: &str, src: &str) {
    let (proof, image, core) = build_m8_8_checked_image(label, src);
    let heap_cert = proof
        .certify(&image[core])
        .unwrap_or_else(|e| panic!("{label} certify failed: {e}"));
    assert!(heap_cert.contains("exact_heap_decode"));
    let io_cert = niyam_proof::check_compact_io(&image)
        .unwrap_or_else(|e| panic!("{label} check_compact_io failed: {e}"));
    assert!(io_cert.contains("exact_io_decode"));
    let size_cert = niyam_proof::check_binary_size(&image, 512)
        .unwrap_or_else(|e| panic!("{label} check_binary_size failed: {e}"));
    assert!(size_cert.contains("program_ok"));
    for pos in [16usize, 180, image.len() - 10] {
        let mut bad_elf = image.clone();
        bad_elf[pos] ^= 1;
        assert!(
            niyam_proof::check_compact_io(&bad_elf).is_err(),
            "{label}: mutated IO1 byte at {pos} must fail closed"
        );
    }
}

/// Replay four core bit-flip tamper cases sequentially against pinned Lean.
///
/// Topic: tests
fn assert_m8_8_core_tamper(label: &str, src: &str) {
    let (proof, image, core) = build_m8_8_checked_image(label, src);
    let core_bytes = &image[core];
    for offset in [0usize, 5, core_bytes.len() / 2, core_bytes.len() - 5] {
        let mut bad_core = core_bytes.to_vec();
        bad_core[offset] ^= 1;
        assert!(
            proof.certify(&bad_core).is_err(),
            "{label}: mutated core byte at {offset} must fail closed"
        );
    }
}

/// Certify the emitted M8.8 multi-branch ELF positive, size, and IO1 tamper gates.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn m8_8_branch_elf_positive_and_io_tamper() {
    assert_m8_8_positive_and_io_tamper("multi-branch", MULTI_BRANCH_SRC);
}

/// Verify the emitted M8.8 multi-branch ELF rejects all four core bit flips.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn m8_8_branch_elf_core_tamper() {
    assert_m8_8_core_tamper("multi-branch", MULTI_BRANCH_SRC);
}

/// Certify the emitted M8.8 multi-loop ELF positive, size, and IO1 tamper gates.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn m8_8_loop_elf_positive_and_io_tamper() {
    assert_m8_8_positive_and_io_tamper("multi-loop", MULTI_LOOP_SRC);
}

/// Verify the emitted M8.8 multi-loop ELF rejects all four core bit flips.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn m8_8_loop_elf_core_tamper() {
    assert_m8_8_core_tamper("multi-loop", MULTI_LOOP_SRC);
}

/// Verify compact input direct-ELF64 images (`input_add` and nested register
/// spill `(x + 1) * (x + 2)`) pass independent ELF64 layout checks, rebuild
/// deterministically, produce exact outputs on valid inputs, and fail closed
/// with exit code 2 on malformed, overflowing, empty, missing, and
/// out-of-precondition decimal `argv` inputs on all host platforms.
///
/// Topic: tests
#[test]
fn portable_compact_input_argv_and_spill_parity() {
    let add_src = include_str!("../../../../examples/input_add.nym");
    let add_proof = niyam_proof::prepare_compact_input(add_src).unwrap();
    let add_elf = image(&add_proof).unwrap();
    assert_eq!(add_elf.len(), 333);
    assert_eq!(add_elf, image(&add_proof).unwrap());
    niyam_proof::validate_direct_elf64(&add_elf, 333).unwrap();
    for (arg, expected) in [
        ("0", "1\n"),
        ("41", "42\n"),
        ("18446744073709551614", "18446744073709551615\n"),
    ] {
        let res = simulate_compact_elf(&add_elf, Some(arg), FaultPlan::default());
        assert_eq!(res.exit_code, 0, "add arg={arg}");
        assert_eq!(res.stdout, expected.as_bytes());
    }
    for bad in [
        None,
        Some(""),
        Some("-1"),
        Some("1x"),
        Some(" 42"),
        Some("18446744073709551615"),
        Some("18446744073709551616"),
        Some("99999999999999999999"),
        Some("000000000000000000001"),
    ] {
        let res = simulate_compact_elf(&add_elf, bad, FaultPlan::default());
        assert_eq!(res.exit_code, 2, "expected exit(2) for bad argv {bad:?}");
        assert!(res.stdout.is_empty(), "unexpected stdout for {bad:?}");
    }

    let spill_src = "fn main(x: U64) -> U64 requires x <= 100 { (x + 1) * (x + 2) }";
    let spill_proof = niyam_proof::prepare_compact_input(spill_src).unwrap();
    let spill_elf = image(&spill_proof).unwrap();
    niyam_proof::validate_direct_elf64(&spill_elf, 512).unwrap();
    assert_eq!(spill_elf, image(&spill_proof).unwrap());
    for x in [0u64, 41, 100] {
        let res = simulate_compact_elf(&spill_elf, Some(&x.to_string()), FaultPlan::default());
        assert_eq!(res.exit_code, 0, "spill x={x}");
        assert_eq!(res.stdout, format!("{}\n", (x + 1) * (x + 2)).as_bytes());
    }
    let bad_spill = simulate_compact_elf(&spill_elf, Some("101"), FaultPlan::default());
    assert_eq!(bad_spill.exit_code, 2);
    assert!(bad_spill.stdout.is_empty());
}

/// Verify `CheckedCompactInput::certify_bytes` accepts exact compact ELF64
/// images (including nested register spills) and rejects mutated guard bounds,
/// mutated body instructions, and mutated ELF headers fail-closed under pinned Lean.
///
/// Topic: tests
#[test]
#[ignore = "requires pinned Lean"]
fn compact_input_certify_bytes_rejects_mutated_guard_and_body() {
    let add_src = include_str!("../../../../examples/input_add.nym");
    let add_proof = niyam_proof::prepare_compact_input(add_src).unwrap();
    let add_elf = image(&add_proof).unwrap();
    let cert = add_proof.certify_bytes(&add_elf).unwrap();
    assert!(cert.contains("theorem compact_bytes_exact"));
    assert!(cert.contains("theorem compact_machine_ok"));

    // Mutate guard immediate (offset 253..257 is `48 83 f8 ff`: cmp rax, -1).
    let mut bad_guard = add_elf.clone();
    assert_eq!(&bad_guard[253..257], &[0x48, 0x83, 0xf8, 0xff]);
    bad_guard[256] = 0xfe;
    assert_eq!(
        add_proof.certify_bytes(&bad_guard).unwrap_err().code,
        "E_PROOF_REJECTED"
    );

    // Mutate body immediate (`48 83 c0 01`: add rax, 1 -> add rax, 2).
    let body_pos = add_elf[253..add_elf.len() - 64]
        .windows(4)
        .position(|w| w == [0x48, 0x83, 0xc0, 0x01])
        .unwrap()
        + 253;
    let mut bad_body = add_elf.clone();
    bad_body[body_pos + 3] = 0x02;
    assert_eq!(
        add_proof.certify_bytes(&bad_body).unwrap_err().code,
        "E_PROOF_REJECTED"
    );

    // Mutate ELF machine type (EM_X86_64 -> ARM).
    let mut bad_hdr = add_elf.clone();
    bad_hdr[18] = 40;
    assert_eq!(
        add_proof.certify_bytes(&bad_hdr).unwrap_err().code,
        "E_ELF_LAYOUT"
    );

    // Nested register-spill expression certifies cleanly too.
    let spill_proof = niyam_proof::prepare_compact_input(
        "fn main(x: U64) -> U64 requires x <= 100 { (x + 1) * (x + 2) }",
    )
    .unwrap();
    let spill_elf = image(&spill_proof).unwrap();
    let spill_cert = spill_proof.certify_bytes(&spill_elf).unwrap();
    assert!(spill_cert.contains("theorem compact_machine_ok"));
}
