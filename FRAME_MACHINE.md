# M8.6 — generalized bounded native word frames and logical leases (experimental)

This opt-in profile (`build-frame-machine` / `verify-frame-machine`) extends
M8.5's two-slot frame to 1–8 owned `U64` word slots (8–64 bytes) and at most
16 total bindings including `move` transfers. Direct ELF64 emission,
independent ELF64 layout checks, Lean `4.19.0` proof checking
(`proofs/FrameMachine.lean` + IO1 `proofs/NativeIO.lean`), and
`verify-frame-machine` replay run deterministically across Windows, macOS, and
Linux hosts using canonical LF serialization (`niyam-frame-machine-v2`).
Executing the emitted ELF64 binary requires Linux x86-64. Unproved M8.9
general calls are **not** assumed.

```niyam
fn main(n: U64) -> U64
    requires n <= 1000000
    ensures result <= 3000017
{
    let first = n;
    let second = borrow(first) + 7;
    let renamed = move(first);
    let combined = borrow(second) + borrow(renamed);
    let extra = combined + 3;
    let total = extra + second;
    total
}
```

One unary `U64` `main`, first local equals input. Remaining immutable locals
may be a `U32` literal, a read of any live local, sum of two live locals,
addition of a nonnegative signed-32-bit immediate to a live local, or
`move(local)`. Final result is a live local directly or through `borrow(local)`.
Precondition and postcondition are literal upper bounds, and all binding names
are unique even after `move`. `move(x)` transfers the logical lease of the same
physical slot without copying and revokes `x`; `borrow(x)` is a non-escaping
immutable value read. No mutable borrows, pointers, heap allocations, loops,
or M8.9 general calls are admitted.

## Declared x86-64 instruction subset and ELF64 invariants

- **ELF64 layout (`0..176`) and IO1 adapters (`176..253`, last 64 bytes):**
  validated by `niyam_proof::validate_direct_elf64` (magic, `ELFCLASS64`,
  `ELFDATA2LSB`, `ET_DYN`, `EM_X86_64`, `e_entry = 176`, single non-WX RX
  `PT_LOAD`, non-executable RW `PT_GNU_STACK`, 317..=512 bytes) and
  `proofs/NativeIO.lean` (`io.lean`).
- **Modeled core registers and frame (`253..len-64` core slice):** `pc`, `rax`,
  `rcx`, `rsp`, and an owned 8..=64-byte aligned stack frame (`1..=8` disjoint
  8-byte slots). Flags are not read by this branch-free core.
- **Modeled frame-core instructions:** `sub rsp, frame_bytes`, `xor ecx, ecx`,
  `mov [rsp+disp], rax`, `mov rax, [rsp+disp]`, `mov rcx, [rsp+disp]`,
  `add rax, imm32`, `add rax, rcx`, `mov eax, imm32`, and
  `add rsp, frame_bytes`.
- **Out-of-subset rejection:** any opcode, register, control-flow branch, or
  displacement outside the allocated 8-byte aligned slots fails decoding in
  `proofs/FrameMachine.lean` (`E_PROOF_REJECTED`).

## Proof boundary and TCB

`proofs/FrameMachine.lean` checks **12** generic named theorems completely
axiom-free under pinned Lean `4.19.0`. Lean independently evaluates the lease
plan (rejecting use-after-move), symbolically evaluates the body plan to match
the source expression with checked interval upper bounds, and proves a finite
safe machine-step trace over the decoded bytes showing every load is
initialized, aligned, and in-frame, arithmetic never overflows, and `rsp`/frame
ownership are restored/revoked on exit.

Explicitly **in the TCB**:

- The Linux kernel ELF loader, virtual memory, exclusive mapped/writable/
  aligned stack backing for `rsp`, and `write`/`exit` syscall ABI.
- Process `argv`/`envp` delivery and unmodeled parser/printer block boundaries
  in `NativeIO.lean` (see [NATIVE_IO.md](NATIVE_IO.md)).
- CPU microarchitecture and x86-64 ISA conformance beyond the modeled subset,
  and fidelity of the hand-written `FrameMachine.lean` model to hardware.
- Rust-side source-to-plan lowering, admission guard emission before the core
  slice, and the emitter-supplied core slice range.
- Pinned Lean `4.19.0`, Rust toolchain, filesystem, and host OS.

Frame bytes are not zeroized. Full ELF byte regeneration rejects executable or
manifest tampering on `verify-frame-machine`. No general allocator, arbitrary
Rust interop, heap ownership, or M8.9 general calls claim is made.

## Reproduce

```sh
export NIYAM_LEAN=/path/to/pinned/lean
cargo build --release --locked -p niyam-cli
bundle=$(target/release/niyam build-frame-machine examples/frame_locals.nym 512)
target/release/niyam verify-frame-machine "$bundle" 512
# On Linux x86-64:
"$bundle/program" 49
# 164
```

Run `NIYAM_LEAN=/path/to/lean bash benchmarks/frame-machine-size.sh` to
reproduce both measured fixtures, including a maximum-`U64` output.
