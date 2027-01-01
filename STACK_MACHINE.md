# M8.5 — bounded two-slot stack-memory core (experimental)

The opt-in `build-stack-machine` and `verify-stack-machine` commands admit a
restricted unary `U64` source shape with two distinct immutable stack locals,
not a general-purpose stack allocator, general M8.9 calls, or native heap.
Direct ELF64 emission, independent ELF64 layout checks, Lean `4.19.0` proof
checking (`proofs/StackMachine.lean` + IO1 `proofs/NativeIO.lean`), and
`verify-stack-machine` replay run deterministically across Windows, macOS, and
Linux hosts using canonical LF serialization (`niyam-stack-machine-v2`).
Executing the emitted ELF64 binary requires Linux x86-64.

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result <= 10000003
{
    let saved = n;
    let raised = saved + 3;
    if saved < 50 { raised } else { saved }
}
```

One unary `U64` `main`, two distinct immutable locals (first equals the input;
second equals first plus a nonnegative signed-32-bit literal), a comparison of
either local against a nonnegative signed-32-bit literal, and either local
returned from each arm. Input bound plus increment must fit `U64`, and the
postcondition bound must cover both arms. No additional bindings, recursion,
arbitrary pointers, user-directed offsets, loops, or M8.9 calls are admitted.

## Declared x86-64 instruction subset and ELF64 invariants

- **ELF64 layout (`0..176`) and IO1 adapters (`176..253`, last 64 bytes):**
  validated by `niyam_proof::validate_direct_elf64` (magic, `ELFCLASS64`,
  `ELFDATA2LSB`, `ET_DYN`, `EM_X86_64`, `e_entry = 176`, single non-WX RX
  `PT_LOAD`, non-executable RW `PT_GNU_STACK`, 317..=512 bytes) and
  `proofs/NativeIO.lean` (`io.lean`).
- **Modeled core registers, flags, and stack frame (49 bytes):** `pc`, `rax`,
  `rsp`, `cf`, `zf`, and an owned 16-byte stack frame containing two disjoint
  8-byte slots at `[rsp+0]` and `[rsp+8]`.
- **Modeled stack-core instructions:** `sub rsp, 16`, `mov [rsp+0], rax`,
  `add rax, imm32`, `mov [rsp+8], rax`, `mov rax, [rsp+0|8]`,
  `cmp rax, imm32`, forward `jae rel8` / `jmp rel8`, and `add rsp, 16`.
- **Out-of-subset rejection:** any opcode, register, flag, or displacement
  outside `{0, 8}` fails decoding in `proofs/StackMachine.lean`
  (`E_PROOF_REJECTED`).

## Machine-core proof and TCB boundary

`proofs/StackMachine.lean` checks **16** generic named theorems completely
axiom-free under pinned Lean `4.19.0`. The partial instruction model tracks
live frame ownership and per-slot initialization, requiring live/initialized
slots for loads and live/in-bounds aligned 8-byte writes for stores. The
source-bound theorem proves a finite safe trace for every admitted input and
non-wrapping aligned frame base, returning the mathematical result on both
conditional arms, restoring `rsp`, and revoking frame ownership on exit.
Negative Lean tests reject use-before-init, access/release after cleanup,
duplicate allocation, and out-of-frame displacements.

Explicitly **in the TCB**:

- The Linux kernel ELF loader, virtual memory, and initial mapped/writable/
  aligned/exclusive stack region backing `rsp`, plus the `write`/`exit` syscall
  ABI.
- Process `argv`/`envp` delivery and unmodeled parser/printer block boundaries
  in `NativeIO.lean` (see [NATIVE_IO.md](NATIVE_IO.md)).
- CPU microarchitecture and x86-64 ISA conformance beyond the modeled subset,
  and fidelity of the hand-written `StackMachine.lean` model to hardware.
- Rust-side source-to-plan lowering (`CheckedStack::plan`), admission guard
  emission before the core slice, and the emitter-supplied core slice range.
- Pinned Lean `4.19.0`, Rust toolchain, filesystem, and host OS.

Stack bytes are not zeroized on release; no secret erasure, general memory
safety, heap allocation, or M8.9 general calls claim is made. Full ELF byte
regeneration rejects tampering (including forged `io.lean` or `manifest.txt`
hashes) on `verify-stack-machine`.

## Reproduction

```sh
export NIYAM_LEAN=/path/to/pinned/lean
cargo build --release --locked -p niyam-cli
bundle=$(target/release/niyam build-stack-machine examples/stack_locals.nym 512)
target/release/niyam verify-stack-machine "$bundle" 512
# On Linux x86-64:
"$bundle/program" 49
# 52
```

Run `NIYAM_LEAN=/path/to/lean bash benchmarks/stack-machine-size.sh` to
reproduce the measured binaries, including a `U64` boundary fixture.
