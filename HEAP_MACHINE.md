# M8.7 & M8.8 — bounded dynamic native heap leases, multi-mapping, indexing, and branching cleanup (experimental)

The opt-in `build-heap-machine` and `verify-heap-machine` Linux x86-64 profile
allocates one (M8.7) or two (M8.8) anonymous private writable mappings whose
sizes depend on a checked runtime `U64` input, without any linked allocator,
Rust standard library, or garbage collector. Direct ELF64 emission, independent
ELF64 layout checks, Lean `4.19.0` proof checking (`proofs/HeapMachine.lean`,
M2 `proofs/Memory.lean`, and IO1 `proofs/NativeIO.lean`), and
`verify-heap-machine` replay run deterministically across Windows, macOS, and
Linux hosts using canonical LF serialization (`niyam-heap-machine-v2`).
Executing the emitted ELF64 binary requires Linux x86-64. Unproved M8.9
general calls are **not** assumed.

## Admitted source profiles

1. **M8.7 single-mapping straight-line lease (`examples/heap_word.nym`):**
   unary `U64` `main`, upper input bound `<= 1,048,575`, five distinct
   immutable bindings (`alloc_words(n + 1)` -> `move` -> `write_word` at `n`
   -> `read_word` at `n` -> `free`), requested bytes `8 * (n + 1)` (8 bytes to
   8 MiB).
2. **M8.8 multi-mapping conditional branch (`MultiBranchPlan`) and bounded
   loop (`MultiLoopPlan`):** two independent owned mappings (`m0`, `m1`),
   checked moves, shared and mutable borrows (`borrow_shared` / `borrow_mut` /
   `end_borrow`), checked constant or `n + c` / loop-computed word indexing,
   deterministic LIFO `munmap` cleanup across both branch arms and loop exit,
   and deterministic partial-allocation unwind (`munmap(m0)` before `exit(3)`
   if the second `mmap` fails). Both branch arms and loop iterations are
   additionally bound to M2 abstract ownership traces in `proofs/Memory.lean`.

```sh
export NIYAM_LEAN=/path/to/pinned/lean
cargo run --locked -p niyam-cli -- build-heap-machine examples/heap_word.nym 512
cargo run --locked -p niyam-cli -- verify-heap-machine target/niyam/heap-machine-build-... 512
```

## Declared x86-64 ABI-block subset and ELF64 invariants

- **ELF64 layout (`0..176`) and IO1 adapters (`176..253`, last 64 bytes):**
  validated by `niyam_proof::validate_direct_elf64` (magic, `ELFCLASS64`,
  `ELFDATA2LSB`, `ET_DYN`, `EM_X86_64`, `e_entry = 176`, single non-WX RX
  `PT_LOAD`, non-executable RW `PT_GNU_STACK`, 317..=512 bytes) and
  `proofs/NativeIO.lean` (`io.lean`).
- **Modeled core registers, flags, and ABI blocks (`253..len-64` core slice):**
  - Registers/flags: `pc`, `rax`, `rbx`, `rdi`, `rsi`, `rdx`, `r8`, `r9`,
    `r10`, `r14` (`m0` base), `r15` (`m1` base), `rsp` (saved byte lengths and
    internal `call`/`ret` targets), `cf`, and `zf`.
  - Linux syscall ABI blocks: anonymous private RW `mmap` (`SYS_mmap = 9`,
    `addr = 0`, `prot = PROT_READ|PROT_WRITE = 3`,
    `flags = MAP_PRIVATE|MAP_ANONYMOUS = 0x22`, `fd = -1`, `off = 0`,
    error check `cmp rax, -4095; jae alloc_fail`), `munmap` (`SYS_munmap = 11`,
    `test rax, rax; jnz release_fail`), `exit(3)` on allocation failure
    (after deterministic `munmap(m0)` unwind if `m1` fails), and `exit(4)` on
    `munmap` failure.
  - Indexed word load/store/add instructions over `r14` (`m0`) and `r15` (`m1`)
    with checked `[base + disp8]` or `[base + rbx*8 + disp8]` addressing,
    bounded forward conditional branch (`cmp`/`jae`/`jmp`), bounded ranked
    loop step, and fixed internal local helper `call rel32` / `ret` to
    `do_mmap` and `do_munmap` (strictly local to the decoded ABI block, **not**
    M8.9 user function calls).
- **Out-of-subset rejection:** any opcode, register, syscall number, flag, or
  displacement outside the exact M8.7/M8.8 ABI-block templates fails
  `exact_heap_decode` (`E_PROOF_REJECTED`).

## Verification boundary and TCB

`proofs/HeapMachine.lean` contains **70** generic named theorems covering M8.7
single-mapping leases and M8.8 multi-mapping branch/loop indexing, borrow
exclusivity, partial-allocation unwind, and LIFO release — all verified
completely axiom-free under pinned Lean `4.19.0`. Generated proofs bind the
actual core bytes to the abstract lease plan and cover allocation, access,
normal release, allocation-failure unwind (`exit(3)`), and release failure
(`exit(4)`, where the abstract model conservatively retains the lease).

Explicitly **in the TCB**:

- The Linux kernel ELF loader, virtual memory manager, page rounding/RSS
  accounting, `mmap`/`munmap`/`write`/`exit` syscall ABI, and process-exit
  reclamation on `exit(4)`.
- Process `argv`/`envp` delivery and unmodeled parser/printer block boundaries
  in `NativeIO.lean` (see [NATIVE_IO.md](NATIVE_IO.md)).
- CPU microarchitecture and x86-64 ISA conformance beyond the modeled ABI
  blocks, and fidelity of the hand-written decoded template specification to
  real silicon.
- Rust-side source-to-plan lowering (`niyam_proof::check_heap`), admission
  guard emission before `core.start`, and the emitter-supplied core slice range.
- Pinned Lean `4.19.0`, Rust toolchain, filesystem, and host OS.

No full ISA or kernel proof, memory zeroization guarantee, general-purpose heap
allocator, arbitrary pointer arithmetic, or M8.9 general calls claim is made.
Verification independently regenerates the complete ELF byte-for-byte and
rejects any tampered executable, certificate, or manifest (`E_NATIVE_BYTES`,
`E_MANIFEST`, `E_BUNDLE`).

## Reproduction

Run `bash benchmarks/heap-machine-size.sh` for size, hashes, and checked
boundary outputs. On Linux x86-64, run
`python3 benchmarks/heap-failure-check.py /path/to/program` to test actual
allocation failure (`RLIMIT_AS`) and release failure (child-only seccomp errno
injection). Cross-platform safe-Rust x86-64 instruction/syscall parity tests
(`portable_m8_8_branch_elf_instruction_and_syscall_parity` and
`portable_m8_8_loop_and_single_elf_instruction_parity`) also exercise every
normal, unwind, and fault-injection path on Windows, macOS, and Linux.
