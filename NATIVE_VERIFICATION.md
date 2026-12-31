# M7.3 / r7 — independent native calculation and both-branch lowering verification

This opt-in profile (`build-native-checked` / `verify-native-checked`) validates
the complete ELF64 header and the entire bounded forward-control-flow
calculation region (`176..stop`) of a direct Linux x86-64 ELF64 executable
against an independent axiom-free Lean 4.19.0 decoder and structural
both-branch lowering theorem. `build-runtime`, `build-tiny`, and other profiles
remain independent. The decimal/Boolean output adapter (`stop..fault`) stays
explicitly outside the Lean calculation model; full whole-image machine-code
verification is **not** claimed, and unproved M8.9 general calls are **not**
assumed.

## Usage

Direct ELF64 emission, independent ELF64 layout checks, Lean 4.19.0 certificate
generation, and `verify-native-checked` replay run deterministically across
Windows, macOS, and Linux hosts using pure safe Rust and canonical LF
serialization. Executing the emitted `program` binary requires Linux x86-64.

```sh
export NIYAM_LEAN=/path/to/pinned/lean
cargo run --locked -p niyam-cli -- build-native-checked examples/universal_add.nym 512
cargo run --locked -p niyam-cli -- verify-native-checked target/niyam/native-checked-build-... 512
# On Linux x86-64:
target/niyam/native-checked-build-.../program
```

Both commands require pinned Lean `4.19.0` (`6caaee842e94`) and an explicit
byte budget (512-byte certificate cap). Missing or unpinned `NIYAM_LEAN`
(`E_PROOF_TOOL`), unsupported source, invalid ELF64 layout (`E_ELF_LAYOUT`),
out-of-subset opcodes, invalid dormant branch paths, mismatched join stack
depths, and budget violations (`E_BINARY_BUDGET`) fail closed.

## Declared x86-64 subset and ELF64 layout invariants

`proofs/Native.lean` (checked after `Core.lean` and `Runtime.lean`) and
`niyam_proof::validate_direct_elf64` enforce:

- **ELF64 header and segments (0..176):** magic `\x7fELF`, `ELFCLASS64`,
  `ELFDATA2LSB`, `ET_DYN` (3), `EM_X86_64` (62), `e_entry = 176`, `e_phoff = 64`,
  `e_shoff = 0`, `e_phnum = 2`, single RX `PT_LOAD` (`PF_R | PF_X`, never
  `PF_W`, exact `p_filesz = p_memsz = file_len`, `p_align = 4096`), and
  non-executable RW `PT_GNU_STACK` (`PF_R | PF_W`). Verified independently in
  both Rust (`validate_direct_elf64`) and Lean (`NiyamNative.validElfHeader`).
- **Modeled registers and flags:** byte-offset `pc`, 64-bit `rax`, `rcx`, `rdx`,
  Boolean `cf` and `zf`, and abstract 64-bit operand stack slots. All registers
  and flags begin `none` (uninitialized); reading an uninitialized register or
  flag fails closed (`none`). Undefined flags are explicitly cleared to `none`.
- **Modeled instructions (offsets `176..stop`):**
  - Stack immediates & register stack traffic: `push imm8` (`6a`, nonnegative
    0..127), `push imm32` (`68`, nonnegative 0..2^31-1), `movabs rax, imm64`
    (`48 b8`), `push rax` (`50`), `pop rax` (`58`), `pop rcx` (`59`),
    `push qword [rsp + disp32]` (`ff b4 24`), `add rsp, imm32` (`48 81 c4`,
    8-byte aligned drop; clears `cf`/`zf`).
  - Checked arithmetic & fault guards: `add rax, rcx` (`48 01 c8`),
    `sub rax, rcx` (`48 29 c8`), `mul rcx` (`48 f7 e1`), `test rcx, rcx`
    (`48 85 c9`), `xor edx, edx` (`31 d2`), `div rcx` (`48 f7 f1`),
    `mov rax, rdx` (`48 89 d0`), and near conditional fault jumps `jb`/`jz`
    (`0f 82` / `0f 84`) targeting the exact 12-byte `exit(2)` stub at `fault`.
  - Comparisons, Boolean logic, and bounded forward control flow:
    `cmp rax, rcx; setcc al; movzx eax, al` (`48 39 c8 0f 92..97 c0 0f b6 c0`),
    `xor rax, 1` (`48 83 f0 01`), `test rax, rax` (`48 85 c0`), forward
    `jz rel32` (`0f 84`), and forward `jmp rel32` (`e9`).
  - Exact 12-byte checked-arithmetic fault stub at `bytes.length - 12`:
    `mov edi, 2; mov eax, 60; syscall`.
- **Out-of-subset rejection:** any opcode, prefix, register, flag, backward
  branch, indirect jump, `CALL`/`RET`, or non-aligned stack adjustment outside
  this table returns `none` at decode/admission and fails closed. Helpers are
  inlined in the closed-source profile; M8.9 general calls are not modeled.

## Axiom-free theorems and both-branch lowering correspondence

`proofs/Native.lean` checks **19** named axiom-free theorems under pinned
Lean `4.19.0` (zero `sorry`, `admit`, or axioms):

- Arithmetic and model lemmas: `add_no_wrap`, `sub_no_borrow`, `mul_no_wrap`,
  `add_carry`, `sub_borrow`, `mul_carry`, `add_agrees`, `sub_agrees`,
  `mul_agrees`, `div_agrees`, `rem_agrees`, `cmp_agrees`, `bool_not`,
  `join_existing`, `deterministic`, and `Steps.trans`.
- **Structural both-branch lowering correspondence:**
  - `matchLower` structurally matches every `NiyamRuntime.Code` constructor
    against decoded x86-64 bytes, verifying **both** structural arms of every
    `.branch yes no` and its join `jmp` — not only the concrete taken path.
  - `matchLower_corresponds` proves by structural induction on `Code` that any
    valid stack execution `NiyamRuntime.run c env = .ok env'` is simulated by
    concrete multi-step `NiyamNative.Steps` over the decoded x86-64 bytes.
  - `lower_branch_both_paths` proves for every lowered `.branch yes no` that
    if the condition is `true` the decoded bytes execute the `yes` arm and jump
    to the join offset, **and** if the condition is `false` the decoded bytes
    jump over `yes` and execute the `no` arm to the same join offset.
  - `check_lowered_program` combines `validElfHeader`, `lowerMatches`, and
    `NiyamRuntime.run` into the full end-to-end calculation-region theorem.

Each generated `native.lean` certificate checks 24 required axiom-free reports
(15 existing + 7 new `NiyamNative.*` theorems + 4 generated theorems
`program_ok`, `runtime_ok`, `native_ok`, `native_lower_exact`,
`native_lowering_ok`), while `size.lean` independently certifies the exact byte
count against the user budget.

`proofs/NativeControlFlowTests.lean` independently verifies valid branch
programs, dormant-arm literal mutation (`17 -> 18`, which passes `controlFlow`
alone yet fails `lowerMatches`), four structural control-flow/join-depth
mutations, mutated ELF header rejection, and instantiation of
`lower_branch_both_paths` on both taken (`42`) and dormant (`17`) arms.

## Trusted computing base (TCB) boundary

Explicitly **in the TCB** (outside the proved guarantees of `native.lean`):

- The Linux kernel ELF loader, virtual memory mapping, real stack pointer
  backing, and `write`/`exit` syscall ABI.
- CPU microarchitecture and x86-64 ISA conformance beyond the modeled subset,
  and fidelity of the hand-written x86-64 step specification to real silicon.
- Process `argv`/`envp` delivery (unused by closed `build-native-checked`).
- The unmodeled decimal/Boolean output adapter (`stop..fault`); exact CLI byte
  regeneration rejects tampering in this region (including recomputed manifest
  SHA-256) with `E_NATIVE_BYTES`, but does not semantically prove the adapter.
- Rust-side source parsing, IR-to-`runtimeCode` lowering bridge (where not bound
  to a Lean theorem), byte serialization, and the emitter-supplied `stop`
  boundary.
- Pinned Lean `4.19.0` kernel, Rust toolchain, filesystem, and host OS.

Bundle manifests use `niyam-native-checked-v2` with canonical LF endings and
pure safe-Rust SHA-256 provenance digests; stale v1 or CRLF manifests fail
closed with `E_MANIFEST`. Do not claim full whole-binary machine-code
verification while the output adapter, loader, and CPU ISA remain in the TCB.
