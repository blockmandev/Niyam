# M7.7 / r7 — compact instruction selection and decoded-byte verification

The opt-in `build-input-compact` and `verify-input-compact` profile builds the
bounded single-U64 runtime input fragment (`main(x: U64) -> U64` with `+`, `-`,
`*` arithmetic and `x <op> literal` preconditions) into a direct Linux x86-64
ELF64 executable capped at 512 bytes. Original source, M7.6 rewrite, M7.7
plan-selection, decoded guard/body lowering, IO1 decimal adapter, ELF64 layout,
and binary-size obligations are all independently verified axiom-free under
pinned Lean `4.19.0` (`6caaee842e94`). Unproved M8.9 general calls are **not**
assumed.

## Selected plan and decoded-byte lowering correspondence

The Rust selector proposes a typed `Plan` tree with `Input`, `Literal`,
`Immediate`, `InputRight`, and `Binary` nodes. `proofs/InputCompact.lean`
contains **10** generic axiom-free theorems:

- **Abstract selection (4 theorems):** `literal_correct`, `input_correct`,
  `combine_correct`, and `selection_correct`. Generated `selected_expand` and
  `selected_ok` bind the selected `Plan` to the certified rewritten source tree
  and prove that for every input satisfying the original precondition, the
  original checked stack model, rewritten stack model, selected word plan, and
  original postcondition agree with zero arithmetic carry/borrow.
- **Decoded x86-64 guard and body correspondence (6 theorems):** `failCC_agrees`,
  `CompactSteps.trans`, `compact_plan_corresponds`, `compact_guard_both_paths`,
  `compact_guards_both_paths`, and `compact_program_corresponds`. Generated
  `compact_bytes_exact` and `compact_machine_ok` check `compactBytesMatch`
  over the complete emitted ELF byte vector and prove:
  1. `validElfHeader` holds for offsets `0..176` and `317 <= len <= 512`.
  2. For **every** `x` passing `allGuardsHold`, decoded x86-64 steps execute
     from parser exit (`253`) to printer entry (`bytes.length - 64`) leaving
     `rax = some (evaluate selectedPlan x).1` with preserved spill stack.
  3. For **every** `x` violating any runtime guard, decoded x86-64 steps branch
     directly to the shared `exit(2)` stub at offset `178` with preserved stack.

All 19 upstream and downstream axiom reports (`COMPACT_BYTES_REPORTS`) are
checked in a single pinned Lean pass by `CheckedCompactInput::certify_bytes`,
alongside `io.lean` (`proofs/NativeIO.lean`, 33 + 6 axiom-free theorems) and
`size.lean`.

## Declared x86-64 subset and ELF64 layout invariants

Every compact ELF64 image is validated independently by
`niyam_proof::validate_direct_elf64` (and `NiyamNative.validElfHeader` +
`NiyamNativeIO.validElfHeader` in Lean):

- **ELF64 header and segments (0..176):** `ET_DYN` (3), `EM_X86_64` (62),
  little-endian ELF64, `e_entry = 176`, single RX `PT_LOAD` (`PF_R | PF_X`,
  never `PF_W`, exact `p_filesz = p_memsz = file_len`, `p_align = 4096`), and
  non-executable RW `PT_GNU_STACK` (`PF_R | PF_W`). No interpreter, dynamic
  table, relocations, libc, Rust runtime, assembler, or linker.
- **Decimal parser prefix (`176..253`, 77 bytes) & decimal printer suffix (last
  64 bytes):** independently decoded by `proofs/NativeIO.lean` (see
  [NATIVE_IO.md](NATIVE_IO.md)); shared `exit(2)` stub at offset `178`.
- **Modeled registers and flags (`253..bytes.length - 64`):** `pc`, `rax`,
  `rcx`, `rdi`, `cf`, `zf`, and abstract temporary spill stack.
- **Modeled guard and body instructions (`253..bytes.length - 64`):**
  - Admission compares & conditional jumps: `cmp rax, imm8` (`48 83 f8`),
    `cmp rax, imm32` (`48 3d`), `cmp rax, rcx` (`48 39 c8`), short `jcc rel8`
    (`72`/`73`/`75`/`76`/`77`), and near `jcc rel32` (`0f 82`/`83`/`85`/`86`/`87`)
    targeting offset `178`.
  - Input/register moves & spills: `mov rdi, rax` (`48 89 c7`), `mov rax, rdi`
    (`48 89 f8`), `mov rcx, rax` (`48 89 c1`), `push rax` (`50`), `pop rax`
    (`58`).
  - Literals: `xor eax, eax` (`31 c0`), `push imm8; pop rax` (`6a imm8 58`),
    `mov eax, imm32` (`b8`), `movabs rax, imm64` (`48 b8`), `mov ecx, imm32`
    (`b9`), `movabs rcx, imm64` (`48 b9`).
  - Immediate & register arithmetic (low 64-bit word, sign-extended immediates
    only when identical to the full 64-bit word): `add/sub rax, imm8`
    (`48 83 c0` / `e8`), `imul rax, rax, imm8` (`48 6b c0`), `add/sub rax, imm32`
    (`48 05` / `2d`), `imul rax, rax, imm32` (`48 69 c0`), `add/sub rax, rcx|rdi`
    (`48 01 c8|f8`, `48 29 c8|f8`), `mul rcx|rdi` (`48 f7 e1|e7`).
- **Out-of-subset rejection:** any instruction, register, or flag outside this
  table fails closed (`none`) in `compactStep` and `compactBytesMatch`.

## Usage and cross-platform replay

Direct ELF64 emission, independent ELF64 layout checks, Lean 4.19.0 proof
checks, and `verify-input-compact` replay run deterministically across Windows,
macOS, and Linux hosts using canonical LF serialization (`niyam-input-compact-v2`).
Executing the emitted ELF64 binary requires Linux x86-64.

```sh
export NIYAM_LEAN=/path/to/pinned/lean
bundle="$(cargo run --locked -q -p niyam-cli -- build-input-compact examples/input_add.nym 333)"
cargo run --locked -q -p niyam-cli -- verify-input-compact "$bundle" 333
# On Linux x86-64:
"$bundle/program" 41
```

Verification fails closed on missing or unpinned `NIYAM_LEAN` (`E_PROOF_TOOL`),
stale or CRLF manifests (`E_MANIFEST`), tampered `program` bytes even with
recomputed manifest SHA-256 (`E_NATIVE_BYTES`), byte-budget violation
(`E_BINARY_BUDGET`), invalid ELF64 layout (`E_ELF_LAYOUT`), cross-profile
replay, and tampered `compact.lean`/`io.lean`/`size.lean` (`E_BUNDLE`).

## Trusted computing base (TCB) boundary

Explicitly **in the TCB**:

- The Linux kernel ELF loader, virtual memory, real stack backing, and
  `write`/`exit` syscall ABI (including signals).
- Process `argv`/`envp` delivery by the kernel at process entry.
- CPU microarchitecture and x86-64 ISA conformance beyond the modeled subset,
  and fidelity of the hand-written Lean step models (`InputCompact.lean` and
  `NativeIO.lean`) to real silicon.
- Unmodeled parser/printer block-level boundaries in `NativeIO.lean` (see
  [NATIVE_IO.md](NATIVE_IO.md)).
- Rust-side source parsing, AST-to-`guard_specs`/`Tree` lowering correspondence
  to `helper0_pre` (the guard list `compactGuards` is lowered in Rust and must
  match the source `requires` clause; `compact_machine_ok` verifies the exact
  emitted guard bytes against `compactGuards`), byte serialization, pinned
  Lean `4.19.0` kernel, Rust toolchain, filesystem, and host OS.

No full machine-code verification claim, general function call ABI (M8.9),
heap allocator, or wall-clock speed claim is made here.

Reproduce size measurements: `NIYAM_LEAN=/path/to/lean bash benchmarks/input-compact-size.sh`.
