# IO1 — compact U64 decimal adapter hardening

All ten compact Linux x86-64 direct-ELF profiles require a separate axiom-free
Lean `4.19.0` certificate (`io.lean`, `proofs/NativeIO.lean`) over the actual
complete ELF byte vector before publication and during verification. Existing
binary layout and file sizes are unchanged (317–512 bytes), and generation/replay
run deterministically across Windows, macOS, and Linux hosts using canonical LF
serialization (`niyam-*-v2` manifests). Unproved M8.9 general calls are **not**
assumed.

## Declared x86-64 subset and ELF64 invariants

The common compact ELF has:

- **ELF64 header and program headers (`0..176`, 176 bytes):** verified both by
  `niyam_proof::validate_direct_elf64` (magic, `ELFCLASS64`, `ELFDATA2LSB`,
  `ET_DYN`, `EM_X86_64`, `e_entry = 176`, single non-WX RX `PT_LOAD` with exact
  `p_filesz = p_memsz = file_len`, non-executable RW `PT_GNU_STACK`, no
  `PT_INTERP`/`PT_DYNAMIC`, 317..=512 byte range) and independently reconstructed
  byte-for-byte in `proofs/NativeIO.lean`.
- **77-byte decimal parser prefix (`176..253`):**
  - Registers/flags modeled: `rsp` (entry argv frame `[rsp] = argc`,
    `[rsp+16] = argv[1]`), `rsi`, `rax`, `rdx`/`edx`/`dl`, `rcx`, `r8d`, `r9d`,
    `rdi`, `cf`, `zf`.
  - Exact decoded instruction sequence: `jmp +8` (`eb 08`) skipping the shared
    8-byte `exit(2)` stub at offset `178` (`push 2; pop rdi; push 60; pop rax;
    syscall`); `cmp qword [rsp], 2; jne 178`; `mov rsi, [rsp+16]`;
    `xor eax, eax`; `xor r8d, r8d`; `push 10; pop rcx`; scan loop
    (`movzx edx, byte [rsi]; test dl, dl; jz done; cmp r8d, 20; jae 178;
    sub edx, 48; cmp edx, 9; ja 178; mov r9d, edx; mul rcx; jb 178;
    add rax, r9; jb 178; inc rsi; inc r8d; jmp loop`); and empty-input rejection
    (`test r8d, r8d; jz 178`).
- **Profile-specific calculation/guard core (`253..bytes.length - 64`):**
  verified separately by each profile's model (`InputCompact.lean`,
  `WhileMachine.lean`, `StackMachine.lean`, `FrameMachine.lean`,
  `HeapMachine.lean`, or `NativeStream.lean`), or labeled experimental/unmodeled
  for abstract-loop profiles (`input-loop`, `custom-loop`, `pair-loop`).
- **64-byte decimal printer and exit suffix (`bytes.length - 64..bytes.length`):**
  - Registers/flags modeled: `rsp`, `rsi`, `rax`, `rdx`/`edx`/`dl`, `rcx`, `r8`,
    `rdi`, `zf`, and a 32-byte stack buffer (`[rsp+11..rsp+31]`).
  - Exact decoded instruction sequence: setup (`sub rsp, 32; lea rsi, [rsp+31];
    mov byte [rsi], 10; mov r8, rsi; push 10; pop rcx`), per-instruction modeled
    7-instruction digit loop (`xor edx, edx; div rcx; add dl, 48; dec rsi;
    mov byte [rsi], dl; test rax, rax; jnz loop`), and write/exit block
    (`lea rdx, [r8+1]; sub rdx, rsi; push 1; pop rax; mov edi, eax; syscall;
    xor edi, edi; cmp rax, rdx; setne dil; push 60; pop rax; syscall`).
- **Out-of-subset rejection:** any single modified opcode, immediate, register,
  displacement, branch target, or header byte in `0..253` or the final 64 bytes
  fails `exact_io_decode` (`E_PROOF_REJECTED`).

## Mathematical properties proved

- **Input:** `argc = 2`, 1–20 ASCII decimal bytes (including leading zeros)
  representing a value `<= U64_MAX`, with at most 21 byte reads (including NUL
  terminator or rejection). Accepted values equal mathematical base-10
  evaluation, every valid input is accepted, and empty, non-digit, too-long, or
  overflowing inputs reach the decoded `exit(2)` path at offset 178.
- **Output:** every `U64` converts to a canonical nonempty digit sequence
  (`0` -> `"0\n"`, positive values have no leading zeros, parsing returns the
  original value) using constructive axiom-free Euclidean division. The 7-step
  digit loop composes to the exact mathematical bytes within stack offsets
  `[11..31]`. The decoded `write` targets fd `1`, exiting `0` iff returned byte
  count equals requested length and `1` on short/error return.

## Trusted computing base (TCB) boundary

**33** generic named theorems in `proofs/NativeIO.lean` and **6** generated
theorems in `io.lean` check completely axiom-free under pinned Lean `4.19.0`.
Explicitly **in the TCB**:

- The Linux kernel ELF loader, virtual memory/stack backing, process `argv`/
  `envp` NUL-terminated string delivery, and `write`/`exit` syscall ABI
  (including external signals such as `SIGPIPE`).
- CPU microarchitecture and x86-64 ISA conformance beyond the modeled subset,
  and fidelity of the hand-written decoded block/step models to real silicon.
- Unmodeled parser block-level transitions and printer setup/exit wrapper
  sequences (the parser and printer setup/exit use block models rather than
  full per-instruction ISA semantics).
- The profile-specific calculation core (`253..len-64`) unless certified by its
  own decoded-byte proof (`InputCompact.lean`, `WhileMachine.lean`,
  `StackMachine.lean`, `FrameMachine.lean`, `HeapMachine.lean`,
  `NativeStream.lean`), plus Rust byte serialization, pinned Lean `4.19.0`, and
  host OS.

All ten compact profiles require `io.lean`: `input-compact`, `input-loop`,
`custom-loop`, `pair-loop`, `while`, `while-machine`, `stack-machine`,
`frame-machine`, `heap-machine`, and `stream-machine`. Older noncompact
`runtime`/`tiny`/Rust-backed bundles and AI1 binary tensor I/O are outside IO1.
No claim of complete whole-binary verification is made.

## Regression

Mutating printer ASCII addition (`48 -> 49`) or any of nine parser/printer/
header bytes fails `check_compact_io` before publication. Forged `io.lean` with
recomputed manifest SHA-256, missing `io.lean`, stale v1 manifests (`E_MANIFEST`),
and malformed/overflowing decimal `argv` inputs are covered by cross-platform
tests (`compact_io_bundle_replay_and_forged_proof_hash`,
`portable_compact_input_argv_and_spill_parity`) and Linux execution tests.

```sh
cargo test --workspace --locked
NIYAM_LEAN=/path/to/lean cargo test --locked -p niyam-cli --test cli compact_io_bundle_replay_and_forged_proof_hash -- --ignored --exact
```
