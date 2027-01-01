# M6.1 — minimal direct ELF64 backend (experimental, constant-result profile)

The opt-in `build-tiny` and `verify-tiny` profile emits a minimal direct
Linux x86-64 ELF64 executable for a Lean-verified closed `main` result.
The existing Rust `build`/`run`/`verify` interface and language semantics
are unchanged. This profile is **experimental** with respect to machine-code
semantics (its fixed write/exit adapter is unmodeled in Lean) and does not
assume completion of unproved M8.9 general calls.

## Usage

Direct ELF emission, independent ELF64 layout checks, Lean 4.19.0 proof
generation, and `verify-tiny` replay run deterministically across Windows,
macOS, and Linux hosts using pure safe Rust and canonical LF serialization.
Executing the resulting `program` ELF64 binary requires Linux x86-64.

```sh
export NIYAM_LEAN=/path/to/pinned/lean
cargo run --locked -p niyam-cli -- build-tiny examples/universal_add.nym 222
# Use the printed bundle path:
cargo run --locked -p niyam-cli -- verify-tiny target/niyam/tiny-build-... 222
# On Linux x86-64:
target/niyam/tiny-build-.../program
```

The required final decimal argument is an explicit U64 byte budget, supplied
separately at verification. The sample prints `42` plus a newline (222 bytes).
A 221-byte budget fails closed with `E_BINARY_BUDGET` before publishing any
output bundle. The 512-byte certificate implementation limit is separate from
the user budget.

## Emitted x86-64 subset and ELF64 layout invariants

Every generated `build-tiny` image is checked by the independent ELF64 layout
validator (`niyam_proof::validate_direct_elf64`) before publication and during
verification:

- **ELF64 header:** `\x7fELF` magic, `ELFCLASS64`, `ELFDATA2LSB` (little-endian),
  version `1`, `ET_DYN` (3), `EM_X86_64` (62), `e_entry = 176`, `e_phoff = 64`,
  `e_shoff = 0`, `e_ehsize = 64`, `e_phentsize = 56`, `e_phnum = 2`.
- **Program headers (no W^X violation):** exactly one `PT_LOAD` (`PF_R | PF_X`,
  never `PF_W`, exact `p_offset = p_vaddr = p_paddr = 0`,
  `p_filesz = p_memsz = file_len`, `p_align = 4096`, entry point inside the
  loaded range) and one `PT_GNU_STACK` (`PF_R | PF_W`, non-executable).
  `PT_INTERP`, `PT_DYNAMIC`, extra segments, and writable-executable segments
  fail closed with `E_ELF_LAYOUT`.
- **Unmodeled constant-output adapter (43 bytes at offset 176..219, experimental):**
  fixed x86-64 sequence `mov eax, 1`; `mov edi, 1`; `lea rsi, [rip + disp32]`;
  `mov edx, len`; `syscall` (Linux `write`); `cmp rax, len`; `setne dil`;
  `movzx edi, dil`; `mov eax, 60`; `syscall` (Linux `exit`), followed by 2–21
  bytes of immutable UTF-8 decimal/Boolean payload plus `\n` (total 221–240
  bytes). No user source is lowered into x86-64 arithmetic instructions in this
  profile; out-of-profile forms fail closed at source admission.

## Proofs and deterministic replay

1. The regular source-model gate (`proofs/Core.lean`) verifies canonical IR,
   IR-to-core lowering correspondence, modular helper contracts, and the unique
   closed `main` result axiom-free under pinned Lean `4.19.0`
   (`6caaee842e94`).
2. A separate axiom-free Lean theorem (`size.lean`) checks the literal finite
   list of every executable byte: its length equals the recorded count and is
   at most the requested budget.
3. All bundle text files (`program.nym`, `proof.lean`, `size.lean`,
   `manifest.txt`) are written with canonical LF line endings and pure safe-Rust
   SHA-256 digests (`niyam-tiny-v1`), yielding byte-identical executables and
   bundles across Windows, macOS, and Linux hosts.
4. `verify-tiny` fails closed on missing or unpinned `NIYAM_LEAN`
   (`E_PROOF_TOOL`), stale or CRLF manifests (`E_MANIFEST`), CRLF `program.nym`
   (`E_BUNDLE`), byte-budget violation (`E_BINARY_BUDGET`), tampered `program`
   bytes even when the manifest SHA-256 is recomputed (`E_BINARY`), invalid
   ELF64 layout (`E_ELF_LAYOUT`), and tampered certificates (`E_BUNDLE`).

## Trusted computing base (TCB) and limitations

The checked properties are source/IR correctness of the closed result,
independent ELF64 layout invariants, exact finite-list byte length, and exact
regeneration. Explicitly **in the TCB** (not proved by Lean for `build-tiny`):

- The Linux kernel ELF loader, virtual memory/ASLR policy, and `write`/`exit`
  syscall ABI (including external outcomes such as `SIGPIPE`).
- CPU microarchitecture and x86-64 ISA conformance.
- Process `argv`/`envp` delivery (unused by `build-tiny`).
- The unmodeled 43-byte constant-output x86-64 wrapper sequence and Rust-side
  constant-result specialization/byte serialization.
- The pinned Lean `4.19.0` kernel, Rust toolchain, filesystem, and host OS.

No full machine-code verification claim is made for `build-tiny`. The binary
has no runtime inputs, heap, linked libc/Rust runtime, dynamic dispatch, or
M8.9 general calls.

## Acceptance

The cross-platform test `tiny_proof_budget_and_tamper_gate` exercises exact
budget (222), one-byte-too-small rejection (221), invalid source, missing and
unpinned `NIYAM_LEAN`, tampered `program` with recomputed manifest SHA-256,
stale/CRLF manifests, modified `size.lean`, mismatched budget, ELF64 layout
validation, deterministic rebuild, and edge outputs (`0`, `U64::MAX`, `true`,
`false`), with direct OS execution on Linux x86-64.

See [BENCHMARKS.md](BENCHMARKS.md) for measurement methods and raw TSV records.
