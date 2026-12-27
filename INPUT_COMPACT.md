# M7.7 — compact instruction selection and minimal native routines

The opt-in `build-input-compact` and `verify-input-compact` profile
builds the same bounded, single-U64 runtime source fragment as M7.6.
Original source proof and M7.6 rewrite obligations are replayed first.

## Selected plan

The Rust selector proposes a typed tree with literal, parameter,
immediate-right, register-right and general binary nodes. The
`selected_expand` theorem binds this exact plan to the exact certified
rewritten arithmetic tree. The `selected_ok` theorem, for every argument
satisfying the original precondition, establishes that the original
checked stack evaluation, rewritten checked stack evaluation, selected
abstract word evaluator and original postcondition share the same result,
with all abstract arithmetic carry/borrow conditions false.

Four generic lemmas in InputCompact.lean and both generated theorems
must be axiom-free. Selection does not validate actual emitted x86
instructions; the concrete encoder and register/stack correspondence
remain trusted.

## Compact native routines

- A position-independent direct ELF with the existing 176-byte header
  and program headers, RX load segment, and non-executable RW stack.
- An internal minimal native library for exactly one decimal argv U64:
  arity, ASCII digit range, 1–20 digit count, and checked accumulation.
- Unsigned source bounds compiled directly to conditional branches;
  no admission checks are removed. Sign-extended immediate encodings
  are used only when identical to the full U64 word.
- RAX accumulation, immutable input in RDI when needed, immediate
  arithmetic and register-right forms rather than operand-stack traffic.
  Nontrivial right operands use balanced temporary stack spills. The
  identity program needs no calculation instructions after admission.
- Compact relative branches with checked short displacement and near
  fallback for distant admission faults; shared exit(2) stub.
- U64 decimal output uses a 32-byte stack buffer, direct write and exit
  syscalls. Successful full writes exit 0; non-full writes exit 1.
  Input and precondition rejection exits 2. No linked libc, Rust runtime,
  assembler, linker or proof engine. This is internal native functionality,
  not a general user-facing standard library or Rust interop.

Immediate IMUL uses the low 64-bit product, which agrees with the unsigned
word product modulo 2^64; exact machine semantics remain trusted. The
abstract carry observation is not a claim about signed IMUL flags.

```sh
export NIYAM_LEAN=/path/to/pinned/lean
bundle="$(cargo run --locked -q -p niyam-cli -- build-input-compact examples/input_add.nym 333)"
"$bundle/program" 41
cargo run --locked -q -p niyam-cli -- verify-input-compact "$bundle" 333
```

The bundle includes `compact.lean` (source, rewrite, selection certificate)
and a separate byte-count theorem; replay compares the complete regenerated
ELF and checks a distinct versioned manifest. Mutable hashes are not
treated as authentication. Other profile commands and formats stay
available. The entire executable remains capped at 512 bytes by policy.

Trust boundary: native input/guard/output routines, opcode encoding,
register/spill semantics, source-to-model lowering, pinned verifier, Linux
ELF loader, syscall ABI and host remain trusted. Arithmetic selection is
checked only at the abstract word-model level. No universal native
instruction theorem, heap allocation, general function ABI, standard
library, cross-platform target or blanket security claim.

Reproduce: `NIYAM_LEAN=/path/to/lean bash benchmarks/input-compact-size.sh`.
Byte reductions are measured; static instruction removal is not a
wall-clock runtime speed measurement.
