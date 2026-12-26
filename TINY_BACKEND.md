# Experimental M6.1 — minimal native backend

Binary-size work is brought forward without completing M1, M2, M6 or M7.
The existing Rust build/run/verify interface and language semantics are unchanged.

## Usage

Linux x86-64, with the pinned Lean checker and GNU timeout/sha256sum.

```sh
export NIYAM_LEAN=/path/to/lean
cargo run --locked -p niyam-cli -- build-tiny examples/universal_add.nym 222
# Use the printed bundle path:
cargo run --locked -p niyam-cli -- verify-tiny target/niyam/tiny-build-... 222
target/niyam/tiny-build-.../program
```

The required final decimal argument is an explicit U64 byte budget, supplied
separately at verification. The sample prints 42 plus a newline. A 221-byte
budget rejects it before any output bundle is published. The 512-byte
certificate implementation limit is separate from the user budget.

## Emission and proofs

The regular source-model proof gate checks every supported universal helper
and the unique closed main result. The safe Rust emitter then specializes
that proved result to its decimal U64 or Boolean text and newline, with a
small fixed x86-64 Linux write/exit adapter. No user source is interpreted as
instructions. The image is ELF64 ET_DYN, with no dynamic interpreter,
relocations or section table, one RX load segment containing immutable data,
and a non-executable RW stack declaration. Actual ASLR is OS policy.
There is no libc, Rust standard library, proof checker or other linked
runtime in the emitted file. No assembler or linker runs during tiny emission.
The write checks for exactly the expected byte count and returns nonzero
on a short/error return; SIGPIPE or OS faults remain external outcomes.

A separate Lean theorem checks a literal list of every executable byte:
its length equals the recorded count and is at most the requested budget.
Lean reports no axioms. The list is generated from the actual Rust byte
vector, not an estimated code size; verification reads the bounded file,
regenerates the expected exact bytes, checks equality, replays both proofs,
and regenerates the manifest. Proofs remain external to the executable.
A changed byte, proof text, budget or manifest causes rejection. The
manifest is provenance, not a cryptographic signature or authorization.

The image has 176 bytes of headers, 43 bytes of code, and 2–21 bytes of
result text including newline (221–240 bytes for the supported results).

## Trust and limitations

The checked properties are source-model correctness of the closed result
and exact finite-list length. The source lowering, serialization between file
and Lean list, Rust encoder, instruction meanings, ELF loader, syscalls,
kernel, hardware, filesystem and checker environment remain trusted. Exact
regeneration detects modifications relative to the current encoder but
does not prove the encoder correct; no formal source-to-machine theorem
exists yet. The executable has no runtime inputs, heap, imports, dynamic
function dispatch or real runtime arithmetic: all computation is performed
at build time. This work does not change the ownership prototype or certify
real allocation. No actual application size or runtime performance claim.

## Acceptance

The CLI test exercises exact budget, one-byte-too-small rejection, invalid
source, missing checker, same-length binary tampering, modified size proof,
mismatched budget, deterministic regeneration, and execution with 0,
maximum U64, true and false. The size proof test asks Lean to reject a false
length bound, and the layout test checks segment flags, header and size.

See [BENCHMARKS.md](BENCHMARKS.md) for command, versions, results and the
limits of the comparisons; raw TSV retained in benchmarks/.
