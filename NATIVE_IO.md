# IO1 — compact U64 decimal adapter hardening

The compact Linux x86-64 profiles now require a separate axiom-free
Lean certificate for the actual ELF's common input and output code
before publication and during verification. Existing binary layout
and file sizes are unchanged. Old compact bundles require rebuilding
because they lack the new io.lean certificate and manifest version.

## Scope

The common compact ELF has entry offset 176, a 77-byte input decoder
prefix, a profile-specific calculation/guard region, and a 64-byte
decimal printer and exit suffix. Independent Lean reconstructs the
expected ELF header, checks the actual instruction sequence including
register operands/immediates and signed branch targets for both
adapters, and rejects any mismatched opcode or control flow.
The proof contains the actual complete ELF byte list, not merely
a checksum or Rust-provided region labels.

Input: exactly one argument (argc=2), 1–20 ASCII decimal bytes,
including leading zeros, representing a value at most U64_MAX.
The OS provides a readable NUL-terminated byte string. The model
simulates the bounded scan, unsigned 32-bit digit subtraction,
separate multiplication and addition overflow branches, and rejection
of empty, non-ASCII or too-long inputs. It proves accepted values
equal mathematical base-10 evaluation and every valid input is
accepted. At most 21 byte reads (including a terminator or rejection)
occur. Parser rejection reaches the decoded exit(2) path; the proof
of parsing behavior is at the decoded block-model level.

Output: all U64 results are converted to a canonical nonempty digit
sequence, zero is represented as "0", positive values have no
leading zeros, and parsing the digits returns the original value.
The constructive quotient/remainder proof establishes the unique
Euclidean DIV result without using axioms. The seven actual
instructions in each digit-loop iteration are modeled as individual
steps, including the backward store and quotient-zero branch. Their
composition reaches the end of the loop with the mathematical
byte sequence followed by newline. At most 20 digit stores precede
the newline; with its offset at 31, the lowest used buffer offset
is at least 11. The 32-byte stack buffer and 8-byte temporary push
remain bounded. The decoded write targets fd 1 and compares the
returned word with the requested byte count: exit 0 iff equal,
exit 1 on a returned short/error result. This is conditional on
the OS syscall contract (signals/termination are outside the model).

## Trust boundary

33 generic named theorems and six generated theorems must be
axiom-free. The generated certificate checks the exact byte decoder,
universal parser agreement, canonical printer/round-trip, printer
instruction-loop reachability, read bound and returned-write status.
The parser, printer setup/exit and ABI effects use block models,
not a full per-instruction x86/OS proof. The CPU, initial stack,
argv pointers, loader/syscall contracts, source/guard/core bridge
and mapping of modeled instructions to hardware remain trusted.
The calculation region's correctness is still profile-specific.

All ten compact profiles require io.lean: input-compact, input-loop,
custom-loop, pair-loop, while, while-machine, stack-machine,
frame-machine, heap-machine, stream-machine. The older noncompact
runtime/tiny/native-Rust backends and the separate AI1 binary tensor
I/O are not covered. No claim of complete executable verification.

## Regression

The build-stage proof check deliberately receives mutated ELF
images before publication. Changing the printer ASCII addition from
48 to 49 produces "53" for input 42 if executed directly; the Lean
adapter check rejects that modified image. Nine further mutations
cover argc, digit count/range, overflow branch, divisor, newline,
loop branch, write syscall, and entry point. Native differential
tests include U64_MAX, powers of ten, padded values, overflow and
malformed inputs. A forged io.lean with an updated manifest hash
also fails verification; missing io.lean fails closed.

```sh
cargo test --workspace --locked
NIYAM_LEAN=/path/to/lean cargo test --locked -p niyam-cli -- --ignored decimal_io_mutated_emitter_bytes_fail_proof compact_io_bundle_replay_and_forged_proof_hash
```
