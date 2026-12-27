# M7.4 — bounded runtime U64 inputs

This is an opt-in experimental profile. Existing closed-main commands and
M7.3 native-checked bundles preserve their semantics. The profile is not
the M7.3 concrete native-byte decoder: it establishes universal source
and stack-body correctness, exact regenerated executable bytes and the
file-size bound. The machine encoder and input/output adapters are trusted.

## Usage

```sh
export NIYAM_LEAN=/path/to/lean
bundle="$(cargo run --locked -q -p niyam-cli -- build-input examples/input_add.nym 512)"
"$bundle/program" 41
"$bundle/program" 100
cargo run --locked -q -p niyam-cli -- verify-input "$bundle" 512
```

One executable prints 42 and 101 respectively, without recompilation.
The program accepts exactly one argument made of 1–20 ASCII decimal
digits, no sign or whitespace. Leading zeroes count toward the digit
limit. Parsing checks U64 overflow on multiply-by-ten and addition.
Malformed/missing/extra input, overflow or a violated precondition
exits status 2 without stdout. Output uses the existing decimal formatter.

## Supported source

Exactly one function named main with one U64 parameter (not named result)
and U64 result. Body is an expression containing the parameter, U64
literals, +, - and *. The existing universal interval prover supports
conjunctions of parameter/literal comparison bounds and supported
postconditions. No local bindings, calls, division, branches, input effects
inside the source expression or multiple parameters. A mathematical proof
must establish safe arithmetic and the postcondition for every input
satisfying the precondition. Unsupported/unprovable programs fail closed.
The 128 AST-visit cap and 512-byte image cap remain. These are implementation
limits, not mathematical restrictions on the meaning of U64.

## What the certificate proves

The generated input.lean includes Core, Runtime and Input models. The
existing universal helper theorem establishes source evaluation and
postcondition for every Fin(2^64) satisfying the declared precondition.
Input.lean adds an arithmetic-tree-to-stack compiler and a generic
compile_correct theorem: if source evaluation succeeds, the compiled
structured stack code produces that same result with any saved operand
prefix and input slot. The kernel binds the generated arithmetic tree
to the actual lowered source expression and the emitted stack-body Code
to the formal tree compiler, then proves input_ok for every permitted
argument. All required axiom reports are checked. This does not yet prove
the machine implementation of decimal parsing, precondition guard
lowering, final stack cleanup, formatting or real ABI and stack mapping;
those remain trusted and tested. The arithmetic instructions still have
hardware fault guards. Proof-guided removal is M7.5, not implemented here.

The bundle contains program.nym, input.lean, size.lean, program, and
manifest.txt. Verify regenerates the source proof and complete executable,
compares actual bytes exactly and checks exact size and manifest; it never
runs the supplied executable. Manifest hashes alone are not authentication.
No verifier/proofs embedded, no standard library or mandatory runtime in
the emitted ELF. Build and replay require Lean. Binary size is proved
against the literal complete ELF with the existing independent byte-count
certificate. No new Rust unsafe code or external dependencies.

## Measured native examples

Linux x86-64, Rust 1.101.0, Lean 4.19.0. The same 441-byte add image
returns 42 and 101 for inputs 41 and 100; the same 446-byte square image
returns 1681 and 10000. The proof and size replay passed before execution.
See BENCHMARKS.md and benchmarks/input-size-linux-x86_64.tsv.
No new comparative speed claim; proof work happens offline.


The separate M7.5 `build-input-opt` profile can omit body arithmetic fault
branches after additional axiom-free proof replay. The M7.4 guarded
commands and their bundle format remain unchanged. See INPUT_OPTIMIZATION.md.
