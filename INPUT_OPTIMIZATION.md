# M7.5 — proof-driven arithmetic check elimination (experimental)

The opt-in `build-input-opt` / `verify-input-opt` profile accepts the same
single-function, one-runtime-U64, interval-constrained arithmetic fragment
as M7.4. The guarded profile is unchanged.

For every U64 argument satisfying the source precondition, the generated
axiom-free theorem `optimized_ok` establishes a successful checked stack
result, the same result in the abstract unchecked word evaluator, no
carry/borrow at any body arithmetic instruction, and the source postcondition.
`unchecked_correct` is by structural induction on the arithmetic tree and
uses the existing native abstract word lemmas for addition, subtraction and
multiplication. The theorem binds the actual structured stack body. It
does not assume that wrapping arithmetic equals mathematical arithmetic.

Only the six-byte conditional fault branch after each body ADD, SUB and MUL
is removed. The argument parser (including arithmetic overflow in decimal
conversion), arity, input bounds and output/exit handling remain unchanged.
Unsupported expressions and unproved arithmetic fail before publication.
The new bundle includes input.lean, optimization.lean and size.lean;
verification replays the proofs and compares the complete regenerated ELF
bytes, then checks the separately versioned manifest. Proofs stay outside
the executable. No new Cargo dependencies or unsafe Rust.

```sh
export NIYAM_LEAN=/path/to/pinned/lean
bundle="$(cargo run --locked -q -p niyam-cli -- build-input-opt examples/input_add.nym 435)"
"$bundle/program" 41
cargo run --locked -q -p niyam-cli -- verify-input-opt "$bundle" 435
```

Trust boundary: Lean and its execution environment, source/parser/lowering,
native admission guard semantics, ELF/ABI, parser and output adapters, and
native encoding remain trusted. The optimization proof is conditional on
the source precondition, not a universal theorem about the emitted ELF or
a formal proof that machine input guards implement source predicates.
The original guarded profile is available for defense in depth. This is
not a full compiler verification or a claim of absolute security.
The size comparison is against Niyam's identical guarded input backend.
One fewer conditional instruction per arithmetic operation is a static
instruction-count result, not a measured speedup.

Reproduce: `NIYAM_LEAN=/path/to/lean bash benchmarks/input-opt-size.sh`.


M7.6 is available as a separate `build-input-rewrite` profile that checks
arithmetic tree rewriting before lowering. M7.5 remains unchanged.
See INPUT_REWRITE.md.
