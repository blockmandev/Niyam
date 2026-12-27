# M7.9 — experimental bounded native repetition

A deliberately restricted first loop profile, not general mutable variables,
arbitrary loop bodies, nested loops, or an extension of the default evaluator.
The existing parser recognizes a normal call expression; only this new
profile recognizes the `repeat_bounded` intrinsic.

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result < 100000
{
    repeat_bounded(n, 7, 50000, 7919, 40009, 100000)
}
```

The six intrinsic arguments are the runtime count, static seed, pivot,
increment, decrement and exclusive state bound. Starting from the seed,
repeat exactly n times:

- if the current state is below the pivot, add the increment;
- otherwise subtract the decrement;
- return the final state (the seed for n = 0).

Only a single main with one U64 parameter, literal count limit, matching
literal result bound, and precisely this body is admitted. Constants fit U32.
The count limit is at most 10 million. The bridge rejects sources unless
seed < bound, pivot + increment <= bound, and decrement <= pivot.
Therefore, on the add path the result is less than pivot + increment,
hence below bound; on the subtract path decrement <= state, and the
result is at most the previous state. The bound fits a U64 word. The
remaining count is structurally decreasing by one from the admitted n.

```sh
export NIYAM_LEAN=/absolute/path/to/lean-4.19.0/bin/lean
bundle="$(cargo run --locked -q -p niyam-cli -- build-input-loop examples/input_loop.nym 512)"
"$bundle/program" 10000000
cargo run --locked -q -p niyam-cli -- verify-input-loop "$bundle" 512
```

Lean checks the universally quantified `program_ok` theorem, which
instantiates the standalone axiom-free `safe_step` and `loop_ok` lemmas
in [proofs/InputLoop.lean](proofs/InputLoop.lean). It proves abstract
word/source agreement, no accumulator wrap/borrow, final value below the
stated bound, and exactly n iterations; no unrolling per input and no
proof engine in the native executable. The source AST bridge and native
encoding remain trusted. The generated ELF implements a real backwards
branch with a runtime countdown, no bound checks in the admitted loop
body and reused decimal argv/exit adapters. Byte-count certificates and
verification independently regenerate exact bytes. Bundle-local hashes
record consistency, not identity with an external signed release.

## Scope and trust

Native x86-64 opcode semantics (including branch/countdown/flags), ELF/OS,
parsing/guard and output adapter are not covered by the abstract theorem.
The exact byte check is not a machine-code correctness theorem. This
profile rejects invalid syntax or invariant requirements before emission,
bounds attacker-controlled runtime work by the declared limit, and makes
no claim of general resource safety, confidentiality, or cryptographic
suitability. The recurrence is a benchmark, **not** a random number
generator or cryptographic primitive. The ordinary language checker still
rejects unknown `repeat_bounded` calls. General verified loop invariants,
arbitrary state and effects, and machine-level backward-branch validation
remain future work.

See [benchmark protocol](benchmarks/loop-comparison/README.md).
