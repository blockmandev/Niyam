# M7.6 — proof-checked arithmetic rewriting (experimental)

The opt-in `build-input-rewrite` and `verify-input-rewrite` profile
accepts the M7.4 single runtime U64 arithmetic fragment. The original
source proof is checked before generating a rewrite, so an invalid source
cannot be rescued by discarding its unsafe operation. M7.4 and M7.5
commands and bundle formats remain available.

## Transformation rules

| Original | Replacement | Condition |
| --- | --- | --- |
| x + 0, 0 + x, x - 0 | x | Successful original checked evaluation |
| x * 1, 1 * x | x | Successful original checked evaluation |
| x * 0, 0 * x | 0 | Successful original checked evaluation (including x) |
| Literal +, -, * | Checked literal result | Rust checked proposal, exact Lean equality by reduction |

The recursive pass simplifies children before their parent. Rust proposes
a new tree plus a composition of witnesses. Lean's `Preserves` relation
means every **successful** original evaluation on a U64 argument has the
same successful numeric result in the destination. It does not claim
arbitrary failing expressions preserve faults after a rewrite. For every
argument meeting the original precondition, the original universal source
theorem already proves successful evaluation including intermediate operations.

The generated `rewrite_ok` certificate relates the exact original and
proposed trees. `rewrite_compile` binds the actual structured stack code
to the rewritten tree. `rewritten_ok` proves original checked stack
execution, rewritten checked stack execution, rewritten unchecked word
execution (every removed arithmetic carry/borrow guard false), and the
original source postcondition all share one result. All required reports
must be axiom-free. The native input parser and precondition remain guarded.

```sh
export NIYAM_LEAN=/path/to/pinned/lean
bundle="$(cargo run --locked -q -p niyam-cli -- build-input-rewrite examples/input_rewrite_identity.nym 387)"
"$bundle/program" 41
cargo run --locked -q -p niyam-cli -- verify-input-rewrite "$bundle" 387
```

The new external certificate is `rewrite.lean`; the manifest profile is
`niyam-input-rewrite-v1`. Replay regenerates proof text and compares
the entire native image, rejecting substituted bytes even if a recorded
hash is changed. No proof engine is linked into the executable.

Trust boundary: parser/source-model translation, native admission guard
semantics, machine encoder, Linux ELF/ABI, input/output adapters and pinned
Lean environment remain trusted. This milestone proves arithmetic tree/stack
and abstract word correspondence, not universal emitted machine-code
semantics. The original universal interval proof fragment still restricts
which source postconditions and preconditions are accepted. No new syntax,
libraries, dependencies or unsafe Rust.

Reproduce size results with `NIYAM_LEAN=/path/to/lean bash benchmarks/input-rewrite-size.sh`.
These are deliberately redundant arithmetic fixtures that demonstrate the
specific optimization; they are not representative application benchmarks
or measured runtime speedups.


The opt-in M7.7 compact profile independently checks an abstract
instruction-selection plan over this rewrite before emitting compact
native code; see INPUT_COMPACT.md. The M7.6 profile remains available.
