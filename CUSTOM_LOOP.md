# M8.1 — developer-defined bounded loop invariants

This is the first custom-loop profile, not unrestricted general-purpose
`while`, mutation, nested loops, effects or multiple state variables.
The ordinary parser parses a call expression; only this opt-in profile
recognizes `repeat_verified` and the scoped name `state`.

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result >= 1 && result <= 99
{
    repeat_verified(n, 3, state >= 1 && state <= 99,
        if state < 50 { state * 2 + 1 } else { state - 49 })
}
```

Arguments: runtime iteration count, literal initial state, a developer
specified inclusive interval invariant, and the state transition
expression. Both endpoints and all arithmetic literals are U64. The
iteration bound is a declared literal of at most 10 million. The sole
main argument must not be named `state`; `state` is the previous
iteration's immutable value available only inside the invariant and
transition. At zero iterations the seed is returned. Every iteration
evaluates exactly one transition expression; the other branch is not
evaluated. The result is the final state.

## Supported source fragment

- Single unary U64 main; no external calls, locals or mutable references.
- Literal initial state; exact count guard `n <= limit`.
- Invariant `state >= lo && state <= hi`.
- Postcondition `result >= lo2 && result <= hi2`; the invariant must
  imply it (it may be wider than the invariant).
- Step is a state/literal expression using +, *, or subtraction by a
  literal; alternatively a single top-level `if state < pivot` with
  two such expressions. Both branch intervals must be nonempty; no
  nested conditional, division, variable subtraction, or loop-index
  expression in this slice. At most 32 expression-tree nodes.
- Rust's conservative range candidate generator rejects an unproved
  range, overflow, underflow, invalid seed or false postcondition.
  Correlations between expressions are not inferred; some safe programs
  will be rejected. No unchecked fallback and no user-supplied tactics.

## Proof and native artifacts

[CustomLoop.lean](proofs/CustomLoop.lean) defines mathematical evaluation,
checked U64 expression evaluation, compositional range witnesses, checked
transition evaluation and structural recursion on the remaining count.
For every admitted state the generated `preservation` theorem proves
evaluation succeeds and the next state stays within the declared
interval. The axiom-free `program_ok` theorem instantiates initialization
and induction, proves the stated final postcondition, exact checked
iteration count and mathematical source agreement. Both theorem
statements bind the parsed transition and bounds. Multiplication and
addition are proved to fit U64 and literal subtraction is proved
nonnegative for all admitted states in the selected branch.

The source-to-Lean/compact-plan translation, native x86-64 instruction
encoding, actual backward branches/countdown register, stack use and
admission/I/O adapters are still trusted. The certificate establishes
checked abstract source behavior, not a universal machine-code theorem.
The runtime ELF uses the existing compact emitter with fixed-width
forward relocations and a real backwards branch, no embedded proof
checker. Verification regenerates source proof and exact binary bytes,
checks the size budget and manifest. Bundle-local hashes are records,
not external authenticity signatures.

```sh
export NIYAM_LEAN=/absolute/path/to/lean-4.19.0/bin/lean
bundle="$(cargo run --locked -q -p niyam-cli -- build-custom-loop examples/custom_loop.nym 512)"
"$bundle/program" 10000000
cargo run --locked -q -p niyam-cli -- verify-custom-loop "$bundle" 512
```

A second example, [custom_loop_saturating.nym](examples/custom_loop_saturating.nym),
implements a saturating counter by a user-defined conditional transition.
Both are real runtime loops with one statically bounded count and neither
requires native heap allocation. No claim of general memory safety or
cryptographic suitability.

Next steps: structured general loop syntax and state tuples, relational
and iteration-dependent invariants, richer branch refinement, arbitrary
decreasing measures, and independently checked native backward-branch
semantics. See [ROADMAP.md](ROADMAP.md).
