# M8.2 — two-state conservation loops (experimental)

This opt-in profile extends M8.1 to two simultaneous unsigned state
values with a developer-declared relational invariant, not just two
independent intervals. It does not extend the core evaluator.

```nym
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result <= 100
{
    repeat_pair(n, 20, 80, left + right == 100,
        if left < 50 { pair(left + 3, right - 3) } else { pair(left - 7, right + 7) }, left)
}
```

## Supported shape

One unary U64 main, no local bindings, a literal precondition count
bound (0 through 10,000,000), literal seeds, conservation
`left + right == T` with U64 total T, and `ensures result <= B` for
literal B >= T. The final argument projects either left or right.
Every action reads the same previous pair. Supported actions are
`pair(left,right)`, `pair(right,left)`, `pair(A,B)` (literal reset
with A+B=T), `pair(left-K,right+K)` and
`pair(left+K,right-K)` for equal literal K. A single conditional may
select between actions using `if left < P` or `if right < P`,
with 0 < P <= T. Both arms must preserve the invariant for all states
satisfying their respective guards, not just sampled reachable states.
A nonzero unguarded transfer is rejected; the donor might be zero.
No nested conditions, arbitrary tuple expressions, mutable references,
iteration-dependent invariants or generalized relational predicates yet.

## Proof and execution

The source bridge proposes a branch witness; Lean 4.19.0 checks the
instantiated preservation theorem and inductive checked-model theorem.
Conservation plus a guard on one state bounds the other. The model
proves that every admitted count preserves the total, both results
fit U64, checked subtraction cannot borrow, addition cannot overflow,
checked execution agrees with the mathematical model, the abstract
iteration count is exact, and the projected result respects its
declared upper bound. Zero iterations return the corresponding seed.

```sh
export NIYAM_LEAN=/path/to/lean
cargo build --release --locked -p niyam-cli
bundle=$(target/release/niyam build-pair-loop examples/pair_loop.nym 512)
target/release/niyam verify-pair-loop "$bundle" 512
"$bundle/program" 3
# 29
```

The ELF is emitted directly for Linux x86-64; the two states and
countdown stay in separate registers and the body has no additional
arithmetic checks. The verifier regenerates the proof, exact executable
bytes and size proof; rewriting the executable and its manifest hash
does not pass. Bundle source and proof are not secret. The same-folder
manifest is not publisher authentication: an entirely replaced valid
source/proof/executable bundle needs a separately trusted digest or
signature to establish identity. Source-to-model bridge, machine
encoding, native branch/countdown semantics, platform and input/output
adapters are still trusted. This is not a machine-code correctness,
general memory safety, or security proof.

Run `NIYAM_LEAN=/path/to/lean bash benchmarks/pair-loop-size.sh` to
reproduce the measured exact binary sizes and cross-checked outputs.
