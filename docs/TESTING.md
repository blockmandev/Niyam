# Verification and testing

## Index

- Workspace checks: exact baseline commands
- Proof and performance evidence: acceptance expectations

## Workspace checks

Run from the repository root. These Linux time bounds follow the Rust and reference-model CI job budgets.

```sh
timeout 600s cargo fmt --all -- --check
timeout 600s cargo test --workspace --locked
timeout 600s cargo clippy --workspace --all-targets --locked -- -D warnings
timeout 900s "${NIYAM_LEAN:?set the pinned Lean executable}" proofs/Core.lean
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --workspace --locked -- --ignored
```

The [CI workflow](../.github/workflows/ci.yml) lists the full Lean model checks, axiom policy checks and AI1 native template byte comparison. The ignored integration suite requires pinned Lean and Linux x86-64.

## Proof and performance evidence

Cover positive and rejected programs, arithmetic edges, malformed or changed bundles, tool failure and applicable reference/native differential cases. Record theorem scope and axiom checks alongside test results. For P1, establish exact parity before timing and keep raw samples, environment and limitations with the results. See [proof setup](../proofs/README.md) and [benchmark methodology](../BENCHMARKS.md).
