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

Cover positive and rejected programs, arithmetic edges (`0`, `u64::MAX`, overflow/underflow, division/remainder by zero), unbounded contract literals (`> u64::MAX`), canonical typed IR round-trip and topological order independence, AST-vs-IR differential evaluation parity, modular helper-to-helper and library-mode proof admission, malformed or version/hash-mismatched IR and bundle artifacts (`niyam-ir-v1`, `core-model-v1`, `niyam-bundle-v4`), tool failure, and applicable reference/native differential cases. Record theorem scope and axiom checks (including all 13 axiom-free named theorems in `proofs/Core.lean`) alongside test results. For P1, establish exact parity before timing and keep raw samples, environment and limitations with the results. See [proof setup](../proofs/README.md) and [benchmark methodology](../BENCHMARKS.md).
