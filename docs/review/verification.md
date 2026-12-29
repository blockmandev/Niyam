# Verification area review

## Index

- Inventory: indexed documentation coverage
- Responsibilities and callers: current workspace paths
- Findings: runner, tests and possible reorganization

## Inventory

`code_orphans` reported 713 indexed definitions without doc comments in the selected checkout. It found 468 under `crates`, including 204 functions and 129 methods, and 245 under `benchmarks`. It reported no entries under `proofs`. A check of `proofs/Core.lean` confirmed that the index does not cover that Lean file. The tool measures documentation coverage. There are no new or modified function definitions in this onboarding change.

## Responsibilities and callers

| Area | Responsibility and callers |
| --- | --- |
| [Syntax](../../crates/niyam-syntax/src/lib.rs) | Parses span-annotated source for CLI evaluation and proof admission. Core consumes its AST and diagnostics. |
| [Core](../../crates/niyam-core/src/lib.rs) | Checks names, types, contracts and acyclic calls. Returns `CheckedProgram` to CLI evaluation and closed-source, input, DAG and runtime proofs. |
| [Evaluation](../../crates/niyam-eval/src/lib.rs) | Implements the checked reference evaluator used by CLI `eval`, closed proof witness search and DAG reference comparison. |
| [Ownership](../../crates/niyam-ownership/src/lib.rs) | Parses the closed resource trace for the [proof memory adapter](../../crates/niyam-proof/src/memory.rs), whose public checker is called by CLI `memory-check`. |
| [Proof bridge](../../crates/niyam-proof/src/lib.rs) and [Lean models](../../proofs/README.md) | Build source-bound obligations and check them with Lean for CLI admission and profile verification. CI also checks the models and their axiom policy directly. |
| [CLI and native profiles](../../crates/niyam-cli/src/main.rs) | Dispatch checks and builds, and run or verify artifacts. Integration tests call the CLI. Native profile tests execute generated binaries. |
| [CI](../../.github/workflows/ci.yml), [examples](../../examples/) and [benchmarks](../../benchmarks/) | CI provisions tools and runs the Rust and model checks. Examples support CLI and proof tests and documented invocations. Standalone harnesses call CLI profiles or comparison programs. |

## Findings

- Windows intake reported two proof unit-test failures, including `rejects_non_decreasing_and_unsafe`, and an `unused_mut` Windows Clippy failure at `Scratch::create`. Its `DirBuilder` is mutated only under the Unix configuration.
- Ubuntu pointed directly at the Windows checkout reproduced `while_loop::tests::rejects_non_decreasing_and_unsafe` and `heap_machine::tests::heap_admission_and_lifetimes`. Their LF-only replacements left the CRLF `include_str!` examples unchanged, so the negative cases passed the original valid text to admission. The index stores both fixtures with LF. This is a checkout finding separate from the Linux CI-byte snapshot check.
- Five native executable launches on Windows-backed scratch failed with `No such file or directory`. All five passed on executable Linux tmpfs at the checkout-relative scratch path. Use Linux-native build and executable scratch for the baseline.
- [Tiny build](../../crates/niyam-cli/src/tiny.rs) and [native-checked build](../../crates/niyam-cli/src/native_checked.rs) duplicate private staging, permissions, byte readback and atomic publication. A future approved change can share staging and publication while preserving each profile's checks, manifest and verifier.
- The call paths inspected did not establish dead code. Check profile entry points and callers before proposing removal.
