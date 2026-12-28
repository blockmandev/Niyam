# Workspace architecture

## Index

- Compiler and checker: the pipeline and assurance boundary
- Layout: current paths and dependency directions

## Compiler and checker

The CLI coordinates syntax, typed core validation, reference evaluation, proof checking and profile-specific code generation or artifact replay. Rust orchestration may propose witnesses. The independent Lean checker validates the obligations for the supported fragment. The checker, proof plumbing, source lowering and unmodeled native layers remain trusted where the profile says so.

The [root architecture](../ARCHITECTURE.md) describes the compiler pipeline and target design. See [proof models](../proofs/README.md), [native verification](../NATIVE_VERIFICATION.md) and the [security model](../SECURITY_MODEL.md) for the checked boundaries.

## Layout
Generated from `.incord/layout.toml` by `inmem layout render --write`. Do not edit it by hand: change the layout file, get it approved, and render again.

```text
(root)                   root files allowed: Cargo.toml, Cargo.lock, rust-toolchain.toml, LICENSE, .gitignore, *.md
.github/workflows/       Existing workspace checks and independent reference-model CI. (may use: crates/niyam-cli, crates/niyam-core, crates/niyam-eval, crates/niyam-ownership, crates/niyam-proof, crates/niyam-syntax, proofs, examples)
.incord/                 Watchman workspace layout and project monitor configuration.
benchmarks/              Standalone research and comparison harnesses plus historical measurements. (may use: crates/niyam-cli, examples)
crates/niyam-cli/        Headless CLI, native backend profiles and integration tests. (may use: crates/niyam-syntax, crates/niyam-core, crates/niyam-eval, crates/niyam-proof, examples)
crates/niyam-core/       Core type and program validation. (may use: crates/niyam-syntax)
crates/niyam-eval/       Checked reference evaluation. (may use: crates/niyam-syntax, crates/niyam-core)
crates/niyam-ownership/  Experimental resource trace input and ownership model values. (may use: crates/niyam-syntax)
crates/niyam-proof/      Obligation generation, model integration and independent Lean checker invocation. (may use: crates/niyam-syntax, crates/niyam-core, crates/niyam-eval, crates/niyam-ownership, proofs)
crates/niyam-syntax/     Lexer, parser, syntax trees and source locations.
docs/                    Indexed foundation documents pointing to the authoritative root specifications.
examples/                Input programs and traces for documented workflows and tests.
proofs/                  Pinned Lean checker selection and executable formal models.
```
