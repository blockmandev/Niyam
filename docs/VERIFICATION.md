# Verification

## Index

- Provisioning: pinned Linux runner and checker
- Running checks: workspace baseline and proof replay
- Assurance boundary: what each proof or check establishes

## Provisioning

Use Linux x86-64 with the pins in [STACK.md](STACK.md). The [CI workflow](../.github/workflows/ci.yml) specifies Ubuntu 24.04, the minimal Rust profile and the Lean distribution step. Verify the Lean archive with the CI SHA-256 before extraction and set `NIYAM_LEAN` to the resulting executable.

```sh
rustup toolchain install 1.101.0 --profile minimal --component clippy --component rustfmt
export NIYAM_LEAN="${RUNNER_TEMP:?set the runner scratch path}/niyam-lean/bin/lean"
test "$(uname -s):$(uname -m)" = Linux:x86_64
rustc --version | grep -F 'rustc 1.101.0 '
"$NIYAM_LEAN" --version | grep -F 'version 4.19.0'
```

Use the selected revision's file bytes. When the app checkout has Windows line-ending conversion, create and extract the archive inside the Linux runner. Use `git archive --format=tar --output="$RUNNER_TEMP/selected-tree.tar" "$revision"` against the selected Git tree and verify the extracted files against its blobs before running checks. For onboarding, overlay only the reviewed documents and recheck the other files. Use Linux-native build and executable scratch storage.

## Running checks

From the repository root, run the locked workspace baseline.

```sh
timeout 600s cargo test --workspace --locked
```

[TESTING.md](TESTING.md) lists formatting, linting and the separate Lean-backed integration run. Use the CI proof commands for the applicable model and axiom policy. The [CLI runbook](RUNBOOK.md) and [README build and replay example](../README.md#universally-checked-function-and-native-program) cover a source check and executable bundle. Record revision, runner and tool versions, commands, exit codes, passed/failed/ignored counts and failing diagnostics. See the [verification review](review/verification.md) for checkout findings.

## Assurance boundary

| Evidence | Scope |
| --- | --- |
| Closed-main certificate | Lean checks typing, definedness and the concrete witness of the modeled source, with applicable contracts and reached call guards. The evaluator proposes the witness. |
| Universal numeric helper theorem | The interval-supported helper subset is checked for all typed inputs satisfying the precondition. General modular calls and formal source-lowering correspondence remain open. |
| Ownership certificate | A closed resource trace proves its specified transitions, prefix budget and cleanup in the separate model. Allocator correspondence is a separate obligation. |
| Runtime or native profile | Byte replay and size budgets give artifact evidence. Instruction correspondence applies to the explicitly modeled subset. |

Trust the pinned Lean kernel and approved axioms. The parser, source-to-model translation, proof plumbing and unmodeled portions of each profile remain in the trusted base. The Rust-backed profile also trusts rustc and the linker. Loading, syscall adapters and platform behavior remain assumptions where the theorem does not cover them. Strict admission rejects an unsupported obligation, failed checker or rejected proof. Tests, solver verdicts, hashes and rebuilds cannot establish a theorem by themselves. See the [root architecture](../ARCHITECTURE.md), [proof model](../proofs/README.md) and [security guide](SECURITY.md).
