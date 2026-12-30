# Foundation roadmap

## Index

- Upstream track names: approved schedule and P1 boundary
- m1 — M1 M2 M8: core language, ownership and native control flow
- m2 — r7 and r9: verified direct ELF backend and execution scalability
- m3 — r10: select and validate the AI workload
- m4 — M3 M4 M5: reuse, effects and concurrency

## Upstream track names

Lowercase milestone IDs index this plan. In the [root language roadmap](../ROADMAP.md), r7 maps to the M6/M7 verified direct ELF backend, r9 maps to E1 through E6 for execution and scalability, and r10 maps to the AI track. The approved order is M1/M2/M8 → r7 and r9 → r10 → M3–M5. Existing experimental slices and the E, AI and IO1 entries in the root roadmap carry their documented scope.

P1 is the active, approved synthetic benchmark diagnosis, with no track advancement. Preserve exact output checks, repeatable timings, raw results and caveats from the [P1 protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol). Execute future gates on pinned Linux x86-64 with `NIYAM_LEAN` set per the [runbook](RUNBOOK.md).

## m1 — M1 M2 M8

### Parts

- M1 — canonical typed IR (`niyam-ir-v1` / `core-model-v1`), safe-Rust SHA-256 artifact hashing, AST/IR/`BigNat` reference parity, modular universal contract checking (`guard_modular`), formal IR-to-core lowering correspondence (`ir_lower_program_correct`), library-mode checking, and fail-closed `niyam-bundle-v4` artifact rejection implemented and checked axiom-free in `proofs/Core.lean`. test: `timeout 600s cargo test --workspace --locked` exercises reference evaluation, admission, and rejection, and `timeout 120s "$NIYAM_LEAN" proofs/Core.lean` verifies all 13 axiom-free named core theorems.
- M2 — finish ownership, borrow, cleanup and negative cases in the [memory model](../MEMORY_MODEL.md). test: `timeout 120s "$NIYAM_LEAN" proofs/Memory.lean` checks the current ownership model.
- M8 — finish the native control-flow and resource gates, including multiple mappings, indexing and branching cleanup identified in the [handover](../NIYAM_MASTER_HANDOVER.md#4-main-language-history-and-remaining-gates). test: `timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --workspace --locked -- --ignored` exercises native execution and certificate replay.

### Verify

```sh
timeout 600s cargo test --workspace --locked
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --workspace --locked -- --ignored
timeout 120s "$NIYAM_LEAN" proofs/Core.lean
timeout 120s "$NIYAM_LEAN" proofs/Memory.lean
timeout 120s "$NIYAM_LEAN" proofs/HeapMachine.lean
```

Review proof coverage and remaining trust against all three upstream gates. Current prototype checks are baseline evidence.

## m2 — r7 and r9

### Parts

- r7 — finish the M6/M7 verified direct ELF backend. The [minimal ELF backend](../TINY_BACKEND.md) and [independent native-byte checks](../NATIVE_VERIFICATION.md) provide the baseline for exact artifact replay, output agreement and size budgets. test: `timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli tiny_proof_budget_and_tamper_gate -- --ignored --exact` checks the direct ELF size budget, bundle replay and tamper rejection.
- r9 — finish [E1 through E6](../ROADMAP.md#e--verified-execution-and-scalability-parallel-track). The baseline covers the [execution graph and host streaming](../EXECUTION_GRAPH.md) in E1, the [source-bound DAG](../COMPILER_DAG.md) in E2 and the [native stream](../NATIVE_STREAM.md) in E3. E4 through E6 cover native parallel scheduling, algebraic optimization, scalable streams and distributed execution. test: `timeout 600s cargo test --locked -p niyam-cli --test cli execution_graph_and_stream_commands -- --exact` checks exact graph and host stream outputs. The Verify section includes the E2 and E3 checks.

### Verify

```sh
# r7
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli tiny_proof_budget_and_tamper_gate -- --ignored --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli native_checked_profiles_and_replay -- --ignored --exact
# r9
timeout 600s cargo test --locked -p niyam-cli --test cli execution_graph_and_stream_commands -- --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli compiler_dag_source_bound_cli -- --ignored --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli native_stream_bundle_and_forged_hash_rejection -- --ignored --exact
```

Exact future acceptance criteria and commands for r7 and r9 are pending. Record the baseline output and host limitations, then record track completion evidence when the criteria are set.

## m3 — r10

### Parts

- Select the [AI track](../ROADMAP.md#ai-track--parallel-to-executionscalability) workload internally once M1/M2/M8 are complete. Execute r10 after r7 and r9 are finished. test: `inmem roadmap status` displays foundation milestone status for review against the approved sequence.
- Define reference outputs and named independently checked properties for the chosen workload. Record artifact and trust coverage and reproduce performance and resource data for the first commercial deliverable. test: `timeout 900s python3 benchmarks/ternary-model.py` exercises the existing checkpoint reference comparison.

### Verify

```sh
timeout 120s "$NIYAM_LEAN" proofs/TernaryModel.lean
timeout 900s python3 benchmarks/ternary-model.py
```

These commands exercise the existing [synthetic checkpoint baseline](../AI_MODEL.md). Record the workload-specific exact-output, proof and measurement commands when the internal workload selection is made.

## m4 — M3 M4 M5

### Parts

- M3 — demonstrate pinned pure Rust reuse behind an explicit wrapper and trust manifest. test: `timeout 600s cargo test --workspace --locked` runs baseline tests and the wrapper boundary fixtures once implemented.
- M4 — apply typed capabilities and prove or test the specified effect and sandbox boundaries. test: `timeout 600s cargo test --workspace --locked` runs the capability and denial fixtures once implemented.
- M5 — specify deterministic scheduling and exercise replay, cancellation and ownership. test: `timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --workspace --locked -- --ignored` runs the baseline proof suite and new checker-backed cases once implemented.

### Verify

```sh
timeout 600s cargo test --workspace --locked
timeout 600s cargo clippy --workspace --all-targets --locked -- -D warnings
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --workspace --locked -- --ignored
```

Require the future interop, effects and concurrency fixtures and their precise claims in addition to these baseline commands. The [root gates](../ROADMAP.md) define acceptance.
