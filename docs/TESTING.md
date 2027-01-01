# Verification and testing

## Index

- Workspace checks: exact baseline commands
- Proof and performance evidence: acceptance expectations
- Track test matrices: r7, r9 and r10 positive, negative and measurement gates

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

## Track test matrices

Each track requires the m1 baseline commands above plus its track-specific checks on pinned Linux x86-64 (`rustc 1.101.0`, checksum-verified Lean `4.19.0`, Git blob LF bytes, and Linux-native executable scratch). See [ROADMAP.md](ROADMAP.md) and [VERIFICATION.md](VERIFICATION.md) for entry criteria and trusted computing base boundaries.

### r7 — M6–M7 verified direct ELF x86-64 backend

- **Positive checks:** Exact byte regeneration, ELF64 header/segment validation, byte-budget compliance, and runtime output agreement across `tiny_proof_budget_and_tamper_gate`, `native_checked_profiles_and_replay`, `compact_input_proof_replay_and_tamper_rejection`, and `compact_io_bundle_replay_and_forged_proof_hash` in `crates/niyam-cli/tests/cli.rs`.
- **Negative checks:** Tampered executable even with recomputed manifest SHA-256; mutated ELF header/segment/instruction bytes; invalid dormant branch path or mismatched join stack depth; malformed or overflowing decimal `argv`; exceeded byte budget; stale/forged bundles; and missing pinned `NIYAM_LEAN`.
- **Proof and TCB boundary:** Check `proofs/Runtime.lean`, `proofs/Native.lean`, `proofs/NativeControlFlowTests.lean`, `proofs/Input.lean`, `proofs/InputOptimize.lean`, `proofs/InputRewrite.lean`, `proofs/InputCompact.lean`, and `proofs/NativeIO.lean` axiom-free. OS ELF loader, syscall ABI, CPU ISA beyond the modeled subset, and unproved wrapper setup/exit remain trusted.

### r9 — E1–E6 verified execution and scalability

- **Positive checks:** `execution_graph_and_stream_commands` (Kahn order and deterministic host streaming), `compiler_dag_source_bound_cli` (E2 source-bound DAG replay), and `native_stream_bundle_and_forged_hash_rejection` (E3 fused 73-byte core and exact ELF regeneration) in `crates/niyam-cli/tests/cli.rs`, with zero regressions in m1 tests.
- **Negative checks:** Cyclic graphs in Kahn planning; forged ranks or missing data/fault dependencies; non-eager/unsupported syntax; out-of-contract stream inputs; queue/buffer/quota exhaustion; forged bundle/stream hashes; scheduling-dependent output or fault-order mutations; and missing pinned `NIYAM_LEAN`.
- **Proof and measurement:** Check `proofs/ExecutionGraph.lean` (pinned `propext`-only subset), `proofs/CompilerDag.lean`, `proofs/NativeStream.lean`, and `proofs/OptimizationLaws.lean` (axiom-free). Check exact parity *before* timing; collect at least 15 repeated samples after warmup on pinned Linux x86-64 with raw TSV/CSV/JSON artifacts, median/dispersion/tail latency, RSS, and environment metadata per [BENCHMARKS.md](../BENCHMARKS.md) and the [P1 protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol). Host Rust schedulers, OS threads/NUMA, and E6 network faults remain trusted unless separately proved.
  - **Portable status (30 December 2026, Windows x86-64):** `execution_graph_and_stream_commands` (0.10s, exit 0), `compiler_dag_source_bound_cli` (18.31s, exit 0), standalone `benchmarks/r9-scalability-p1.rs` tests (9/9, 1.43s, exit 0) and `--parity-only` (`PARITY_GATE_OK stream=22 dag=36 opt=8 dist=8 negative_rejected=9`, exit 0), and all 4 r9 Lean `4.19.0` models passed. `native_stream_bundle_and_forged_hash_rejection` is `SKIP_HOST_CAPABILITY` on Windows and runs on the pinned Linux x86-64 runner.
  - **r7 portable status (30 December 2026, Windows x86-64):** `tiny_proof_budget_and_tamper_gate` (176.72s, exit 0), `native_checked_profiles_and_replay` (493.72s, exit 0), `compact_input_proof_replay_and_tamper_rejection` (112.05s, exit 0), `compact_io_bundle_replay_and_forged_proof_hash` (41.97s, exit 0), `tests/r7_direct_elf.rs` (1/1, exit 0), and all 7 r7 Lean `4.19.0` models (100% axiom-free) passed. Linux x86-64 native ELF execution branches inside r7 tests run on the pinned Linux runner.

### r10 — AI1–AI10+ experimental synthetic ternary inference

- **Scope and selected workload:** Experimental synthetic ternary inference only — not production trained-model serving, GGUF/safetensors compatibility, BitNet/llama.cpp parity, full machine-code verification, or natural-language quality claims. Selected internally from the [AI1 packed kernel baseline](../AI_KERNEL.md), the [AI10 `NYMMDL01` synthetic checkpoint baseline](../AI_MODEL.md), and indexed `benchmarks/ternary-session.rs` `stream-*`/`stream-fixed-*` modes via `benchmarks/ternary-sparse.rs` `main`. `m1` and `m2` remain marked done per owner decision while managed Linux x86-64 native ELF execution (`r7`) and pinned Linux P1 hardware telemetry (`>= 15` samples, `r9`) remain prerequisites before final `r10` closeout and `M3`–`M5`.
- **Positive and oracle parity checks:** `ai_kernel_bundle_and_forged_hash_rejection` in `crates/niyam-cli/tests/cli.rs` (portable bundle/proof/hash checks on all hosts; native Linux ELF execution gated to Linux x86-64) and `timeout 900s python3 benchmarks/ternary-model.py` (uses `os.sched_setaffinity` when available on Linux; records unpinned non-Linux host status without claiming Linux hardware sign-off). Validate exact parity against the unpacked integer matvec oracle across all ternary values `{-1, 0, +1}`, odd dimensions/tails, canonical zero final-trit padding, and scalar versus SIMD/auto/fork-join execution. Report lossy INT8 KV cache differences separately against the `f32` baseline.
- **Negative checks:** Truncated checkpoint prefixes; malformed header/magic/shape/vocab; oversized metadata lengths; zero/non-finite/out-of-range gains; invalid 2-bit weight code `3` (AI1); invalid 5-trit codes (`243..255`); nonzero padding trits; non-finite or out-of-range embeddings (`|v| > 1000`); trailing bytes; context exhaustion; layer-position skew (poison rejection); forged AI kernel bundle/proof hashes; and missing pinned `NIYAM_LEAN`.
- **Proof and measurement:** Check all 9 ternary proof files (`proofs/TernaryKernel.lean`, `proofs/TernaryModel.lean`, `proofs/TernaryParallel.lean` concatenated after `proofs/ExecutionGraph.lean`, `proofs/TernarySession.lean`, `proofs/TernaryTransformer.lean`, `proofs/TernaryTune.lean`, `proofs/Pack5SIMD.lean`, `proofs/Pack5Blocked.lean`, and `proofs/SparseTernary.lean`) under pinned Lean `4.19.0`: **78 theorems** (27 axiom-free, 51 standard-axiom `propext`/`Quot.sound`/`Classical.choice`, zero `sorryAx`/`Lean.ofReduceBool`/custom axioms), plus axiom-free `NiyamGenerated.program_ok`. Follow the [P1 protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol) with >=15 samples, separate decode/compute/barrier/RSS metrics, cache-resident versus DRAM-resident shapes, and explicit labels distinguishing Rust host wrappers from compiler-generated Niyam code. See [ROADMAP.md](ROADMAP.md#lean-4190-theorem-and-axiom-inventory-all-9-ternary-proof-files).
