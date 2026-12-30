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

### Verified m1 closeout evidence (30 December 2026)

- **Rust and portable Lean gates (`rustc 1.101.0`, pinned Lean `4.19.0` commit `6caaee842e94`):** `cargo fmt --all -- --check` (exit 0), `cargo clippy --workspace --all-targets --locked -- -D warnings` (exit 0), `cargo test --workspace --locked` (exit 0; 93 passed, 0 failed), and portable Lean-backed `cargo test --workspace --locked -- --ignored` (exit 0; 34/34 passed across `niyam-proof` 24, `niyam-cli` bin 6, `m1_ir` 1, and `cli` 3 including non-Linux `E_TARGET` fail-closed check; the 22 `#[cfg(all(target_os = "linux", target_arch = "x86_64"))]` native ELF execution tests run on the pinned Linux x86-64 runner per [VERIFICATION.md](VERIFICATION.md)).
- **Lean `4.19.0` proof coverage:** `proofs/Core.lean` (13/13 axiom-free named core theorems including `Niyam.guard_modular` and `Niyam.ir_lower_program_correct`), `proofs/Memory.lean` (151/151 axiom-free), and `proofs/HeapMachine.lean` (70/70 axiom-free) — 234/234 axiom-free theorems across M1, M2, and M8 (M8.8), plus 30/30 full CI Lean model checks across all 31 `proofs/*.lean` files with zero `axiom`, `sorry`, `admit`, `native_decide`, or `unsafe` declarations.
- **Standalone ternary benchmark oracle parity:** `benchmarks/ternary-sparse.rs` (including `ternary-session.rs`, `ternary-parallel.rs`, and `ternary-tune.rs`: 14/14 `-D warnings` tests), `benchmarks/ternary-transformer.rs` (10/10), and `benchmarks/ternary-pack5.rs` (3/3) verified against the checked unpacked integer matvec oracle, plus end-to-end `ternary-sparse` CLI bitwise parity (`parallel-scalar`, `stream-scalar`, `stream-fixed-scalar`, `stream-auto`) and fail-closed `E_STREAM` truncated-stdin rejection.
- **Trust audit:** `[workspace.lints.rust] unsafe_code = "forbid"` across all 6 workspace crates (zero `unsafe` blocks, zero third-party Cargo dependencies, zero open auditor findings); lexer/parser, AST-to-IR lowering, obligation generator, constant-result Rust emitter, `rustc`/linker, Lean kernel, Linux ELF loader/syscall ABI, CPU ISA beyond modeled subsets, surface `.nym` ownership syntax, general OS allocator correspondence, and standalone Rust benchmark SIMD wrappers remain explicitly in the TCB.

## m2 — r7 and r9

### Parts

- r7 — finish the M6/M7 verified direct ELF backend. The [minimal ELF backend](../TINY_BACKEND.md), [independent native-byte checks](../NATIVE_VERIFICATION.md), [compact instruction selection](../INPUT_COMPACT.md), and [shared decimal I/O](../NATIVE_IO.md) provide the baseline for exact artifact replay, output agreement and size budgets. test: `timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli tiny_proof_budget_and_tamper_gate -- --ignored --exact` checks the direct ELF size budget, bundle replay and tamper rejection.
- r9 — finish [E1 through E6](../ROADMAP.md#e--verified-execution-and-scalability-parallel-track). The baseline covers the [execution graph and host streaming](../EXECUTION_GRAPH.md) in E1, the [source-bound DAG](../COMPILER_DAG.md) in E2, the [native stream](../NATIVE_STREAM.md) in E3, and foundational laws in [mathematical optimization](../MATH_OPTIMIZATION.md) (E5). E4 through E6 cover native parallel scheduling, active proof-producing optimization, scalable streams and distributed execution. test: `timeout 600s cargo test --locked -p niyam-cli --test cli execution_graph_and_stream_commands -- --exact` checks exact graph and host stream outputs. The Verify section includes the E2 and E3 checks.

### r7 acceptance criteria (M6–M7 verified direct ELF x86-64 backend)

- **Entry criteria:** All m1 (M1, M2, M8) verification commands pass on pinned Linux x86-64 (`rustc 1.101.0`, checksum-verified Lean `4.19.0`, Git blob LF bytes, Linux-native executable scratch). No r7 claim may assume completion of unproved M8.9 general calls.
- **Modeled instruction subset:** Declare the exact x86-64 subset per profile: straight-line and bounded forward control flow (`NATIVE_VERIFICATION.md`), register/immediate/spill selection (`INPUT_COMPACT.md`), ranked backward-branch loop cores (`WHILE_MACHINE.md`), bounded stack/frame cores (`STACK_MACHINE.md`, `FRAME_MACHINE.md`), heap ABI blocks (`HEAP_MACHINE.md`), and compact decimal parser/printer blocks (`NATIVE_IO.md`). Instructions, registers, and flags outside the declared subset are rejected at admission or labeled unmodeled.
- **ELF layout invariants:** Generated direct ELF64 x86-64 images satisfy independent header and segment checks (magic, class, endianness, machine type, entry point inside executable segment, declared load/file lengths, no unintended writable-executable segment, and strict per-profile byte budget) and reproduce identical bytes on clean rebuild from the verified source plan.
- **Lean proof obligations:** Check `proofs/Runtime.lean`, `proofs/Native.lean`, `proofs/NativeControlFlowTests.lean`, `proofs/Input.lean`, `proofs/InputOptimize.lean`, `proofs/InputRewrite.lean`, `proofs/InputCompact.lean`, and `proofs/NativeIO.lean` axiom-free under pinned Lean `4.19.0` (zero `sorry`, `admit`, or custom axioms). Exit requires a lowering correspondence theorem connecting the lowered source/IR plan to decoded instruction bytes on both structural branch paths (not only the concrete taken path) for every profile promoted out of experimental status.
- **Negative rejection cases:** Fail closed on missing or unpinned `NIYAM_LEAN`; tampered `program` bytes even when the manifest SHA-256 is recomputed; mutated ELF headers, segments, or instruction bytes; invalid dormant branch paths or mismatched join stack depths; malformed or overflowing decimal `argv`; size-budget exceedance; and stale, malformed, or version/hash-mismatched bundles.
- **Trusted computing base boundary:** The Linux kernel ELF loader, virtual memory and syscall ABI, CPU microarchitecture/ISA conformance beyond the modeled subset, process `argv`/`envp` delivery, unmodeled wrapper setup/exit sequences, and Rust-side source lowering where not bound to a Lean lowering theorem remain explicitly in the TCB. Do not claim full machine-code verification until every link from source IR to emitted bytes and loader contract is proved.

### r9 acceptance criteria (E1–E6 verified execution and scalability)

- **Entry criteria:** All m1 (M1, M2, M8) verification commands pass on pinned Linux x86-64 with zero regressions, and each E4–E6 sub-milestone states its exact bounded scope and target metric threshold before implementation begins. Non-gating documentation and benchmark scaffolding may run in parallel once scoped, without advancing track status ahead of prerequisites.
- **Deterministic resource bounds:** Every admitted execution graph, fused stream, or scheduler declares explicit bounds on node/edge count, worker count `P`, per-worker stack/queue capacity, auxiliary memory (scaling as `O(P)` for fixed-state streaming rather than claiming zero total memory), and payload/RSS budgets. Exceeding a declared bound fails closed without silent truncation or unbounded allocation.
- **Certificate replay parity:** Replay and verify `proofs/ExecutionGraph.lean` (pinned restricted `propext`-only subset policy; strict axiom-free admission stays unchanged), `proofs/CompilerDag.lean` (axiom-free), `proofs/NativeStream.lean` (axiom-free), and `proofs/OptimizationLaws.lean` (axiom-free). Every promoted E4–E6 transform or schedule must emit deterministic first-match results independent of worker count or scheduling order, preserve ordered arithmetic fault semantics, and regenerate exact native bytes where native emission is claimed.
- **Reproducible measurement method:** Follow [BENCHMARKS.md](../BENCHMARKS.md) and the [P1 protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol): verify exact output parity *before* timing, record commit/hardware/kernel/CPU flags/affinity/governor metadata, warm up, collect repeated samples (at least 15 timing runs), report median, dispersion, tail latency, RSS, and separate setup/decode/compute/sync/end-to-end timings, and commit raw TSV/CSV/JSON artifacts alongside caveats.
- **Negative rejection cases:** Fail closed on cyclic graphs in Kahn topological sorting, forged DAG ranks or missing earlier data/fault dependencies, non-eager or unsupported source syntax in E2, out-of-contract stream inputs, buffer/queue/quota exhaustion, forged stream or bundle hashes, fault-order or scheduling-dependent output mutations, and missing pinned `NIYAM_LEAN`.
- **Zero regression and TCB boundary:** All m1 verification gates remain green with zero skipped or weakened tests. Host Rust execution/schedulers where unproved, OS threads/affinity/NUMA/syscalls, network/distributed fault and retry semantics (E6), and any E4/E5 transformation not yet lowered to decoded machine bytes remain explicitly outside proved guarantees.

### Verify

```sh
# r7
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli tiny_proof_budget_and_tamper_gate -- --ignored --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli native_checked_profiles_and_replay -- --ignored --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli compact_input_proof_replay_and_tamper_rejection -- --ignored --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli compact_io_bundle_replay_and_forged_proof_hash -- --ignored --exact
# r9
timeout 600s cargo test --locked -p niyam-cli --test cli execution_graph_and_stream_commands -- --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli compiler_dag_source_bound_cli -- --ignored --exact
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli native_stream_bundle_and_forged_hash_rejection -- --ignored --exact
```

Record baseline outputs, exit codes, raw benchmark artifacts, and host limitations alongside each check before marking r7 or r9 complete.

## m3 — r10

### Parts

- Select the [AI track](../ROADMAP.md#ai-track--parallel-to-executionscalability) workload internally once M1/M2/M8 are complete. Execute r10 after r7 and r9 exit criteria pass. Niyam targets **experimental synthetic ternary inference** (bounded research formats and kernels), not production trained-model serving, GGUF/safetensors compatibility, or natural-language quality claims. test: `inmem roadmap status` displays foundation milestone status for review against the approved sequence.
- Define reference outputs and named independently checked properties for the chosen synthetic workload against the unpacked integer matvec oracle. Record artifact and trust coverage and reproduce performance and resource data for the first commercial deliverable. test: `timeout 900s python3 benchmarks/ternary-model.py` exercises the existing checkpoint reference comparison.

### r10 acceptance criteria (AI1–AI10+ workload selection and synthetic ternary inference)

- **Entry criteria:** M1/M2/M8 complete for internal workload selection; r7 and r9 exit criteria complete before executing r10 gates. Scope explicitly states that the workload is an **experimental synthetic ternary inference** benchmark/prototype (not a trained-model serving backend or real-model accuracy claim), and clearly labels whether computation runs in compiler-generated Niyam code or Rust host wrappers.
- **Unpacked integer matvec oracle parity:** Every ternary kernel and synthetic layer (all ternary weights in `{-1, 0, +1}`, odd dimensions/tails, partial final 5-trit padding = canonical zero) must match an independent unpacked integer matvec reference oracle across identical activations, packed weights, shapes, and accumulators. Reject invalid 5-trit codes (`243..255`) and non-canonical padding before computation. Scalar, SIMD/auto, and deterministic fork/join outputs must match identically; any lossy INT8 KV cache mode is validated and reported separately against the `f32` baseline.
- **Lean proof obligations:** Check `proofs/TernaryKernel.lean`, `proofs/TernaryModel.lean`, `proofs/TernaryParallel.lean`, `proofs/TernarySession.lean`, `proofs/TernaryTransformer.lean`, `proofs/TernaryTune.lean`, `proofs/Pack5SIMD.lean`, `proofs/Pack5Blocked.lean`, and `proofs/SparseTernary.lean` against pinned Lean `4.19.0` with pinned per-file axiom reports (distinguishing axiom-free concrete bounds from theorems using only standard `propext`/`Quot.sound`). For the selected workload, record named theorems covering shape/layout bounds, packed-code admission, cache payload bounds, layer-position alignment, and session-poison rejection.
- **Negative rejection cases:** Fail closed on truncated checkpoint prefixes, malformed magic/header/shape/vocab, oversized metadata lengths, zero/non-finite/out-of-range gains, out-of-range 5-trit codes (`>= 243`), nonzero padding trits, trailing bytes, context exhaustion, layer-position skew (poison rejection), forged AI kernel bundle or proof hashes, and missing pinned `NIYAM_LEAN`.
- **Reproducible measurement method:** Apply the [P1 protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol): verify exact oracle parity *before* timing, capture CPU/ISA flags/cache sizes/NUMA/governor/affinity metadata, distinguish cache-resident versus DRAM-resident working sets, separate setup/decode/compute/barrier/RSS metrics, collect repeated runs (at least 15 timing samples), save raw outputs/commands, and do not report Rust-hosted benchmark speed as compiler-generated Niyam performance.
- **Trusted computing base boundary:** Host Rust wrappers and SIMD/AVX2 intrinsics, x86/AVX2 instruction semantics, allocator and OS thread scheduling, `f32` rounding and INT8 quantization error, and unauthenticated checkpoint provenance (structural validation checks format integrity, not cryptographic publisher authenticity) remain in the TCB. Do not claim trained-model serving, BitNet/llama.cpp parity, or production readiness without dedicated evidence.

### Verify

```sh
timeout 120s "$NIYAM_LEAN" proofs/TernaryKernel.lean
timeout 120s "$NIYAM_LEAN" proofs/TernaryModel.lean
timeout 900s env NIYAM_LEAN="$NIYAM_LEAN" cargo test --locked -p niyam-cli --test cli ai_kernel_bundle_and_forged_hash_rejection -- --ignored --exact
timeout 900s python3 benchmarks/ternary-model.py
```

These commands exercise the existing [AI1 kernel baseline](../AI_KERNEL.md) and [synthetic checkpoint baseline](../AI_MODEL.md). Record the workload-specific exact-output oracle, proof axiom reports, and measurement commands when the internal workload selection is made.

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
