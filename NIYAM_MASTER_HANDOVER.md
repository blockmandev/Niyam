# NIYAM — Master development handover
**Snapshot: 27 December 2026 | Incord Labs | Engineering continuation brief**

Repository: https://github.com/blockmandev/Niyam

## 1. Instructions for the next engineering agent

Read this entire handover, then inspect the current default branch, open PRs, latest commits, CI checks and repository instructions before making changes. The snapshot is based on the preceding conversation and the README, ROADMAP.md and MATH_OPTIMIZATION.md retrieved from GitHub during the preceding audit. It is not a fresh checkout or independent benchmark reproduction. Treat repository evidence as authoritative over conversational claims. Do not invent commits, PRs, measurements or proof results. The immediate task is P1 (performance diagnosis), not a new AI feature. Check the reported PR33 reference-model failure and subsequent CI status before starting. Preserve the existing banner and historical benchmark records. Work in small reviewable PRs, report exact commands and results, and update the README and roadmap only with supported claims.

## 2. Vision and non-negotiable principles

Niyam is a mathematics-first systems language: “A language governed by mathematics”; “Prove more at compile time. Execute less at runtime.” Source extension `.nym`; CLI `niyam`. The implementation is in Rust, with Lean 4.19.0 and Rust 1.101.0 reported as pinned in the audited README; verify actual pins. Apache-2.0 was the intended license; check LICENSE. Initial target Linux x86-64, direct ELF emission for restricted profiles. Rust ecosystem interoperability is planned, not unrestricted automatic verification of Rust crates.

Five pillars: mathematical safety, native speed, minimal binaries, deterministic execution and automatic scalability. Prefer proof erasure, no mandatory GC or external language runtime, and link optional functionality only when needed. OS, CPU, loader and network remain dependencies/trust boundaries. No mandatory external scheduler, container or distributed orchestration service. Avoid claims of zero memory, quantum speedups, universal correctness, or superiority over Rust/C/BitNet without equivalent measured evidence. Determinism means the same complete inputs and specified effects produce the same result; it does not mean every program is correct or terminating.

## 3. Current evidence and repository status

Historical audited README headline (27 December 2026 snapshot): M8.7 + E3 + AI1 + IO1 experimental prototype; additional AI2–AI10 standalone research sections. ROADMAP AI section is stale (AI1–AI5 older meanings). Synchronize milestone names without erasing historical results. No production release or independent security audit.

| Track | Last documented slice | Outstanding |
|---|---|---|
| M | M1 canonical IR/modular contracts + M2 ownership model + M8.8 multi-mapping branch/loop native heap | Surface `.nym` ownership syntax, M8.9 verified calls/ABI, M9 general language, interop, full ISA/allocator correspondence |
| E | E3 restricted native fused stream | E4 native parallel DAG, E5 active optimization, E6 distribution |
| AI | AI10 synthetic research + checked unpacked matvec oracle parity in `benchmarks/ternary-sparse.rs` / `ternary-session.rs` | Real pretrained model parity, native compiler integration, fair comparisons |
| IO | IO1 compact decimal I/O hardening (covering all ten compact profiles including M8.8 `<= 512`-byte ELFs) | Full instruction semantics and computation/guard composition |

Historical CI: E3 PR25 https://github.com/blockmandev/Niyam/actions/runs/52116900365 ; AI1 PR26 https://github.com/blockmandev/Niyam/actions/runs/52118368445 (README reports 55 standard + 41 explicit tests). User reported PR33 reference-model failures: https://github.com/blockmandev/Niyam/actions/runs/52143018314/job/161236132611?pr=33 and https://github.com/blockmandev/Niyam/actions/runs/52143007967/job/161236100983?pr=33 .

### Verified M1, M2, and M8 closeout status (30 December 2026)

Verified on `main` (base `3bba796` + integrated M1/M2/M8/benchmark/spec updates) using pinned `rustc 1.101.0 (4fe83d837 2026-12-22)`, `cargo 1.101.0 (6b5fa4792 2026-12-16)`, and pinned `Lean 4.19.0 (commit 6caaee842e94, Release)` via `NIYAM_LEAN`:

| Verification gate | Environment / Scope | Result |
|---|---|---|
| `cargo fmt --all -- --check` | Windows x86-64 host | Exit 0 |
| `cargo clippy --workspace --all-targets --locked -- -D warnings` | Windows x86-64 host | Exit 0 (zero warnings) |
| `cargo test --workspace --locked` | Windows x86-64 host | Exit 0 — **93 passed, 0 failed** |
| Portable Lean-backed `--ignored` suite (`niyam-proof` 24, `niyam-cli` bin 6, `m1_ir` 1, `cli` 3 including non-Linux `E_TARGET` fail-closed check) | Windows x86-64 host with pinned Lean 4.19.0 | Exit 0 — **34/34 passed, 0 failed** |
| Linux x86-64 native ELF execution `--ignored` suite (22 `#[cfg(all(target_os = "linux", target_arch = "x86_64"))]` tests in `tests/cli.rs` and `tests/m8_control_flow.rs`) | Windows x86-64 host (`SKIP_HOST_CAPABILITY` for Linux ELF execution) | **`SKIP_HOST_CAPABILITY`** — `niyam build` fails closed with `E_TARGET: only Linux x86-64 is supported` after Lean verification; authoritative native ELF replay runs on the pinned Linux x86-64 runner per [docs/VERIFICATION.md](docs/VERIFICATION.md) |
| `proofs/Core.lean` | Pinned Lean 4.19.0 | Exit 0 — **13/13 axiom-free named theorems** (`guard_modular`, `ir_lower_program_correct`, etc.) |
| `proofs/Memory.lean` | Pinned Lean 4.19.0 | Exit 0 — **151/151 axiom-free named theorems** |
| `proofs/HeapMachine.lean` | Pinned Lean 4.19.0 | Exit 0 — **70/70 axiom-free named theorems** |
| Full CI Lean sweep across all 31 `proofs/*.lean` files (30 standalone + concatenated CI invocations) | Pinned Lean 4.19.0 | Exit 0 — **30/30 passed** with exact pinned per-file axiom policies |
| Standalone `rustc` ternary benchmark oracle suites (`benchmarks/ternary-sparse.rs` including `ternary-session.rs`, `ternary-parallel.rs`, `ternary-tune.rs`; `ternary-transformer.rs`; `ternary-pack5.rs`) | Windows x86-64 host (`rustc 1.101.0`, `-D warnings`) | Exit 0 — **14/14** (`ternary-sparse.rs`), **10/10** (`ternary-transformer.rs`), **3/3** (`ternary-pack5.rs`), plus real end-to-end `ternary-sparse` CLI `parallel-scalar` / `stream-scalar` / `stream-fixed-scalar` / `stream-auto` bitwise parity with unpacked oracle and fail-closed truncated-input rejection (`E_STREAM`) |
| Trust-boundary & dependency audit | Repository-wide (`proofs/*.lean`, `crates/`, `Cargo.toml`, `Cargo.lock`) | **0** `axiom`/`sorry`/`admit`/`native_decide`/`unsafe` declarations in `proofs/*.lean`; `[workspace.lints.rust] unsafe_code = "forbid"` across all 6 crates with **0** `unsafe` blocks and **0** `#[allow]`/`#[expect]` suppressions; **0** third-party Cargo dependencies; **0** open auditor findings |

**Remaining trusted layers (not proved):** lexer/parser (`niyam-syntax`), AST-to-IR lowering, obligation generator, constant-result Rust emitter, pinned `rustc`/linker, Lean 4.19.0 kernel, host OS/Linux ELF loader/syscall ABI, CPU microarchitecture/ISA beyond explicitly modeled subsets, unmodeled wrapper setup/exit sequences, general native allocator/OS heap correspondence and surface `.nym` ownership syntax, and host Rust wrappers/SIMD intrinsics/`f32`/INT8 quantization error in standalone ternary research benchmarks.

**Readiness for `r7`, `r9`, and `r10`:** Exact entry criteria, Lean proof obligations, negative test matrices, and TCB boundaries for `r7` (M6–M7 verified direct ELF), `r9` (E1–E6 execution/scalability), and `r10` (AI1–AI10+ experimental synthetic ternary inference) are documented in [docs/ROADMAP.md](docs/ROADMAP.md), [docs/VERIFICATION.md](docs/VERIFICATION.md), and [docs/TESTING.md](docs/TESTING.md).

### Verified m2 (`r7` and `r9`) portable audit status (30 December 2026)

Verified on Windows x86-64 (`Windows_NT`, `Intel64 Family 6 Model 167 Stepping 1`, 12 logical cores, `rustc 1.101.0 (4fe83d837 2026-12-22)`, `cargo 1.101.0 (6b5fa4792 2026-12-16)`, pinned `Lean 4.19.0 (commit 6caaee842e94, Release)` via `NIYAM_LEAN`):

| Verification gate | Scope / Environment | Result |
|---|---|---|
| `cargo fmt --all -- --check` | Workspace | Exit 0 |
| `cargo clippy --workspace --all-targets -- -D warnings` | Workspace (zero warnings) | Exit 0 |
| `cargo test --workspace --locked` | Workspace (includes `scalability.rs`, `tests/r7_direct_elf.rs`, and `compact/portable_heap_tests.rs`) | Exit 0 — **110 passed, 0 failed, 42 ignored** (zero m1 regressions) |
| `tiny_proof_budget_and_tamper_gate` (r7 CLI) | Windows x86-64 + pinned Lean `4.19.0` | Exit 0 — **1 passed** (`176.72s`) |
| `native_checked_profiles_and_replay` (r7 CLI) | Windows x86-64 + pinned Lean `4.19.0` | Exit 0 — **1 passed** (`493.72s`) |
| `compact_input_proof_replay_and_tamper_rejection` (r7 CLI) | Windows x86-64 + pinned Lean `4.19.0` | Exit 0 — **1 passed** (`112.05s`) |
| `compact_io_bundle_replay_and_forged_proof_hash` (r7 CLI) | Windows x86-64 + pinned Lean `4.19.0` | Exit 0 — **1 passed** (`41.97s`) |
| `execution_graph_and_stream_commands` (r9 CLI) | Windows x86-64 | Exit 0 — **1 passed** (`0.41s`) |
| `compiler_dag_source_bound_cli` (r9 CLI) | Windows x86-64 + pinned Lean `4.19.0` | Exit 0 — **1 passed** (`18.31s`) |
| `r9_certificates_replay_all_four_models` & `native_stream_portable_bundle_replay_and_tamper` (r9 CLI) | Windows x86-64 + pinned Lean `4.19.0` | Exit 0 — **2 passed** (`68.75s` and `35.89s`, plus all 4 `niyam r9-certify` checks) |
| `native_stream::tests::exact_decoder_and_tamper` (r9 proof unit) | Windows x86-64 + pinned Lean `4.19.0` | Exit 0 — **1 passed** (`19.65s`) |
| `native_stream_bundle_and_forged_hash_rejection` (r9 CLI) | `#[cfg(all(target_os = "linux", target_arch = "x86_64"))]` | **`SKIP_HOST_CAPABILITY`** on Windows (`0 passed; 0 failed; 20 filtered out`, exit 0); runs on pinned Linux x86-64 runner per [docs/VERIFICATION.md](docs/VERIFICATION.md) |
| m1 zero-regression Lean checks (`Core.lean`, `Memory.lean`, `HeapMachine.lean`) | Pinned Lean `4.19.0` | Exit 0 — `13`, `151`, `70` axiom-free (0 depends) |
| r7 Lean checks (`RuntimeModel`, `NativeModel`, `InputModel`, `InputOptimizeModel`, `InputRewriteModel`, `InputCompactModel`, `NativeIO`) | Pinned Lean `4.19.0` | Exit 0 — `14`, `34`, `17`, `40`, `55`, `65`, `33` axiom-free (0 depends; includes both-branch lowering correspondence in `Native.lean` and `InputCompact.lean`) |
| r9 Lean checks (`ExecutionGraph`, `CompilerDagModel`, `NativeStream`, `OptimizationLaws`) | Pinned Lean `4.19.0` | Exit 0 — `ExecutionGraph` 33 axiom-free + 20 `[propext]`-only; `CompilerDagModel` 48, `NativeStream` 50, `OptimizationLaws` 29 axiom-free; all `.github/workflows/ci.yml` grep counts match |
| Standalone r9 P1 harness (`benchmarks/r9-scalability-p1.rs` + `benchmarks/r9_scalability_p1/`) | Windows x86-64 (`rustc 1.101.0`, `--edition 2021 -O -D warnings`) | Exit 0 — **9/9 tests** (`1.43s`) + `--parity-only` `PARITY_GATE_OK stream=22 dag=36 opt=8 dist=8 negative_rejected=9`; raw artifacts in `benchmarks/r9-scalability-p1-{samples.tsv,summary.csv,report.json}` (Windows desktop caveats: no `/proc` RSS, governor, affinity pin, or `perf` PMU) |
| Static `AGENTS.md` audit | `crates/`, `Cargo.{toml,lock}`, `proofs/*.lean`, `benchmarks/` | `crates/`: **0** `unsafe`, **0** `#[allow]`/`#[expect]`, **0** third-party Cargo deps; `proofs/*.lean` (31 files): **0** `axiom`/`sorry`/`admit`/`native_decide`/`unsafe` declarations; `benchmarks/r9*`: **0** `unsafe`, **0** `#[allow]`. Pre-existing standalone AI AVX2/SIMD scripts outside the workspace contain `unsafe` intrinsics (`pack5-simd.rs`, `ternary-parallel.rs`, `ternary-sparse.rs`) and 3 `#[allow(...)]` attributes (`pack5-simd.rs:91`, `ternary-sparse.rs:8`, `ternary-transformer.rs:10`). |

**Explicit `m2` TCB boundaries:** Linux kernel ELF loader, virtual memory/syscall ABI, CPU microarchitecture/ISA beyond declared modeled subsets, `argv`/`envp` delivery, unmodeled wrapper setup/exit sequences (e.g., 43-byte constant-output adapter), unproved Rust source lowering, pinned Lean `4.19.0` kernel, host Rust `std::thread`/bounded-channel schedulers, OS threads/affinity/NUMA/syscalls, real-socket E6 network fault/retry semantics, and unlowered E4/E5 transforms.

**Readiness handoff for `r10`:** Internal `r10` synthetic ternary workload selection may proceed once the managed Linux x86-64 runner executes the gated native ELF suite (`native_stream_bundle_and_forged_hash_rejection` and Linux ELF execution branches inside r7 CLI tests) and pinned Linux P1 hardware telemetry. **`r10` (AI1–AI10+ experimental synthetic ternary inference) and `M3`–`M5` remain planned (`todo`).**

## 4. Main language history and remaining gates

| Milestone | Documented scope / remaining gap |
|---|---|
| M0 | Foundation, architecture, license, trust model; review normative consistency |
| M1 | Implemented v0.1 deterministic core: canonical typed IR (`niyam-ir-v1` / `core-model-v1`), safe-Rust SHA-256 hashing, AST/IR/`BigNat` reference parity, modular universal contract checking (`Niyam.guard_modular`), formal IR-to-core lowering correspondence (`Niyam.ir_lower_program_correct`), library-mode `niyam check`, fail-closed `niyam-bundle-v4` verification, and 13/13 axiom-free named theorems in `proofs/Core.lean`; lexer/parser, AST-to-IR lowering, Rust emitter/linker, and full machine-code verification remain trusted |
| M2 | Implemented mathematical linear-resource ownership, borrow, checked allocation/alignment, deterministic scoped/branch/loop cleanup, acyclic ownership, and positive/negative fixtures in `proofs/Memory.lean` (151/151 axiom-free theorems) plus `.nymem` replay and M8.8 `NiyamMemory` trace lowering; surface `.nym` ownership syntax and general native allocator/OS heap correspondence remain separate milestones |
| M3 | Rust reuse: pinned packages, explicit contracts, isolation and trust manifest planned |
| M4 | Effects, capabilities, quotas, replay, platform enforcement planned |
| M5 | Deterministic concurrency, cancellation, race/deadlock scope planned |
| M6 | Direct ELF closed-result prototype; broader verified optimization and incremental proofs open |
| M7.1–7.3 | Stack IR, straight-line native decoder, bounded forward control flow; limited correspondence |
| M7.4 | One runtime U64 input, universal source/stack correspondence; adapter trusted at original milestone |
| M7.5–7.7 | Proof-based check removal, arithmetic rewrite, compact register/immediate emission |
| M7.8 | Reproducible comparisons against Rust std/no_std, C libc/freestanding, Zig |
| M7.9 | Bounded recurrence, abstract proof and byte replay |
| M8.1 | Developer-defined single-state verified repeat |
| M8.2 | Two-state simultaneous updates, conservation |
| M8.3 | Ranked while and nested countdown termination |
| M8.4 | Independently decoded instruction model for restricted loop cores |
| M8.5 | Two aligned initialized stack slots, 16-byte frame, cleanup |
| M8.6 | 1–8 word frames, logical moves, read borrows, spills |
| M8.7 | One runtime-sized native mapping, initialized last-word read/write, failure paths |
| M8.8 | Multi-mapping dynamic heap (`MultiBranch` and `MultiLoop`), arbitrary bounds-checked indexing (`i < count`), M2 ownership/borrows, deterministic conditional/loop cleanup + partial-alloc unwind (`proofs/HeapMachine.lean`, 70 axiom-free theorems + `proofs/Memory.lean`, 151 axiom-free theorems), compact `<= 512`-byte IO1-certified ELFs, spanned adversarial diagnostics; general multi-function heap calls and full ISA/kernel correspondence remain M8.9/later |
| M8.9 | Verified calls, parameters, return values, ownership transfer and ABI/stack discipline |
| M9.1 | General loops, arithmetic, bitwise operations, checked machine semantics |
| M9.2 | Arrays, tensors, structs, enums, strings, collections, native ternary type |
| M9.3 | Modules, imports, reusable verified functions |
| M9.4 | Rust interop with explicit trust boundary, pinned dependencies and isolation |
| M9.5 | Native file I/O, error handling, capabilities |
| M9.6 | End-to-end application benchmarks |
| M10–M13 | General concurrency, stronger compiler/ISA correspondence, standard library/tooling, independent audit (proposed future labels) |

M9 application candidates: SHA-256 (requires bitwise/word support), matrix operations, JSON, key-value database, HTTP when networking exists, deterministic blockchain transaction validator. Blockchain is a future target, not an implemented feature; separate consensus, cryptography and economic security from state-transition proofs.

## 5. Execution track: DAG and bounded streaming

E1: host Kahn topological planner, cycle rejection, rank replay, checked sequential graph execution; parallel range scan and specific algebraic shortcut. E2: typed scalar source-lowered DAG, immutable producer slots, data/fault edges, concrete input/outcome replay and independent Lean reconstruction; straight-line eager functions and pure inlined helpers. General control flow, contracts, heap ownership and universal native correspondence pending. E3: restricted native fused `stream_first_square(n,D)`; 73-byte register core, 390-byte ELF, constant working state, exact regeneration and abstract loop/decoder proof. No general DAG fusion yet.

E4.1 native parallel Kahn DAG scheduler; E4.2 persistent workers, bounded stacks and affinity; E4.3 cache/NUMA-aware scheduling. Prove dependency ordering, ownership transfer, absence of conflicting accesses, bounded queues, cancellation and deterministic fault/result semantics. Static graphs should be planned at compile time where possible; dynamic scheduling optional. Use critical path prioritization and work stealing only with justified overhead. Kahn topological sorting is O(V+E). Kahn process networks are a different model; bounded channels require explicit backpressure and progress analysis. Brent-style ideal work/span bound T_P <= W/P + S is not a measured hardware guarantee. E6: bounded streams, native TCP/UDP, resource quotas, backpressure, discovery, load balancing and distributed execution. Distributed faults, retries, duplicate effects and ordering need explicit semantics. No mandatory external orchestration.

Streaming example: `(1..=1_000_000_000u64).into_par_iter().map(|n| n*n).find_any(|v| v%9999==0)` inspired the design. Niyam should prefer deterministic first-match semantics rather than scheduling-dependent find_any. Since 9999=3²×11×101, the smallest positive n with n² divisible by 9999 is 3333, giving 11108889. A proof-driven shortcut can eliminate enumeration for this predicate. General lazy iterator fusion avoids intermediate arrays; fixed-size state and bounded buffers yield O(P) auxiliary memory for P workers, not zero total process memory. Prove overflow and error behavior before rewriting.

## 6. E5 mathematical optimization roadmap

| ID | Technique | Required gate |
|---|---|---|
| E5.1 | Associative monoids and ordered reductions | Purity, closure, identity, associativity, valid intermediate representation; ordered tree for noncommutative ops |
| E5.2 | Closed forms | Induction and overflow/fault equivalence; e.g. sum 1..n = n(n+1)/2 |
| E5.3 | Matrix exponentiation | Exact matrix/semiring product and recurrence equivalence; logarithmic number of fixed-size matrix multiplications |
| E5.4 | FFT/NTT | Exact convolution/moduli/reconstruction bounds or explicitly specified floating approximation; threshold selection |
| E5.5 | Polyhedral loops, fusion, tiling, bounds-check elimination | Dependence, ownership, index bounds, effects, fault equivalence |
| E5.6 | Equality saturation / e-graphs | Bounded graph/time/memory, replayable proof of rewrites, target cost extraction |
| E5.7 | Base-complement arithmetic | Exact deficits, safe intermediate representation, measured target benefit |
| E5.8 | SIMD and CPU-specific generation (proposed) | Scalar/SIMD equivalence, tails, feature detection, overflow and alignment |

Foundational ordered reduction, distributivity and witnessed complement-product laws are documented as axiom-free; no general optimizer rewrite enabled in the audited roadmap. Proposed syntax (not implemented):

```text
law combine_associative(a,b,c)
    ensures combine(combine(a,b),c) == combine(a,combine(b,c))
    proven_by assoc_proof;
let total = data.reduce(combine);
```

Balanced reduction depth O(log n), total work O(n). Associativity does not permit arbitrary permutation without commutativity or another law. Floating addition is not generally associative; checked integer regrouping may alter overflow behavior. Use explicit modular arithmetic, proved ranges, exact accumulators or specified fixed trees as appropriate. Base-complement identity: da=B-a, db=B-b, ab=B(a-db)+da*db. Natural subtraction requires a,b<=B and a+b>=B; otherwise signed arithmetic. Power-of-two B can enable a shift, but ordinary multiplication may win. Example 97×96=100×93+3×4=9312.

## 7. AI research history

| ID | Documented research scope | Evidence file |
|---|---|---|
| AI1 | Native packed ternary matvec, scalar/AVX2 dispatch, concrete shape certificate, experimental signed model | AI_KERNEL.md |
| AI2 | Five-trit packing experiments | AI_RESEARCH.md |
| AI3 | Five-trit SIMD | AI_SIMD.md |
| AI4 | Cache-aware five-trit computation | AI_BLOCKED.md |
| AI5 | Lossless sparse ternary | AI_SPARSE.md |
| AI6 | Shared-weight multicore matvec, static fork/join | AI_PARALLEL.md |
| AI7 | Hardware-aware kernel selection; reported missed performance gate | AI_TUNING.md |
| AI8 | Reusable sessions, persistent workers | AI_SESSION.md |
| AI9 | Functional synthetic transformer block | AI_TRANSFORMER.md |
| AI10 | Native multi-layer checkpoint inference research | AI_MODEL.md |

Do not confuse research prototypes with full real-model inference, production quality, or external speed claims. Fast research kernels largely use Rust; AI1 includes restricted direct native emission. Native ternary type values -1,0,+1; 2-bit representation vs five trits per byte (3^5=243, 1.6 bits/weight). Five-trit payload for 2 billion weights is about 400 MB decimal, excluding metadata and other tensors; decoding cost may erase bandwidth benefit. Validate invalid codes, tails, signed accumulators and exact reference parity. No quantum superposition speedup on conventional CPUs.

## 8. Historical benchmark evidence (not rerun)

| Workload | Audited README result |
|---|---|
| M8.2 transfer / swap | 398 / 360 bytes |
| M8.3 ranked while / nested countdown | 359 / 370 bytes; M8.4 same sizes |
| M8.5 stack | 374 / 372 bytes |
| M8.6 frames | 413 / 398 bytes; 8–64 byte owned frames |
| M8.7 heap | 444–446 bytes; 8 MiB maximum requested payload; 2/2 fault cases |
| E1 billion full scan | 2770.307 ms one worker; 683.548 ms eight workers; 1620–1680 KiB HWM |
| E1 Kahn chain 100k nodes | 86.908 ms |
| E2 sample graph | 11 nodes, 12 data uses, 2 fault edges; 9/9 launches |
| E3 billion full scan | 3208.827 ms one worker; 16 KiB sampled HWM across 10M–1B |
| E3 paired E1 baseline | 2893 ms one worker, 1312 KiB HWM |
| AI1 executable | 1046 bytes |
| AI1 peak single-thread AVX2 | 28.491 billion terms/s |
| AI1 8192×8192, 16 evaluations | 38.824 ms vs safe Rust reference 425.268 ms; 16 MiB packed weights |

The user separately reported AI eight-worker scaling of ~2.5x and plateau; verify against AI_PARALLEL.md. Do not confuse it with E1's 4.05x range scan. Historical shared-VM measurements are not proof of dedicated-hardware performance. E3 smaller memory did not make it faster than the paired host baseline. AI1 safe Rust comparison is not an optimized BitNet comparison. Record peak RSS separately from virtual memory, including stacks and mappings.

## 9. Immediate phase P — performance correction before further AI expansion

P1 is the first action. Diagnose before optimizing. Do not assume bandwidth saturation from a scaling plateau: synchronization, decoding, cache misses, SMT, VM CPU quotas and NUMA can cause it too.

### P1: actionable benchmark protocol

1. Inspect AI_PARALLEL.md, AI_TUNING.md, AI_SESSION.md, AI_MODEL.md, benchmark sources, current CI and raw results. Identify exact benchmark commands and commit. Reproduce existing reference outputs before timing.
2. Capture CPU model, ISA flags, physical/logical cores, cache sizes, NUMA topology, RAM channels/speed if available, OS/kernel, compiler flags, frequency governor, affinity, cgroup quota and shared-host limitations. Useful Linux commands: `lscpu`, `lscpu -e`, `numactl --hardware`, `free -h`, `uname -a`, `perf list`. Check permissions first.
3. Measure sustainable memory bandwidth with a documented STREAM-like benchmark and read-only weight-stream benchmark. Distinguish cache-resident and DRAM-resident matrices; measure working sets below L2, around LLC, and well above LLC. Estimate minimum weight traffic from packed bytes × evaluations / seconds; do not call this measured DRAM bandwidth. Use memory-controller counters where supported.
4. Run equivalent 2-bit and five-trit kernels with 1,2,4,8,16 workers (only supported counts), physical-core pinning first, SMT separately. Separate allocation/setup, decoding, compute, barriers, join and end-to-end time. Use identical weights, activations, shape, accumulator and outputs. Include odd dimensions/tails and all ternary values.
5. Example counter invocation (replace placeholder with real benchmark command): `perf stat -r 5 -e cycles,instructions,cache-references,cache-misses,branches,branch-misses,context-switches,cpu-migrations,page-faults -- <benchmark command>`. Add supported LLC/DRAM events from perf list. Generic cache misses are not automatically DRAM misses. If PMU access denied, record unavailable rather than fabricate; use wall time and controlled bandwidth tests, then request dedicated hardware.
6. Warm up, randomize/interleave variants, collect repeated samples (e.g. >=15 timing samples), report median, dispersion and tail latency. Separate cold and warm runs. Report throughput, latency, speedup, efficiency, bytes/s, IPC, cache events, RSS, virtual memory and correctness. Save raw CSV/JSON, commands and environment manifest. Compare observed bandwidth to sustainable baseline and identify the limiting resource with evidence.
7. P1 acceptance: reproducible script, raw data, exact output checks, bottleneck conclusion with uncertainty, clear next experiment. No unsupported hardware claims. If no dedicated hardware is available, mark final hardware validation pending and continue only work justified by available evidence.

### P2–P8 correction backlog

| ID | Task and acceptance |
|---|---|
| P2 | Batch 1/4/8/16 independent sequences or users; reuse weight tiles across activations; report aggregate throughput, per-sequence latency and memory. Same-sequence autoregressive tokens cannot be batched arbitrarily; speculative verification/prefill are distinct. |
| P3 | Keep five-trit storage; compare lookup, arithmetic and SIMD register decoding, overlap decode/load, exact parity including tails and invalid codes. |
| P4 | Cache tiling, software prefetch, optional huge pages; measure TLB/cache impact and fallback; keep only measured wins. |
| P5 | INT8 KV cache for long contexts where quality passes; up to 75% payload reduction versus FP32 (50% versus FP16), scales/metadata add overhead. Compare logits, perplexity/quality, latency and memory. |
| P6 | Persistent pinned workers, bounded spin then sleep, lighter barriers/joins, physical-core affinity and NUMA placement; fuse legal norm/projection/activation steps; prove ownership and numerical semantics. |
| P7 | Replace per-run tuning with persistent CPU/ISA/shape/format/thread keyed selection; include compiler/kernel version, invalidate stale records, safe fallback and held-out performance tests. |
| P8 | Optimized 2-bit AVX2/AVX-512 baselines where supported, bitnet.cpp and llama.cpp TQ1_0 on same dedicated machine; pin revisions, equivalent inputs/precision/model/context/batch, exact kernel parity or documented model quality. |

No requirement to implement every speculative optimization if P1 disproves its value. P2–P8 can remain research baselines while M/E compiler work proceeds after evidence and necessary corrections. Never present Rust-hosted results as compiler-generated Niyam speed. Target 1.5–2x BitNet.cpp is a stretch goal, not achieved. Rough memory-bound single-token limit: bandwidth / bytes read per token; 80 GB/s / 4 GB = 20 tokens/s idealized, excluding other costs. Batching changes this relationship.

## 10. Ordered development plan after P

1. P1 diagnosis, then justified P2–P8 fixes and fair baseline.
2. M8.8 and M8.9 ownership and functions; M9.1–M9.6 general language. Revisit incomplete earlier acceptance gates rather than silently declaring them done.
3. E4 native scheduler; E5.1–E5.8 mathematical optimization, especially proven fusion and bounds-check elimination; E6 distributed execution when core prerequisites are ready.
4. Resume AI and migrate kernels to compiler-generated Niyam code, not merely Rust wrappers. Proposed AI11 real pretrained BitNet compatibility; AI12 tokenizer/model loading; AI13 attention and bounded KV cache; AI14 fair external comparisons; AI15 speculative decoding; AI16 automatic CPU-specific generation; AI17 verified DAG integration; AI18 complete native inference engine with stronger guarantees. These labels are proposed, not existing repo commitments. AI16/E5.8 and AI17/E4 should share implementations rather than duplicate them.
5. Continue stronger machine correspondence, library/tooling and independent audit. Compare equivalent applications with Rust std/no_std, C, Zig and Go as relevant: runtime, throughput, startup, binary size, memory, proof time, proof coverage and trusted base.

## 11. Security, proof and verification requirements

Historical artifact-verification issue reported by user: replacing `program` with a shell script and updating manifest hash could pass verification. Regression must reject tampered executable even with updated hash. Independently regenerate checked source/native bytes, compare exact bytes, validate certificate binding, toolchain and build environment; use atomic publication and consider TOCTOU. Reproducible regeneration alone is not a proof of full compiler correctness. Proof bundles may expose source; no source privacy/ZK claim.

IO1: all ten compact runtime-input profiles (including M8.8 multi-mapping branch and loop heap ELFs inside the 512-byte envelope, with `binary_size.rs` updated to `maxRecDepth 4096` for 500–512 byte ELFs) require `io.lean` at build/verify; independent ELF/header checks, 77-byte parser prefix, 64-byte printer suffix, decimal range/rejection/round-trip, modeled printer digit-loop, and malformed/tampered ELF regression checks in `native_io.rs`, `compact.rs`, `compact/portable_heap_tests.rs`, `cli.rs`, and `m8_control_flow.rs`. Parser/setup/exit block models, guard/computation bridges, hardware, OS, argv and syscalls still trusted. Legacy noncompact and AI tensor adapters outside IO1. Next hardening: instruction-step parser/setup/exit, composition with guards and computation, AI binary I/O. Do not equate abstract theorems or exact byte regeneration with full ISA correspondence.

Each PR: define supported subset and trust assumptions; add positive/negative and boundary tests; independently check proofs and axiom reports; compare interpreter/reference/native outputs; mutation tests for certificates and machine bytes; run formatting, Clippy, standard and explicit tests and CI using actual repo commands; record commit, toolchain, raw benchmark data and limitations. Fail closed on missing/invalid proof. No milestone complete until required checks pass. Preserve historical benchmarks and README banner; update roadmap and docs consistently. Use small PRs; do not merge or deploy without authorization where required.

## 12. Repository reading list

Base URL: https://github.com/blockmandev/Niyam/blob/main/ (verify default branch).

- README.md, ROADMAP.md, AGENTS.md, LANGUAGE_SPEC.md, ARCHITECTURE.md, MEMORY_MODEL.md, SECURITY_MODEL.md, RUST_INTEROP.md, BENCHMARKS.md
- TINY_BACKEND.md, RUNTIME_BACKEND.md, NATIVE_VERIFICATION.md, INPUT_BACKEND.md, INPUT_OPTIMIZATION.md, INPUT_REWRITE.md, INPUT_COMPACT.md, INPUT_LOOP.md
- CUSTOM_LOOP.md, PAIR_LOOP.md, WHILE_LOOP.md, WHILE_MACHINE.md, STACK_MACHINE.md, FRAME_MACHINE.md, HEAP_MACHINE.md, NATIVE_IO.md
- EXECUTION_GRAPH.md, COMPILER_DAG.md, NATIVE_STREAM.md, MATH_OPTIMIZATION.md, proofs/OptimizationLaws.lean
- AI_KERNEL.md, AI_RESEARCH.md, AI_SIMD.md, AI_BLOCKED.md, AI_SPARSE.md, AI_PARALLEL.md, AI_TUNING.md, AI_SESSION.md, AI_TRANSFORMER.md, AI_MODEL.md

Research starting points (verify versions and applicability): https://www.cs.cmu.edu/~guyb/papers/Ble93.pdf ; https://polly.llvm.org/ ; https://blog.sigplan.org/2021/04/06/equality-saturation-with-egg/ ; https://github.com/microsoft/BitNet ; https://github.com/ggml-org/llama.cpp . User cited published BitNet speedups and later Intel improvements; independently verify before using those numbers publicly.

## 13. Copy-paste instruction for the new chat

> This is the Niyam master handover. Continue engineering from the actual GitHub repository blockmandev/Niyam. First inspect the current branch, AGENTS.md, README, roadmap, latest PRs and CI, including the previously reported PR33 reference-model failure. Reconcile any changes since this snapshot. Our agreed order is P1 performance diagnosis, justified performance corrections P2–P8, then M8.8/M8.9 and the M series, E4/E5/E6, then AI. Start P1 now: identify actual bottlenecks using reproducible benchmarks and hardware counters where available. Do not add new AI features yet. Preserve proof gates and exact correctness, keep the README and roadmap synchronized, and distinguish Rust research kernels from Niyam-generated machine code. If you cannot run tests or access hardware, say exactly what is blocked and prepare a reproducible harness rather than invent results. Report changed files, PR links, test results, measurements, proof coverage, limitations and the next milestone.

**Handover limitation:** The 27 December 2026 historical baseline above is preserved alongside the 30 December 2026 M1/M2/M8 and `m2` (`r7`/`r9`) verification updates in Section 3. The 30 December 2026 verification ran on Windows x86-64 with pinned Rust 1.101.0 and Lean 4.19.0 (passing workspace checks, m1/r7/r9 Lean models, 6/7 m2 CLI gates, and standalone r9 P1 tests/parity); Linux x86-64 native ELF execution tests (`SKIP_HOST_CAPABILITY` on Windows) and pinned Linux PMU/`/proc` telemetry run on the managed Linux x86-64 runner per `docs/VERIFICATION.md`. Proposed P and later M/E/AI labels remain synchronized with `docs/ROADMAP.md` before implementation.
