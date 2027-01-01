# Niyam roadmap and acceptance gates

No calendar promises. Each milestone is gated by implementation, tests, evidence and maintainer review. Design documents are not evidence of a working compiler.

## M0 — foundation

Review language specification, architecture, memory/security and interoperability models; agree on license, repository layout and naming. Resolve normative conflicts; log decisions. Acceptance: specification versioned, v0.1 scope explicit, trust claims accurately bounded.

## M1 — minimal deterministic language (v0.1, done per owner decision; see docs/ROADMAP.md)

First implementation slices: checked reference evaluation, closed-main source-model proofs and proof-gated constant-result native emission, then universal interval-based numeric helper theorems and guarded main calls. Per owner decision recorded in `docs/ROADMAP.md`, `m1` (`M1`, `M2`, `M8`) is marked **done** (30 December 2026); managed Linux x86-64 native ELF execution branches remain tracked under `r7` (`M6`–`M7`) and pinned Linux P1 hardware telemetry (`>= 15` samples) remains tracked under `r9` (`E1`–`E6`) before final `r10` closeout and `M3`–`M5`. Do not claim full function quantification beyond the supported fragment or full machine-code verification until those proofs exist.

- Implement span-aware lexer/parser, resolver and type checker (U64, Bool, functions, immutable bindings and conditionals).
- Canonical typed IR and checked reference evaluator. Reject recursion/call cycles and unsupported syntax.
- Formal Lean AST/model, semantics and proofs of determinism and totality/safety for the accepted fragment; modular pre/postconditions and checked overflow/divisor/call obligations.
- Independent proof validation; Rust emission, pinned toolchain, executable and manifest.
- CLI check/build/run/verify with structured diagnostics and fail-closed output.

Acceptance fixtures: square(5)=25; add1(41)=42; Bool result; branch-guarded division; short-circuit invalid RHS not reached; reject wrong type, duplicate name, missing function, recursive call graph, false postcondition, unguarded overflow/underflow/divide by zero, callee precondition violation, false main precondition, malformed/missing certificate, solver failure and stale cache. Test interpreter vs compiled outputs across boundary values and generated supported programs. Verify build fails without fresh proofs and that artifacts record trusted Rust backend. Publish proof statements and remaining gaps. No heap/IO/async/imports, no end-to-end verified binary claim.

## M2 — ownership (v0.2, done per owner decision; see docs/ROADMAP.md)

M2.1 implements a separate closed resource-trace checker and axiom-free accounting/prefix-budget proofs in `proofs/Memory.lean` (151 axiom-free theorems); see MEMORY_PROTOTYPE.md. Per owner decision recorded in `docs/ROADMAP.md`, `m1` (`M1`, `M2`, `M8`) is marked **done** while native allocator correspondence, surface `.nym` ownership syntax, and full control-flow cleanup correspondence remain explicitly bounded in the TCB and tracked for future milestones.

Formalize bounded buffers, linear owners, transfer/release, scoped borrows and explicit failure cleanup. Prove relevant preservation and scoped cleanup properties; test all negative fixtures in MEMORY_MODEL.md. Add capability groundwork. Gate on tested/proved invariants of the supported model, not a blanket guarantee.

## M3 — Rust reuse (v0.3)

Pinned package graph, explicit interfaces, pure wrapper demo and trust manifest; isolation prototype for untrusted libraries. Gate on RUST_INTEROP.md acceptance, no implicit contract assumptions or unrestricted untrusted build steps.

## M4 — effects and security (v0.4)

Typed capability access, deterministic event model, resource quotas, sandbox policies, replay and hostile input tests. Gate on threat-model review, actual platform enforcement and documented trusted base.

## M5 — concurrency (v0.5)

Specify one supported deterministic concurrency model, cancellation and resource ownership across tasks. Prove or explicitly bound race/deadlock/termination claims. Test schedule/replay and cancellation cases. No blanket support for arbitrary Rust async.

## M6 — optimization (v0.6, experimental slice brought forward)

M6.1 implements opt-in direct ELF emission for the proved closed-result fragment, with exact byte-count certificates, byte regeneration and reproducible size benchmarks. See TINY_BACKEND.md and BENCHMARKS.md. This is not general runtime code generation and does not complete M1, M2, M6 or M7.

Incremental dependency/proof invalidation, verified or independently validated transformations, measured cold/warm builds and native performance/size. Gate on semantic equivalence tests, cache invalidation and published benchmark reports.

## M7 — verified backend research (v0.7+, experimental slice in progress)

M7.1 adds a structured stack IR with concrete source-result agreement checked by Lean and an opt-in native runtime encoder for closed expressions. The encoder remains trusted. See RUNTIME_BACKEND.md. Runtime input quantification, formal native instruction semantics, generalized proof-preserving lowering, ABI and allocator correspondence remain open.

M7.2 independently decodes actual emitted bytes for a straight-line unsigned calculation subset and checks the concrete result against the source/stack witness. General add/sub/mul arithmetic-agreement lemmas are axiom-free; the output adapter and general branches remain outside the model. See NATIVE_VERIFICATION.md.

M7.3 extends the concrete byte decoder to unsigned comparison, Boolean operations and bounded forward control flow. It validates instruction boundaries and stack-depth consistency across both structural branch paths, while proving the concrete taken-path result. No external input or universal path-value proof yet.

- M7.4: implemented opt-in one-argument U64 runtime input for the interval-proved arithmetic fragment, with universal source and stack-body correspondence and exact ELF replay. Input/precondition adapter and machine semantics remain trusted; see INPUT_BACKEND.md. More input types and universal native-byte proofs remain open.
- M7.5: implemented opt-in elimination of U64 body arithmetic fault branches after a universal axiom-free abstract word-equivalence/no-carry proof. Native input guard/adapter/encoding semantics remain trusted; see INPUT_OPTIMIZATION.md. Broader check elimination is open.
- M7.6: implemented opt-in verified arithmetic tree rewriting (checked literal folding, zero/one simplification) under successful original evaluation, with exact rewritten stack-code binding and universal result/no-carry proof. Broader optimization/CFG passes remain open. See INPUT_REWRITE.md.
- M7.7: implemented opt-in compact direct ELF input profile with axiom-free abstract selection theorem, register/immediate arithmetic, bounded temporary spills, short/near branches and minimal internal native U64 argument/output routines. Machine encoding and native adapters remain trusted; user-facing library and general register allocation remain open. See INPUT_COMPACT.md.
- M7.8: implemented reproducible size and launch-to-exit latency comparisons against Rust std, Rust no_std with a freestanding C entry/I/O shim, C libc, freestanding C and Zig. Three runtime inputs, 18 executables, 1,800 checked timing samples and measured proof/bundle costs. See BENCHMARKS.md and benchmarks/runtime-comparison/README.md. Broader workloads remain open.
- M7.9: implemented opt-in single bounded conditional recurrence intrinsic, universal axiom-free abstract no-wrap/no-borrow, result-range, source-agreement and iteration-count proof, compact x86-64 backwards-branch emitter with exact byte replay, and measured sustained recurrence (675 samples, nine profiles). See INPUT_LOOP.md. General loop syntax, arbitrary state/effects, native backwards-branch correctness and broader throughput workloads remain open.
- **m2 / r7 verification update (30 December 2026, portable Windows x86-64 host):** added shared safe-Rust ELF64 structural validator (`crates/niyam-proof/src/elf64.rs`: `validate_direct_elf64`), regression test (`crates/niyam-cli/tests/r7_direct_elf.rs`), and axiom-free Lean both-branch lowering correspondence theorems in `proofs/Native.lean` (`div_agrees`, `rem_agrees`, `cmp_agrees`, `Steps.trans`, `matchLower_corresponds`, `lower_branch_both_paths`, `check_lowered_program`), `proofs/NativeControlFlowTests.lean` (`branch_both_arms_verified`), and `proofs/InputCompact.lean` (`failCC_agrees`, `CompactSteps.trans`, `compact_plan_corresponds`, `compact_guard_both_paths`, `compact_guards_both_paths`, `compact_program_corresponds`). All 7 r7 Lean models (100% axiom-free) and all 4 r7 CLI gates (`tiny_proof_budget_and_tamper_gate`, `native_checked_profiles_and_replay`, `compact_input_proof_replay_and_tamper_rejection`, `compact_io_bundle_replay_and_forged_proof_hash`) passed under pinned Lean `4.19.0`; Linux x86-64 native ELF execution branches remain gated for the managed Linux runner per `docs/VERIFICATION.md`.


Define lower IR and target machine semantics. Prove transformations or translation validation, ABI and assumptions. Extend certificates across compiler layers; only claim byte-level correctness when the connecting theorem exists. Start with Linux x86-64; other targets are separate proof obligations.

## M8 — developer-defined verified control flow

- M8.1: experimental single-state `repeat_verified` with developer-defined inclusive interval invariant and arithmetic/conditional transition; axiom-free initialization/preservation, checked arithmetic, postcondition and exact count; direct ELF with exact source proof and byte replay. See CUSTOM_LOOP.md.
- M8.2: experimental two-state simultaneous updates and relational conservation invariant; guarded balanced transfers, swap, hold and reset, axiom-free abstract checked loop and exact byte regeneration. See PAIR_LOOP.md. Arbitrary relational/iteration-dependent invariants, more states and general expressions remain open.
- M8.3: experimental ranked while and one nested countdown with axiom-free abstract termination and count proof; independent exact loop-core template decoder binds native register/immediate/branch bytes to the abstract plan. See WHILE_LOOP.md. General ranking functions, arbitrary nested loops, full native instruction/stack correctness and machine-code correspondence remain open.

- M8.4: experimental independently decoded instruction-level model and finite step correspondence for ranked while/nested countdown cores. Proves returned count, modeled word arithmetic safety, backward branches and RSP preservation. See WHILE_MACHINE.md. Full ISA conformance, wrapper stack/memory safety and other native profiles remain open.

- M8.5: experimental decoded native stack core with 16-byte owned frame, two initialized aligned U64 slots, exact byte decoding, per-access bounds and cleanup on both branch paths. See STACK_MACHINE.md. Native heap, arbitrary pointers/spills and wrapper stack safety remain open.

- M8.6: experimental generalized 1–8 word native frames, immutable locals, explicit logical lease transfer/revocation, non-escaping read borrows, checked RAX/RCX spill/load/store and addition. Independent Lean plan/byte decoding, finite safe trace and matched frame cleanup. See FRAME_MACHINE.md. General references, mutable borrows, arbitrary spill allocation, control flow and native heap remain open.

- M8.7: experimental bounded runtime-sized native mapping (one lease, one initialized last-word read/write), independent exact ABI-block decoder, axiom-free abstract syscall outcomes, explicit failure exits and byte regeneration. See HEAP_MACHINE.md. Multiple mappings, arbitrary indexing, branching cleanup and full ISA/kernel correspondence remain open.

## E — verified execution and scalability (parallel track)

E1: host Kahn DAG planner and checked sequential evaluation; independent
rank replay; deterministic bounded-memory parallel range search and a
specific mathematical rewrite, with Lean model and billion-item measured
scans. See EXECUTION_GRAPH.md. Experimental, not strict native proof emission.

E2: implemented typed source-lowered scalar DAG with immutable unique
producer slots, explicit earlier data/fault edges, independent axiom-free
Lean exact graph reconstruction/audit and concrete input/outcome replay.
Supports straight-line eager functions with runtime U64/Bool parameters,
locals and pure inlined helpers. See COMPILER_DAG.md. General control
flow, contracts, heap ownership and universal/native correspondence pending.
E3: implemented a restricted, fused native bounded first-square stream
with deterministic order, constant register state, exact-byte regeneration
and axiom-free abstract loop/decoder proofs. No runtime collection, heap
or external scheduler. See NATIVE_STREAM.md. General DAG fusion pending.
E4: native verified parallel DAG scheduler, worker memory and synchronization.
E5: proof-producing algebraic optimization, SIMD and deterministic reductions:
monoid laws, closed forms, matrix powers, FFT/NTT, polyhedral transformations,
bounded e-graphs and near-base complement arithmetic. Foundational ordered
reduction and witnessed complement-product laws now checked axiom-free;
no optimizer rewrite enabled yet. See MATH_OPTIMIZATION.md.
E6: bounded streams, backpressure, native networking, distributed execution
and application-scale comparisons. No mandatory external scheduler/runtime.
Preserve the M8.8/M8.9 ownership and M9 application milestones.

**m2 / r9 verification update (30 December 2026, portable Windows x86-64 host):** E4–E6 bounded-resource, worker-count-independence, ordered-fault-preservation, and rewrite-budget Lean `4.19.0` certificates are verified in `proofs/ExecutionGraph.lean` (33 axiom-free + 20 `[propext]`-only; `NiyamExecutionGraph` = 26 matching CI + `NiyamScalableExecution` = 27), `proofs/CompilerDag.lean` (48 axiom-free), `proofs/NativeStream.lean` (50 axiom-free), and `proofs/OptimizationLaws.lean` (29 axiom-free). Portable CLI gates (`execution_graph_and_stream_commands` 0.10s, `compiler_dag_source_bound_cli` 18.31s), `native_stream::tests::exact_decoder_and_tamper` (19.65s), and the modular zero-unsafe standalone P1 harness (`benchmarks/r9-scalability-p1.rs` + `benchmarks/r9_scalability_p1/`: 9/9 tests, `--parity-only` `PARITY_GATE_OK stream=22 dag=36 opt=8 dist=8 negative_rejected=9`) passed; raw 240-sample desktop artifacts are in `benchmarks/r9-scalability-p1-{samples.tsv,summary.csv,report.json}`. `native_stream_bundle_and_forged_hash_rejection` (`#[cfg(all(target_os = "linux", target_arch = "x86_64"))]`) is `SKIP_HOST_CAPABILITY` on Windows pending the pinned Linux x86-64 runner. Host Rust thread scheduling, OS threads/affinity/NUMA/syscalls, real-socket E6 fault/retry semantics, and unlowered E4/E5 transforms remain in the TCB. **Next planned milestones (`r10` internal synthetic ternary workload selection and `M3`–`M5`) remain planned.**

## Future application target — blockchain and contracts (not scheduled)

After core, ownership and effects milestones, investigate a restricted deterministic execution profile/VM. Specify canonical transaction encoding, state transitions, fixed-width precision, linear asset ownership, deterministic gas and storage accounting, explicit ordered environment events, and contract deployment/upgrade semantics. All validators must use the same versioned state-transition rules. Foreign code and host calls must not introduce nondeterminism or uncontrolled authority. Verify financial invariants against stated specifications; protocol consensus, crypto, network availability and economic security need separate models and review. No blockchain or token implementation is part of M1.

## v1.0 readiness (not scheduled)

Versioned language compatibility policy; independent security review; clear runtime/dependency trust coverage; repeatable release pipeline, documented standard library and interop subset; reproducible proof/benchmark artifacts. Publish known limitations. No 100% security claim.

## AI track — parallel to execution/scalability (r10 internal workload selected)

Per owner decision, `m1` (`M1`, `M2`, `M8`) and `m2` (`r7`, `r9`) remain marked **done** while **managed Linux x86-64 native ELF execution under `r7` (`M6`–`M7`)** and **pinned Linux P1 hardware telemetry (`>= 15` samples) under `r9` (`E1`–`E6`)** are tracked as explicit prerequisites before final `r10` gate closeout and `M3`–`M5`.

### Selected `r10` workload — experimental synthetic ternary inference

The internally selected `r10` workload is **experimental synthetic ternary inference** (bounded research formats and kernels), composed of three existing baselines:

1. **AI1 packed ternary matvec kernel baseline** (`AI_KERNEL.md`, `examples/ternary_matvec.nym`, `crates/niyam-cli/src/ai.rs`, `crates/niyam-proof/src/ternary.rs`): hand-authored direct-ELF64 x86-64 template (`crates/niyam-cli/src/ai/ternary.S` / `ternary.hex`) patched with 9 bounded `u32` metadata fields and certified by the axiom-free concrete shape theorem `NiyamGenerated.program_ok` plus 8 pinned `NiyamTernary.*` standard-axiom theorems.
2. **AI10 `NYMMDL01` synthetic multi-layer checkpoint baseline** (`AI_MODEL.md`, `benchmarks/ternary-transformer.rs`, `benchmarks/ternary-model.py`): bounded research binary format (24-byte header, byte tokenizer vocab 258, 1–8 layers, dimension 8–1024 divisible by 8, context 1–256, 32 MiB cap, optional lossy INT8 KV cache validated separately against `f32`).
3. **Indexed session and sparse stream modes** (`benchmarks/ternary-session.rs` via `benchmarks/ternary-sparse.rs` `main`): persistent `stream-<mode>` and per-token `stream-fixed-<mode>` modes (accepting `rows` and `cols` in `1..=8192`, `tokens` in `1..=128`, `workers` in `1..=8` or `auto`, optional weight byte `cap`), backed by the AI5–AI8 sparse/blocked/parallel/tuning benchmarks.

### Execution-layer boundary and non-claims

- **Compiler-generated Niyam code vs. Rust host wrappers:** The strict Niyam compiler (`niyam-core`, `niyam-proof`, `niyam-codegen`) does **not** currently emit ternary tensor inference programs. `AI1` patches a hand-authored direct-ELF64 machine-code template (not lowered from ordinary scalar `.nym` IR). `AI2`–`AI10+` (`benchmarks/ternary-sparse.rs`, `benchmarks/ternary-session.rs`, `benchmarks/ternary-parallel.rs`, `benchmarks/ternary-tune.rs`, `benchmarks/pack5-simd.rs`, `benchmarks/ternary-transformer.rs`, `benchmarks/ternary-model.py`) execute in **standalone Rust host wrappers** outside the Cargo workspace. Do not report Rust-hosted benchmark throughput as compiler-generated Niyam performance.
- **Non-claims:** Not production trained-model serving, not GGUF/safetensors compatibility, not BitNet/llama.cpp parity, not full machine-code verification, and no natural-language quality or real-model accuracy claims.
- **Lean `4.19.0` proof coverage & TCB:** All 9 ternary proof files (`proofs/TernaryKernel.lean`, `proofs/TernaryModel.lean`, `proofs/TernaryParallel.lean` concatenated after `proofs/ExecutionGraph.lean`, `proofs/TernarySession.lean`, `proofs/TernaryTransformer.lean`, `proofs/TernaryTune.lean`, `proofs/Pack5SIMD.lean`, `proofs/Pack5Blocked.lean`, `proofs/SparseTernary.lean`) carry 78 checked theorems (27 axiom-free, 51 standard-axiom `propext`/`Quot.sound`/`Classical.choice`, zero `sorryAx`/`Lean.ofReduceBool`/custom axioms). Host Rust wrappers and SIMD/AVX2/VNNI/VBMI intrinsics, x86/AVX2 ISA semantics, allocator and OS thread scheduling, `f32` rounding, INT8 KV quantization error, and unauthenticated checkpoint provenance remain explicitly in the TCB. See `AI_KERNEL.md`, `AI_MODEL.md`, `docs/ROADMAP.md`, `docs/VERIFICATION.md`, and `docs/SECURITY.md`.

### Sub-milestone summary

AI1: implemented direct native packed ternary matvec with single-core scalar/AVX2 CPU dispatch, source-bound concrete shape certificate, experimental signed arithmetic model, exact regeneration and reproducible same-input native/Rust kernel benchmark. See AI_KERNEL.md.
AI2: packing research (`AI_RESEARCH.md`).
AI3–AI4: five-trit SIMD and cache-aware blocked lookup (`AI_SIMD.md`, `AI_BLOCKED.md`).
AI5: lossless sparse group/sign-mask ternary research (`AI_SPARSE.md`).
AI6–AI8: shared-weight multicore matvec, bounded hardware-aware tuning, and reusable `stream-*`/`stream-fixed-*` sessions (`AI_PARALLEL.md`, `AI_TUNING.md`, `AI_SESSION.md`).
AI9: functional synthetic single ternary transformer block (`AI_TRANSFORMER.md`).
AI10: bounded synthetic `NYMMDL01` multi-layer checkpoint inference with `f32`/INT8 KV cache (`AI_MODEL.md`).
AI10+: future real trained-model format conversion, verified lowering, speculative decoding, and external parity benchmarking remain planned; no full production model serving or quantum computation is implemented.

## IO1 — M8 compact backend hardening

Implemented shared compact decimal I/O certificate, independent exact
ELF/header and instruction decoding, axiom-free parser block and
printer digit-loop proofs, malformed/overflow cases and printer mutation
regression. Future: individual instruction-step semantics for all
parser/setup/exit paths, composition with verified guards and computation,
legacy and AI tensor input/output, stronger kernel/loader models.
Does not replace M8.8/M8.9 ownership milestones. See NATIVE_IO.md.
