# Verification

## Index

- Provisioning: pinned Linux runner and checker
- Running checks: workspace baseline and proof replay
- Assurance boundary: what each proof or check establishes
- Track acceptance gates: entry, proof, negative and TCB boundaries for r7, r9 and r10
- Portable m2 verification snapshot (30 December 2026): host baseline, Lean proofs and P1 parity evidence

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
| Universal numeric helper theorem | `proofs/Core.lean` checks canonical typed IR (`niyam-ir-v1` / `core-model-v1`), modular helper-to-helper contracts (`Niyam.guard_modular`), and IR-to-core lowering correspondence (`Niyam.ir_lower_program_correct`) axiom-free across all 13 named core theorems. Lexer/parser and AST-to-IR lowering remain trusted. |
| Ownership certificate | A closed resource trace proves its specified transitions, prefix budget and cleanup in `proofs/Memory.lean` (151 axiom-free theorems). Native allocator correspondence and surface `.nym` ownership syntax remain separate obligations. |
| Runtime or native profile | Byte replay and size budgets give artifact evidence. Instruction correspondence applies strictly to the explicitly modeled subset per profile, not full ISA or OS loader correctness. |

Trust the pinned Lean kernel and approved axioms. The parser, AST-to-IR translation, proof plumbing and unmodeled portions of each profile remain in the trusted base. The Rust-backed profile also trusts rustc and the linker. Loading, syscall adapters and platform behavior remain assumptions where the theorem does not cover them. Strict admission rejects an unsupported obligation, failed checker or rejected proof. Tests, solver verdicts, hashes and rebuilds cannot establish a theorem by themselves. See the [root architecture](../ARCHITECTURE.md), [proof model](../proofs/README.md) and [security guide](SECURITY.md).

## Track acceptance gates

Exact entry criteria, Lean proof obligations, negative test cases, and trusted computing base boundaries are pinned per track in [ROADMAP.md](ROADMAP.md) and verified with the commands in [TESTING.md](TESTING.md):

| Track | Entry gate | Proved layer / Lean obligations | Trusted layer (outside proof) |
| --- | --- | --- | --- |
| r7 (M6–M7 direct ELF x86-64) | m1 (M1, M2, M8) green on pinned Linux x86-64 with LF Git blobs and tmpfs scratch. | Modeled instruction subsets, ELF layout/budget checks, and exact byte replay across `proofs/Runtime.lean`, `proofs/Native.lean`, `proofs/NativeControlFlowTests.lean`, `proofs/Input.lean`, `proofs/InputOptimize.lean`, `proofs/InputRewrite.lean`, `proofs/InputCompact.lean`, and `proofs/NativeIO.lean` (axiom-free). Promotion out of experimental requires lowering correspondence covering both branch paths. | Linux kernel ELF loader, virtual memory/syscall ABI, CPU ISA beyond modeled subset, `argv`/`envp`, unmodeled wrapper setup/exit, and unproved Rust lowering. |
| r9 (E1–E6 execution and scalability) | m1 green with zero regressions; explicit bounded scope and threshold declared before each E4–E6 slice. | `proofs/ExecutionGraph.lean` (pinned `propext`-only subset; strict axiom-free unchanged), `proofs/CompilerDag.lean`, `proofs/NativeStream.lean`, and `proofs/OptimizationLaws.lean` (axiom-free). Requires deterministic first-match parity, ordered faults, and bounded `O(P)` auxiliary state. | Unproved host Rust execution/schedulers, OS threads/affinity/NUMA/syscalls, E6 network/distributed fault assumptions, and unlowered E4/E5 rewrites. |
| r10 (AI1–AI10+ synthetic ternary inference) | M1/M2/M8 complete for internal selection; `m1`/`m2` done per owner decision while managed Linux x86-64 native ELF execution (`r7`) and pinned Linux P1 hardware telemetry (`>= 15` samples, `r9`) remain prerequisites before final `r10` closeout and `M3`–`M5`. | All 9 ternary proof files (`proofs/TernaryKernel.lean`, `proofs/TernaryModel.lean`, `proofs/TernaryParallel.lean` concatenated after `proofs/ExecutionGraph.lean`, `proofs/TernarySession.lean`, `proofs/TernaryTransformer.lean`, `proofs/TernaryTune.lean`, `proofs/Pack5SIMD.lean`, `proofs/Pack5Blocked.lean`, `proofs/SparseTernary.lean`): **78 theorems** (27 axiom-free, 51 standard-axiom `propext`/`Quot.sound`/`Classical.choice`, zero `sorryAx`/`Lean.ofReduceBool`/custom axioms) plus axiom-free `NiyamGenerated.program_ok`, and unpacked integer matvec oracle parity. See [ROADMAP.md](ROADMAP.md#lean-4190-theorem-and-axiom-inventory-all-9-ternary-proof-files). | Host Rust wrappers (`benchmarks/ternary-sparse.rs`, `ternary-session.rs`, `ternary-transformer.rs`, `ternary-model.py` — not compiler-generated Niyam code) and SIMD/AVX2/VNNI/VBMI intrinsics, x86/AVX2 ISA semantics, OS scheduler/allocator, `f32` rounding, INT8 KV quantization error, and unauthenticated checkpoint provenance. Experimental synthetic inference only — not production trained-model serving, GGUF/safetensors compatibility, BitNet/llama.cpp parity, full machine-code verification, or natural-language accuracy claims. |

### `r10` negative fail-closed rejection requirements

Before admitting any `r10` artifact or benchmark output, reject: truncated checkpoint prefixes, malformed magic/header/shape/vocab, oversized metadata lengths, zero/non-finite/out-of-range gains, out-of-range 5-trit codes (`243..255`), nonzero partial final-trit padding, non-finite or out-of-range embeddings (`|v| > 1000`), invalid 2-bit weight code `3` (AI1), trailing bytes, context exhaustion, layer-position skew (session-poison rejection), forged AI kernel bundle or proof hashes (even with recomputed manifest SHA-256), missing or unpinned `NIYAM_LEAN`, and any `sorryAx` or unlisted axiom in Lean checker output.

No track may claim machine-code verification or production trained-model serving without the corresponding connecting proof and independent reproduction evidence.

## Portable m2 verification snapshot (30 December 2026)

On Windows x86-64 (`rustc 1.101.0`, `cargo 1.101.0`, pinned Lean `4.19.0` commit `6caaee842e94` via `NIYAM_LEAN`):

- Workspace baseline: `cargo fmt --all -- --check` (exit 0), `cargo clippy --workspace --all-targets -- -D warnings` (exit 0), `cargo test --workspace --locked` (exit 0; 110 passed, 0 failed, 42 ignored across all 6 crates including `scalability` and `r7_direct_elf`; zero m1 regressions).
- m2 CLI gates: 6/7 portable gates passed (`tiny_proof_budget_and_tamper_gate` 176.72s, `native_checked_profiles_and_replay` 493.72s, `compact_input_proof_replay_and_tamper_rejection` 112.05s, `compact_io_bundle_replay_and_forged_proof_hash` 41.97s, `execution_graph_and_stream_commands` 0.41s, `compiler_dag_source_bound_cli` 18.31s), plus portable r9 certificate/bundle gates (`r9_certificates_replay_all_four_models` and `native_stream_portable_bundle_replay_and_tamper`); `native_stream_bundle_and_forged_hash_rejection` is `#[cfg(all(target_os = "linux", target_arch = "x86_64"))]` gated and recorded as `SKIP_HOST_CAPABILITY` on Windows.
- Lean `4.19.0`: all 3 m1 models (`Core.lean` 13, `Memory.lean` 151, `HeapMachine.lean` 70), all 7 r7 models (100% axiom-free: `RuntimeModel` 14, `NativeModel` 34, `InputModel` 17, `InputOptimizeModel` 40, `InputRewriteModel` 55, `InputCompactModel` 65, `NativeIO` 33), and all 4 r9 models (`ExecutionGraph` 33 axiom-free + 20 `[propext]`-only, `CompilerDagModel` 48 axiom-free, `NativeStream` 50 axiom-free, `OptimizationLaws` 29 axiom-free) exited 0 and matched every `.github/workflows/ci.yml` grep policy.
- Standalone r9 P1 harness (`benchmarks/r9-scalability-p1.rs` + `benchmarks/r9_scalability_p1/`): `rustc --edition 2021 -O -D warnings --test` passed 9/9 (1.43s) and `--parity-only` passed `PARITY_GATE_OK stream=22 dag=36 opt=8 dist=8 negative_rejected=9`. Raw artifacts live in `benchmarks/r9-scalability-p1-{samples.tsv,summary.csv,report.json}`.
- Linux-native ELF execution and pinned hardware PMU/`/proc` RSS telemetry remain required on the managed Linux x86-64 runner before final native promotion. See [ROADMAP.md](ROADMAP.md#verified-m2-verification-evidence-30-december-2026) and [review/verification.md](review/verification.md).
