# Verification area review

## Index

- Inventory: indexed documentation coverage and read-only crate helper inventory
- Responsibilities and callers: current workspace paths
- Platform evidence separation: managed Linux baseline versus Windows and macOS host checks
- Findings: runner, tests and possible reorganization

## Inventory

`code_orphans` previously reported 713 indexed definitions without doc comments in the baseline checkout: 468 under `crates` (including 204 functions and 129 methods) and 245 under `benchmarks`, with no entries under `proofs` because the index does not cover Lean files (confirmed on `proofs/Core.lean`). That tool measures documentation coverage, not reachability.

No Rust source files under `crates` were modified for this review. A read-only Python static scan of `crates` (47 `.rs` files, 44 under `src`) recorded the following symbol inventory:

### Unreferenced and test-only public helpers

- [niyam-eval/src/lib.rs](../../crates/niyam-eval/src/lib.rs#L590) — `pub fn evaluate_ir_spec` (1 occurrence across `crates`; documented with `Topic: mathematical contract arithmetic`).
- [niyam-proof/src/lib.rs](../../crates/niyam-proof/src/lib.rs#L783) — `pub fn model_version` (1 occurrence across `crates`; documented with `Topic: strict source proof lowering`).
- [niyam-eval/src/lib.rs](../../crates/niyam-eval/src/lib.rs#L649) — `pub fn evaluate_ir_main_checked` (1 non-test occurrence, 7 total; exercised only in tests).
- [niyam-proof/src/heap_machine.rs](../../crates/niyam-proof/src/heap_machine.rs#L255) — `pub fn memory_certificate` (1 non-test occurrence, 5 total; exercised only in tests).
- Note: `partial_cmp` in `crates/niyam-eval/src/bignat.rs:284` is a `PartialOrd` trait implementation, not an orphan. `crates` contains zero `#[allow(dead_code)]` attributes and zero `unsafe` items (`#![forbid(unsafe_code)]` is declared in `crates/niyam-cli/src/main.rs` and `crates/niyam-cli/tests/m1_ir.rs`).

### Non-test helper functions without `///` doc comments (read-only inventory)

All 244 non-test `fn` definitions lacking preceding `///` doc comments across `crates/*/src/**/*.rs` occur in 20 files across `niyam-cli` (111), `niyam-ownership` (5), and `niyam-proof` (128). `niyam-core`, `niyam-eval`, and `niyam-syntax` have 0 docless non-test functions. A follow-up check of `crates/niyam-proof/src/lib.rs` lines 549–868 (after its `#[cfg(test)]` helper `prepare` and before `mod tests`) also found 0 docless functions.

| File | Count | Symbols (line) |
| --- | --- | --- |
| [crates/niyam-cli/src/ai.rs](../../crates/niyam-cli/src/ai.rs) | 14 | `parse` (24), `packed` (61), `input` (64), `output` (67), `metadata` (70), `proof` (83), `image` (91), `manifest` (115), `budget_check` (125), `build` (131), `verify` (168), `validate` (191), `reference` (204), `run_reference` (226) |
| [crates/niyam-cli/src/compact.rs](../../crates/niyam-cli/src/compact.rs) | 35 | `emit` (22), `pos` (25), `short` (28), `patch_short` (32), `condition` (202), `parse_u64` (214), `literal_rcx` (247), `literal_rax` (256), `guard` (271), `register` (301), `immediate` (313), `body` (342), `write_u64` (369), `signed8` (394), `signed32` (397), `has_input` (400), `image` (409), `loop_plan_image` (417), `custom_tree` (452), `near` (474), `patch_near` (480), `custom_loop_image` (489), `custom_loop_plan_image` (492), `pair_action` (534), `pair_loop_image` (554), `pair_loop_plan_image` (562), `while_plan_image` (618), `stack_plan_image` (675), `frame_plan_image` (715), `heap_plan_image` (874), `stream_plan_image` (934), `image_plan` (977), `program` (1000), `run` (1003), `guard` (1008) |
| [crates/niyam-cli/src/execution_graph.rs](../../crates/niyam-cli/src/execution_graph.rs) | 8 | `parse` (33), `execute` (92), `validate_order` (135), `edge_count` (157), `validate_range` (169), `partition` (178), `stream_square` (185), `symbolic_square_9999` (236) |
| [crates/niyam-cli/src/input.rs](../../crates/niyam-cli/src/input.rs) | 13 | `file` (26), `build_name` (34), `manifest` (43), `build` (87), `build_opt` (91), `build_rewritten` (100), `build_compact` (109), `build_files` (118), `verify` (170), `verify_opt` (182), `verify_rewritten` (194), `verify_compact` (206), `verify_files` (218) |
| [crates/niyam-cli/src/input_loop.rs](../../crates/niyam-cli/src/input_loop.rs) | 12 | `build` (126), `build_custom` (136), `build_pair` (146), `build_while` (156), `build_while_machine` (162), `build_stack_machine` (168), `build_frame_machine` (174), `build_heap_machine` (180), `build_stream` (186), `verify` (248), `verify_custom` (260), `verify_pair` (272) |
| [crates/niyam-cli/src/native_checked.rs](../../crates/niyam-cli/src/native_checked.rs) | 3 | `manifest` (24), `build` (34), `verify` (72) |
| [crates/niyam-cli/src/runtime.rs](../../crates/niyam-cli/src/runtime.rs) | 16 | `emit` (25), `rel` (28), `patch` (34), `fault_if` (42), `push` (46), `lower` (58), `lower_proven_body` (138), `finish` (162), `optimized_input_image` (215), `rewritten_input_image` (218), `input_image_inner` (221), `image` (266), `image_with_boundary` (269), `manifest` (277), `build` (286), `verify` (324) |
| [crates/niyam-cli/src/test_native.rs](../../crates/niyam-cli/src/test_native.rs) | 2 | `install` (10), `execute` (18) |
| [crates/niyam-cli/src/tiny.rs](../../crates/niyam-cli/src/tiny.rs) | 8 | `image` (22), `elf` (45), `budget` (87), `target` (98), `bytes` (105), `manifest` (117), `build` (127), `verify` (164) |
| [crates/niyam-ownership/src/lib.rs](../../crates/niyam-ownership/src/lib.rs) | 5 | `budget` (21), `lean_commands` (24), `number` (29), `bind` (43), `parse` (67) |
| [crates/niyam-proof/src/compiler_dag.rs](../../crates/niyam-proof/src/compiler_dag.rs) | 20 | `ty_name` (42), `fallible` (48), `op_type` (51), `lean` (61), `data` (70), `dependencies` (79), `emit` (93), `pop` (109), `code` (114), `lower` (164), `lean` (188), `plan` (203), `eval` (247), `display` (281), `evaluate_binary` (319), `types` (338), `values` (348), `add_execution` (368), `prepare` (403), `parse_inputs` (435) |
| [crates/niyam-proof/src/custom_loop.rs](../../crates/niyam-proof/src/custom_loop.rs) | 14 | `lean` (19), `lean` (35), `source` (50), `text` (53), `count_limit` (56), `seed` (59), `step` (62), `scope` (67), `invariant` (73), `num` (76), `named` (82), `tree` (112), `preservation` (217), `check_custom_loop` (343) |
| [crates/niyam-proof/src/frame_machine.rs](../../crates/niyam-proof/src/frame_machine.rs) | 10 | `lean` (18), `source` (44), `limit` (47), `frame_bytes` (50), `ops` (53), `scope` (107), `name` (113), `bound` (129), `get` (138), `check_frame` (392) |
| [crates/niyam-proof/src/input.rs](../../crates/niyam-proof/src/input.rs) | 21 | `source` (83), `text` (86), `guards` (89), `body` (92), `seq` (96), `visit` (99), `lean` (112), `compile` (124), `rewrite` (136), `body` (174), `guards` (190), `input` (310), `text` (313), `input` (370), `body` (373), `text` (376), `select` (465), `lean` (476), `input` (499), `plan` (502), `text` (505) |
| [crates/niyam-proof/src/input_loop.rs](../../crates/niyam-proof/src/input_loop.rs) | 8 | `source` (25), `text` (28), `plan` (31), `invalid` (36), `number` (42), `named` (49), `literal32` (52), `check_loop` (166) |
| [crates/niyam-proof/src/native_stream.rs](../../crates/niyam-proof/src/native_stream.rs) | 7 | `source` (17), `limit` (20), `divisor` (23), `scope` (88), `named` (94), `le_literal` (97), `check_native_stream` (168) |
| [crates/niyam-proof/src/pair_loop.rs](../../crates/niyam-proof/src/pair_loop.rs) | 21 | `lean` (16), `variable` (22), `lean` (38), `lean` (54), `source` (72), `text` (75), `count_limit` (78), `seed` (81), `step` (84), `projection` (87), `scope` (91), `invariant` (97), `num` (100), `named` (106), `side` (109), `offset` (118), `action` (127), `step` (160), `action_witness` (179), `preservation` (220), `check_pair_loop` (366) |
| [crates/niyam-proof/src/runtime.rs](../../crates/niyam-proof/src/runtime.rs) | 6 | `then` (18), `branch` (21), `lean` (24), `tick` (43), `block` (52), `lower_dag` (160) |
| [crates/niyam-proof/src/stack_machine.rs](../../crates/niyam-proof/src/stack_machine.rs) | 10 | `offset` (13), `lean` (19), `source` (41), `plan` (44), `scope` (102), `num` (108), `named` (115), `binary` (118), `side` (127), `check_stack` (248) |
| [crates/niyam-proof/src/while_loop.rs](../../crates/niyam-proof/src/while_loop.rs) | 11 | `source` (18), `limit` (21), `stride` (24), `batch` (27), `certify_core` (65), `scope` (123), `num` (129), `named` (136), `binary` (139), `transition` (148), `check_while` (284) |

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

## Platform evidence separation

| Environment | Scope | Evidence and status rules |
| --- | --- | --- |
| Managed Linux baseline (authoritative native gate) | Ubuntu 24.04 x86-64, `rustc 1.101.0`, checksum-verified Lean `4.19.0`, Git blob LF bytes, Linux-native executable tmpfs scratch | Executes `cargo fmt`, `cargo clippy`, standard workspace tests, Lean model/axiom checks, and the full ignored native ELF execution and replay suite. All m1, r7, r9, and r10 native acceptance claims require this baseline. |
| Windows host checks (non-gating portability) | Windows x86-64 host checkout (may convert working-tree line endings to CRLF; no native Linux ELF execution, WSL, or Docker in worker sandboxes) | Covers portable Rust tests, static/doc checks, and portable Lean checks only. Linux x86-64 native ELF execution tests are recorded as `SKIP_HOST_CAPABILITY`, never silently ignored or counted as passing native gates. |
| macOS host checks (non-gating portability) | macOS host (x86-64 or ARM64; no native Linux x86-64 ELF loader) | Covers portable Rust checks and Lean checks only when pinned toolchains are available; Linux x86-64 native ELF execution tests are likewise `SKIP_HOST_CAPABILITY` and do not substitute for the managed Linux baseline. |

## Findings

- **Historical Windows intake items (separate from managed Linux baseline; verified fixed in current checkout):**
  - Earlier Windows intake reported two proof unit-test failures caused by LF-only replacements against CRLF `include_str!` fixtures (`while_loop::tests::rejects_non_decreasing_and_unsafe` and `heap_machine::tests::heap_admission_and_lifetimes`) plus a Windows Clippy `unused_mut` error at `Scratch::create`.
  - Read-only inspection of the current checkout confirms all three are now addressed: [while_loop.rs](../../crates/niyam-proof/src/while_loop.rs#L300) and [heap_machine/tests.rs](../../crates/niyam-proof/src/heap_machine/tests.rs#L76) call `normalize_lf` before matching LF/CRLF variants, and [Scratch::create](../../crates/niyam-proof/src/lib.rs#L130) gates `let mut builder` behind `#[cfg(unix)]` with an immutable binding under `#[cfg(not(unix))]`. Keep these Windows portability items tracked separately from the managed Linux CI-byte snapshot check.
- **Linux scratch filesystem requirement:** Five native executable launches on Windows-backed scratch previously failed with `No such file or directory`; all five passed on executable Linux tmpfs at the checkout-relative scratch path. Use Linux-native build and executable scratch for the authoritative baseline.
- **Staging duplication (future cleanup):** [Tiny build](../../crates/niyam-cli/src/tiny.rs) and [native-checked build](../../crates/niyam-cli/src/native_checked.rs) duplicate private staging, permissions, byte readback and atomic publication. A future approved change can share staging and publication while preserving each profile's checks, manifest and verifier.
- **No dead-code suppression or removal claimed:** The call paths inspected did not establish dead code beyond noting the two unreferenced public helpers (`evaluate_ir_spec` and `model_version`) and two test-only public helpers (`evaluate_ir_main_checked` and `memory_certificate`) above. Check profile entry points and external callers before proposing removal.
- **m2 (`r7` and `r9`) audit update (30 December 2026, Windows x86-64):**
  - Added safe-Rust ELF64 structural validator [crates/niyam-proof/src/elf64.rs](../../crates/niyam-proof/src/elf64.rs) (`validate_direct_elf64`), scalability certificate and bounded execution verifier [crates/niyam-proof/src/scalability.rs](../../crates/niyam-proof/src/scalability.rs), regression test [crates/niyam-cli/tests/r7_direct_elf.rs](../../crates/niyam-cli/tests/r7_direct_elf.rs), portable heap/IO checks in `crates/niyam-cli/src/compact/portable_heap_tests.rs`, shared CLI test helpers under `crates/niyam-cli/tests/cli_helpers/` and `crates/niyam-cli/tests/common/`, and modular P1 harness submodules under `benchmarks/r9_scalability_p1/`.
  - Static compliance scan across `crates/` confirmed **0** `unsafe` code items (`[workspace.lints.rust] unsafe_code = "forbid"`), **0** `#[allow]`/`#[expect]` attributes, and **0** external third-party Cargo dependencies in `Cargo.toml`/`Cargo.lock`. Across all 31 `proofs/*.lean` files, **0** `axiom`, `sorry`, `admit`, `native_decide`, or `unsafe` declarations were found (only prose comments matched `sorry`/`native_decide`).
  - Across `benchmarks/`: `benchmarks/r9-scalability-p1.rs` and `benchmarks/r9_scalability_p1/` contain **0** `unsafe` code and **0** `#[allow]`/`#[expect]` attributes. Pre-existing standalone AI research scripts outside the workspace contain `unsafe` AVX2/VNNI/VBMI intrinsics (`pack5-simd.rs`: 13 hits, `ternary-parallel.rs`: 2 hits, `ternary-sparse.rs`: 8 hits) and 3 `#[allow(...)]` attributes (`pack5-simd.rs:91`, `ternary-sparse.rs:8`, `ternary-transformer.rs:10`).
  - Portable gates passed (`rustc 1.101.0`, pinned Lean `4.19.0` commit `6caaee842e94`): `cargo fmt --all -- --check` (0), `cargo clippy --workspace --all-targets -- -D warnings` (0), `cargo test --workspace --locked` (0; 110 passed, 0 failed, 42 ignored), `native_stream::tests::exact_decoder_and_tamper` (0; 19.65s), 6/7 m2 CLI gates (`tiny_proof_budget_and_tamper_gate` 176.72s, `native_checked_profiles_and_replay` 493.72s, `compact_input_proof_replay_and_tamper_rejection` 112.05s, `compact_io_bundle_replay_and_forged_proof_hash` 41.97s, `execution_graph_and_stream_commands` 0.41s, `compiler_dag_source_bound_cli` 18.31s), portable r9 replay/bundle checks (`r9_certificates_replay_all_four_models` and `native_stream_portable_bundle_replay_and_tamper`), standalone `benchmarks/r9-scalability-p1.rs` (`--test` 9/9 in 1.43s, `--parity-only` `PARITY_GATE_OK stream=22 dag=36 opt=8 dist=8 negative_rejected=9`), 3 m1 Lean models (`Core.lean` 13, `Memory.lean` 151, `HeapMachine.lean` 70), 7 r7 Lean models (100% axiom-free), and 4 r9 Lean models (matching all `.github/workflows/ci.yml` grep counts). `native_stream_bundle_and_forged_hash_rejection` and Linux ELF execution branches inside r7 tests are `#[cfg(all(target_os = "linux", target_arch = "x86_64"))]` gated and recorded as `SKIP_HOST_CAPABILITY` on Windows pending managed Linux x86-64 runner verification.
