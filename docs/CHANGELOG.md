# Foundation changelog

## Index

- Unreleased: foundation onboarding
- Prototype history: prior evidence and status

## Unreleased

- Added the project foundation index, a draft workspace layout for owner review and bounded local Watchman checks.
- Recorded the approved inference product scope, track order and proof boundaries.
- Verified `m1` foundation milestone completion across M1, M2, and M8 (M8.8) on 30 December 2026 (`rustc 1.101.0`, pinned Lean `4.19.0` commit `6caaee842e94`): `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets --locked -- -D warnings`, `cargo test --workspace --locked` (93 passed, 0 failed), and portable Lean-backed `cargo test --workspace --locked -- --ignored` (34/34 passed across `niyam-proof` 24, `niyam-cli` bin 6, `m1_ir` 1, and `cli` 3 including non-Linux `E_TARGET` rejection; the 22 Linux x86-64 native ELF execution tests run on the pinned Linux runner per [VERIFICATION.md](VERIFICATION.md)).
- Verified 234/234 axiom-free Lean theorems across `proofs/Core.lean` (13/13 including `Niyam.guard_modular` and `Niyam.ir_lower_program_correct`), `proofs/Memory.lean` (151/151), and `proofs/HeapMachine.lean` (70/70), plus 30/30 full CI Lean model checks across all 31 `proofs/*.lean` files with zero `axiom`, `sorry`, `admit`, `native_decide`, or `unsafe` declarations.
- Verified standalone ternary benchmark parity against the checked unpacked integer matvec oracle: `benchmarks/ternary-sparse.rs` (with `ternary-session.rs`, `ternary-parallel.rs`, and `ternary-tune.rs`: 14/14 `-D warnings` tests), `benchmarks/ternary-transformer.rs` (10/10), and `benchmarks/ternary-pack5.rs` (3/3), plus end-to-end `ternary-sparse` CLI bitwise parity (`parallel-scalar`, `stream-scalar`, `stream-fixed-scalar`, `stream-auto`) and fail-closed `E_STREAM` truncated-stdin rejection.
- Recorded the 30 December 2026 trust audit (`[workspace.lints.rust] unsafe_code = "forbid"` across all 6 workspace crates, zero `unsafe` blocks, zero third-party Cargo dependencies, zero open auditor findings, and explicit TCB boundaries covering lexer/parser, AST-to-IR lowering, obligation generator, constant-result Rust emitter, `rustc`/linker, Lean kernel, Linux ELF loader/syscall ABI, CPU ISA beyond modeled subsets, surface `.nym` ownership syntax, general OS allocator correspondence, and standalone Rust benchmark SIMD wrappers).
- Documented the r7 (M6–M7 verified direct ELF backend), r9 (E1–E6 execution and scalability), and r10 (synthetic ternary AI workload) acceptance gates in [ROADMAP.md](ROADMAP.md).

## Prototype history

The [root README](../README.md#development-progress) and [root roadmap](../ROADMAP.md) record existing experimental compiler, ownership, control-flow and research slices. The [benchmark log](../BENCHMARKS.md) records historical measurements by workload and toolchain. This onboarding records existing evidence and leaves P1 diagnosis and all track completion gates open.
