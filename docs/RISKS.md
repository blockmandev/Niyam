# Project risks

## Index

- Evidence and controls: risks to proof, performance and portability claims

## Evidence and controls

| Risk | Control |
| --- | --- |
| Source, IR or artifact mismatch | Check bindings and replay the exact artifact. Exercise corruption, stale inputs and unsupported cases. Keep claims at the [modeled layer](../SECURITY_MODEL.md). |
| Proof acceptance under checker failure or hidden assumptions | Pin Lean, reject absent or invalid proofs and check allowed axioms. Record trusted layers and require independent review. |
| Native ownership or foreign code exceeds the proven fragment | Gate changes on the [memory model](../MEMORY_MODEL.md) and [interop policy](../RUST_INTEROP.md). Keep effect and resource boundaries explicit. |
| Synthetic throughput overstates deployment performance | Demand exact output parity, host and run metadata, raw samples, fair baselines and uncertainty. Distinguish host Rust research kernels from Niyam-emitted programs. See [benchmark methodology](../BENCHMARKS.md). |
| Tool or platform drift | Keep existing pins and locked tests. Treat non-Linux smoke results as host-only evidence and preserve missing proof or target checks as open findings. |
| Small-work parallel scheduling overhead (r9) | On the 30 December 2026 Windows desktop P1 run, `kahn_dag_parallel` (1,024 nodes) and `opt_assoc_reduce` (200k items) remained sync-bound at `P >= 2` even after switching to a persistent bounded-channel worker pool (cutting DAG latency 13.4x–25.4x vs spawn-per-level). Keep sequential fallback below the measured break-even threshold and validate final thresholds on pinned Linux x86-64 hardware. |
| Pre-existing `unsafe` intrinsics in standalone AI research harnesses | First-party `crates/` and `benchmarks/r9*` enforce `unsafe_code = "forbid"` with zero `unsafe` blocks. Keep pre-existing AVX2/VNNI/VBMI `unsafe` blocks in `benchmarks/pack5-simd.rs`, `benchmarks/ternary-parallel.rs`, and `benchmarks/ternary-sparse.rs` explicitly outside verified compiler claims and audit them before `r10` promotion. |
