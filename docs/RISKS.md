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
