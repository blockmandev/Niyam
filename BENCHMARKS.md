# Niyam benchmark protocol — no measurements yet

The project has no compiler or measured benchmark results as of this draft. Targets are hypotheses; do not market example sizes or speeds as evidence. Compare against pinned Rust, C/Zig, Blood and Rattle versions where features and build models are comparable and available.

## Metrics

| Metric | Method |
|---|---|
| Cold build | Clean cache, full compilation plus proof time, dependency setup separately |
| Incremental build | Warm build after controlled one-line relevant change; report invalidated proofs/modules |
| Proof search / check | Wall time, CPU time, peak RSS, obligations solved/total, unknown/timeouts, certificate size |
| Native performance | Identical inputs and outputs, release settings recorded, runtime median and tail |
| Binary size | Raw and stripped file bytes, linked shared dependencies and required runtime files reported separately |
| Runtime memory | Peak RSS, allocation count, peak live bytes where measurable, cleanup/resource tests |
| Compile memory | Peak RSS of complete build subprocess tree, including solver/compiler |
| Verification | Positive/negative fixture outcomes, verified coverage, assumptions and excluded features |
| Interop | Call overhead, adapter setup, copied bytes, isolation cost, trust class and feature coverage |

## Initial workload suite

- Closed pure return value; report entrypoint/printing overhead separately and ensure code is not optimized to a meaningless empty program.
- Bounded arithmetic and conditional expressions; vary sizes and boundary inputs.
- Acyclic calls with pre/postconditions; scale number of functions and proof obligations.
- Negative proof obligations: overflow, underflow, division by zero, violated contracts, invalid certificates and recursive functions.
- After ownership milestone: allocate/use/release bounded buffer; measure live memory and check negative ownership cases.
- After interop milestone: one supported pure crate wrapper and isolated vs direct trusted boundary where comparable.
- After concurrency milestone: replay deterministic scheduling workload and measure effects explicitly.

## Reproducibility

Record commit, toolchain/model/proof policy versions, dependency lock, CPU/RAM/OS, architecture, compiler and linker flags, cache state, environment, power settings if relevant, workload hashes and seed. Keep raw machine-readable samples and scripts. Prefer at least 10 measured repetitions for timing when practical after warm-up, report sample count, median, p95 (or clearly labeled range for very small samples), variance and failures. Do not drop unexplained outliers. Record elapsed wall time and peak memory, not estimates. Report build dependency download/setup separately. Use fresh processes where appropriate, validate results, prevent dead-code elimination in performance workloads, and pin inputs. Separate interpreter from native comparisons.

## Fairness and claims

Compare equal behavior, precision, platform, linkage and optimization goals. Explicitly separate builds with proof checking from ordinary unchecked builds; disclose coverage, toolchain trust and functionality differences. Include linking/runtime deployment requirements, not just one executable file. No claims of fastest, smallest, leak-free or universally secure without scoped evidence. Aspirational goals: low overhead, compact native executables, near-native performance and efficient incremental proof reuse; numeric thresholds remain unset until baseline measurements.
