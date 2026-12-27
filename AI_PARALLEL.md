# AI6 — Shared-weight, deterministic fork/join matvec research

Standalone benchmark extending AI5. Uses Rust standard scoped
threads, no extra package, no duplicated packed matrix, and no
production ELF change. This is a specialized three-stage DAG,
not a general dynamic Kahn scheduler or multi-layer transformer.

## Execution and invariants

1. Parse/validate the encoded rows. Partition [0,rows) at
   boundary(i)=floor(rows*i/workers), matching the E2
   ExecutionGraph mathematical partition (lo=0).
   Actual worker count=min(requested, rows), bounded by 64.
   Auto uses OS available_parallelism, not a performance tuner.
2. Compute sparse byte boundaries by validated prefix scans,
   retaining only one Shard per worker, not a per-row index.
   Prepare one shared activation representation.
3. Spawn scoped workers (256 KiB requested stack per worker)
   borrowing disjoint output slices and immutable encoded weight
   slices; no matrix clone or per-worker prepared activation.
   One worker runs inline. Every worker computes its assigned
   rows independently, then scoped join completes the result.
   Rust's safe borrowing controls disjoint writes. Existing
   SIMD intrinsic and parser trust boundaries remain.
4. Repetitions reuse one prepared activation and each worker
   performs all repeats before the final join. This is a
   fixed-activation batch microbenchmark, not a barrier per
   generated token or a persistent cross-layer worker pool.

Dense five-trit, group-mask and sign-mask modes are supported,
with safe scalar dense fallback for correctness testing.
The plan checks exact input consumption before any worker starts,
including variable-length masks and payloads. Scoped threads
join on error; no barrier deadlock on worker creation failure.
No proof of OS scheduling, Rust compilation, or SIMD instructions.

## Independent proof

Append TernaryParallel.lean to ExecutionGraph.lean so the
previous E2 partition and acyclicity theorems are reused.
Nine theorem reports: four axiom-free (rank, acyclicity,
monotonic byte offsets, bounded partition multiplication) and five
with propext only (row coverage/uniqueness, disjoint bytes,
commuting non-overlapping writes, pointwise exact join conditional
on each row contract). No sorryAx, Quot.sound or Classical.choice.
This models the specialized fork/join schedule, not source-to-ISA
correspondence. Five Rust test functions pass, including 6,208
shape/worker partition enumerations and exact dense/sparse
multi-worker results with uneven rows, partial tiles and malformed
data. SIMD tests are gated by actual hardware features.

## Benchmark

AMD EPYC 9V74 shared Linux x86-64, Rust 1.101.0, -C opt-level=3
-C target-cpu=native. 8192x8192, 64 evaluations of same activation
per process, five randomized interleaved trials per mode/count.
Each process constrained to first N permitted logical CPUs
(0..N-1), not dedicated physical cores; no topology guarantee.
End-to-end launch, input read/validation, preparation, compute,
thread creation/join, output and measurement included.
Peak RSS read at completion from Linux /proc/self/status VmHWM.
80/80 exact independent reference vector comparisons.

| Profile | Kernel | 1 worker ms | 2 workers ms | 4 workers ms | 8 workers ms |
| --- | --- | ---: | ---: | ---: | ---: |
| 33% random zero | dense pack5 | 128.434 | 82.649 | 63.130 | 67.147 |
| 33% random zero | group mask | 184.301 | 116.565 | 102.935 | 133.965 |
| 90% clustered zero | dense pack5 | 172.645 | 85.465 | 95.501 | 68.386 |
| 90% clustered zero | group mask | 111.341 | 64.803 | 52.435 | 59.949 |

| Profile / kernel | 1 worker RSS KiB | 2 | 4 | 8 |
| --- | ---: | ---: | ---: | ---: |
| 33% random / dense | 14,368 | 14,460 | 14,484 | 14,536 |
| 33% random / group | 15,976 | 16,068 | 16,092 | 16,140 |
| 90% cluster / dense | 14,372 | 14,464 | 14,484 | 14,532 |
| 90% cluster / group | 4,300 | 4,392 | 4,416 | 4,464 |

Best dense speedup: 2.525x at eight workers on clustered
input. Best group speedup: 2.123x at four workers on clustered
input. Four-worker sparse 52.435 ms = 81.91 billion logical
weight terms/sec (includes skipped zero terms, NOT hardware
operations/sec). The same clustered profile has 3,117,640
group-mask weight bytes vs 13,426,688 dense pack5. Group
storage unchanged between worker counts. Peak RSS delta
from 1 to 8 workers is 160-168 KiB for measured modes,
not zero and not a hard upper bound (virtual stack reservations,
allocator and OS overhead differ). Speedup saturates/reverses for
some eight-worker modes. Shared CPU time, memory bandwidth,
thread overhead, scheduling and codegen may affect results;
not enough evidence to identify a cause. Do not claim linear
scaling or external BitNet performance. No real model benchmark.

```sh
rustc --edition=2024 -C opt-level=3 --test benchmarks/ternary-sparse.rs -o /tmp/parallel-tests
/tmp/parallel-tests
cat proofs/ExecutionGraph.lean proofs/TernaryParallel.lean > /tmp/parallel.lean
lean /tmp/parallel.lean
python3 benchmarks/ternary-parallel.py
```

Raw TSV: benchmarks/ternary-parallel-linux-x86_64.tsv.
