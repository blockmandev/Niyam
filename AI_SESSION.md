# AI8 — reusable ternary execution sessions (experimental)

AI8 extends the standalone AI5–AI7 benchmark, not the strict language,
compact ELF backend or complete transformer runtime. It accepts up to
128 changing signed-i8 activation vectors for a single immutable matrix.

## Execution model

- Validate matrix encoding and compute row/byte intervals once per
  session. No per-token matrix validation or weight clone.
- Spawn up to eight scoped workers once (bounded by OS-reported
  parallelism). Each borrows one immutable weight shard and owns a
  recyclable output buffer. Each token prepares its activation once,
  shares it by Arc, transfers the output buffers to workers through
  capacity-one channels, and joins all replies in row order before
  emitting the vector. For one worker, run inline without channels.
- Coordinator holds one output vector and workers collectively hold
  one vector; the benchmark input contains the bounded activation
  batch, not an indefinitely streaming input. Activation preparation
  allocates each token; no reusable cross-layer pool or KV cache yet.
  Scoped threads join after dropping channels, including sink errors.
  This is safe Rust orchestration around the existing isolated
  hardware-specific SIMD trust boundary. Worker panic may fail the
  process; neither OS scheduling nor Rust-to-ISA is proved.
- Optional auto selection uses the AI7 feature/cap eligibility and
  median-score rule, but measures full matrix size with up to three
  changing activation vectors, up to 28 candidate plans and three
  trials. Every candidate's full calibration vector must match the
  scalar reference; any mismatch fails. The selected plan is reused
  for the whole session. The sparse representation is encoded at most
  once, including calibration, and the unselected representation is
  released before execution. Both may coexist during calibration.
  Cap limits final encoded weights, not total RSS. No on-disk tuning
  cache, no calibration latency bound and no speed guarantee.
- Fixed mode bypasses tuning. The old per-token fork/join baseline
  validates and prepares the matrix on each token. Comparisons use
  identical weights, activations and kernel; they measure avoiding
  repeated validation/worker startup, not new SIMD arithmetic.

## Mathematical checks

Eight abstract Lean theorems in TernarySession.lean establish initial
coordinator validity, dispatch/join/emit preservation, trace
preservation, at most one in-flight token, completed join before
dispatch, next-token emission, and emission monotonicity for steps
and traces. Seven are axiom-free; the subtraction-bound theorem uses
only propext. AI6 row-partition and AI7 selection proofs remain
unchanged. This is an abstract protocol model, not a correspondence
proof of the Rust channels, process behavior or physical CPU.

## Measured results

Pinned Rust 1.101.0, generic x86-64 optimized harness, shared AMD EPYC
9V74 VM with eight permitted logical CPUs, 4096×4096, 64 changing
activation vectors, three interleaved trials. Each of 57 timed launches
(3,648 full output vectors, 14,942,208 i32 values) matched the safe
scalar oracle; its first vector was also compared against the older
independently generated unpacked reference. Two oracle runs are not
counted as timed launches. Unit tests additionally compare all
supported kernel modes against independently unpacked rows with
uneven dimensions, multiple activations, invalid input and sink errors.
12/12 combined kernel tests passed.

| Profile / kernel / workers | Replan every token, median wall ms | Reusable session, median wall ms | Speedup |
| --- | ---: | ---: | ---: |
| Random / packed2 / 1 | 110.862 | 33.799 | 3.28× |
| Random / packed2 / 8 | 219.140 | 31.310 | 7.00× |
| Cluster / groups / 1 | 98.441 | 19.218 | 5.12× |
| Cluster / groups / 8 | 119.201 | 26.840 | 4.44× |
| Cluster / packed2 / 8 | 186.200 | 30.894 | 6.03× |

The best measured fixed cluster session used one worker and 781,587
weight bytes (76.73% below dense pack5). Median RSS was 2,228 KiB
for both one-worker group baseline and reusable session; dense
eight-worker random baseline and reusable session both measured
4,788 KiB median. These are process observations, not zero-memory
proofs or universal limits.

| Auto profile | Cold wall median ms | Calibration median ms | Execution median ms | RSS median KiB |
| --- | ---: | ---: | ---: | ---: |
| Random | 511.753 | 480.039 | 25.100 | 8,628 |
| Cluster | 411.624 | 378.474 | 22.497 | 5,808 |
| Cluster, 781,587-byte cap | 127.195 | 90.224 | 25.508 | 5,940 |

The auto choices varied between runs; it did not beat the best fixed
cold session. The full-matrix tuner is not enabled by default.
Transient dense/sparse coexistence and input/output buffering affect
RSS; calibration overhead must be amortized over much longer
sessions to justify the tuner. User-visible benchmark time includes
process startup, input via pipe and output; kernel time includes
validation and per-token output writes. No actual BitNet/llama.cpp
comparison, model quality, tokens/s or transformer inference claim.

Raw evidence: [ternary-session-linux-x86_64.tsv](benchmarks/ternary-session-linux-x86_64.tsv).

## Reproduce

```sh
rustc --edition=2024 -C opt-level=3 -D warnings --test benchmarks/ternary-sparse.rs -o /tmp/niyam-session-tests
/tmp/niyam-session-tests
lean proofs/TernarySession.lean
python3 benchmarks/ternary-session.py
```

CLI: `stream-packed2 ROWS COLS TOKENS WORKERS` or
`stream-fixed-packed2` (per-token baseline), `stream-groups`,
`stream-scalar`, `stream-auto ROWS COLS TOKENS WORKERS CAP`.
Input: exactly TOKENS×COLS activation bytes, followed by matrix
payload in mode-specific encoding (pack5 for auto and dense).
Output: TOKENS×ROWS little-endian i32 values, token-major.
The bounded benchmark still buffers the input; partial output is
possible on I/O failure, which returns nonzero.
