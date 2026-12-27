# AI7 — bounded hardware-aware kernel selection (research)

The existing specialized AI6 row fork/join scheduler now supports the
six AI3/AI4 dense kernels as well as scalar and AI5 sparse group/sign
kernels. AI7 experimentally selects among the six hardware-supported
dense kernels and group masking (sign masking remains a manually
selectable AI6 mode). Scalar is the safe fallback when no dense SIMD
kernel is available. This is an x86-64 standalone Rust benchmark, not
a change to strict Niyam, a self-hosted compiler, or a model runtime.

## What is bounded

- CPU feature detection precedes dispatch; the OS-reported available
  parallelism limits the requested worker budget (maximum eight).
  Candidate worker counts are powers of two: 1, 2, 4, 8.
- Validate shape, repetitions, input length and every pack5 code.
  Scan all rows to compute exact group-mask payload bytes.
- Sample at most 256 evenly spaced rows, with at most 28 candidates,
  three timing trials, and at most eight repetitions per trial.
  Candidate results must equal an independent safe scalar dot product
  on the sample; reject the entire run on a mismatch.
- Choose the lowest median measured time among eligible candidates,
  breaking ties by fewer workers, smaller payload and mode name.
  Fail if no plan fits. Zero cap means no encoded-weight cap.
- Execute the chosen plan on the full matrix. Dense input is used in
  place; sparse conversion allocates a temporary second representation,
  then drops the dense input before computing. The cap is on final
  encoded weights only, not process RSS, temporary buffers, or stack.
  No astronomical/quantum search, persistent tuning cache, or elapsed
  time guarantee is claimed.

The output vector is exact integer arithmetic; which execution plan
wins can vary with hardware, OS load, and timing noise. Sampling does
not prove that the winner is fastest on the full matrix or that unseen
rows are correct. Existing kernel and SIMD trust boundaries remain.
The seven abstract Lean theorems cover the two-way selection rule,
eligibility of the recursive winner, rejection when no eligible
candidate exists, and minimum score among eligible candidates.
One axiom-free theorem, four propext-only, two propext/Quot.sound;
no admitted theorems. The abstract proof does not verify the Rust
implementation, feature detector, clock, parallel scheduler or ISA.

## Reproducible local evidence

Run with pinned Rust 1.101.0 and Lean 4.19.0:

```sh
rustc --edition=2024 -C opt-level=3 --test benchmarks/ternary-sparse.rs -o /tmp/niyam-ai7-tests
/tmp/niyam-ai7-tests
lean proofs/TernaryTune.lean
python3 benchmarks/ternary-tune.py
```

Generic x86-64 binary (no target-cpu=native), AMD EPYC 9V74 VM, up to
eight allowed logical CPUs, 4,096 × 4,096 synthetic ternary weights,
32 matvec repetitions, three randomized-order trials per case.
All **93/93** process outputs matched an independently generated
unpacked reference. The 9/9 combined kernel unit tests passed,
including four new tuner tests. Raw launch data:
[ternary-tune-linux-x86_64.tsv](benchmarks/ternary-tune-linux-x86_64.tsv).

| Profile | Auto selected (3/3) | Weight bytes | Auto cold launch median | Calibration median | Selected execution median | Best fixed cold launch median |
|---|---|---:|---:|---:|---:|---:|
| Random, 33% target zero | packed2, 1 worker | 3,358,720 | 174.690 ms | 152.511 ms | 16.243 ms | 17.535 ms (packed2, 8 workers) |
| Clustered, 90% target zero | groups, 1 worker | 781,587 | 213.080 ms | 165.628 ms | 13.627 ms | 12.789 ms (groups, 8 workers) |
| Clustered, cap 781,587 bytes | groups, 1 worker | 781,587 | 74.014 ms | 19.700 ms | 14.671 ms | 12.789 ms (groups, 8 workers, pre-encoded) |

Clustered group weights are 76.73% smaller than pack5 for this
synthetic input. Median conversion was 20.672 ms uncapped and
17.509 ms capped. Fixed runs start with the selected representation
already encoded, while auto runs include conversion; end-to-end
numbers include process startup and input I/O. Execution-only timing
is not directly comparable to the fixed cold-launch total.

**Performance gate not met:** auto correctly selects an encoding
but chooses one worker on every sample, while eight workers are
fastest in the full-size fixed trials. The cold tuner is slower than
the best fixed kernel. Small samples and repeated thread startup bias
the score. Do not enable it by default; next tune using a reusable
worker pool, representative full working-set measurements, and
one-time per-shape calibration reused over tokens. Rebenchmark before
claiming speedups. No real model, BitNet, llama.cpp, GPU comparison,
or end-to-end AI inference has been measured by AI7.

## Manual invocation

```sh
rustc --edition=2024 -C opt-level=3 benchmarks/ternary-sparse.rs -o /tmp/niyam-tune
mkdir -p /tmp/niyam-ai7-data
/tmp/niyam-tune make 4096 4096 90 cluster /tmp/niyam-ai7-data
/tmp/niyam-tune tune 4096 4096 32 auto 0 < /tmp/niyam-ai7-data/pack5.bin > /tmp/niyam-ai7-data/output.bin
cmp /tmp/niyam-ai7-data/output.bin /tmp/niyam-ai7-data/expected.bin
```

Stderr reports chosen mode, worker count, packed bytes, calibration,
conversion and actual execution time. Stdout remains raw i32 output.
