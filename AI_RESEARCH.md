# AI2 research — five-trit packing and CPU kernel competitiveness

This is a standalone original benchmark experiment, not a new
production backend or a claim of outperforming BitNet/llama.cpp.
AI1 remains the 2-bit SIMD baseline.

## Representation and algorithm

Five ternary weights (codes 0,1,2 corresponding to -1,0,+1) fit
in a byte because 3^5=243. Store b=sum(c_i*3^i, i=0..4).
Codes 243..255 reject. Rows are padded with zero weights (code 1)
in the final partial group and activations padded with zero.
Raw storage is ceil(columns/5)*rows bytes, approaching 1.6 bits per
weight versus 2 bits. For 2 billion weights the ideal packed payload
is 400 MB versus 500 MB; actual model overhead is excluded.

The two five-trit prototypes are deliberately safe Rust:
* Decode: repeated base-3 remainder/quotient, exact i32 accumulation.
* LUT: for each five-activation group, build the 243 possible exact
  int16 dot products by an additive recurrence, then perform one
  lookup per packed byte. Rebuild the table each evaluation, even
  when repeat activations happen to match.

The LUT has 486 bytes per activation group, or 796,554 bytes at
8,192 columns. This can cost cache bandwidth and outweigh the
weight-memory reduction. Neither five-trit code path is a hand-tuned
SIMD kernel. The original Niyam two-bit AVX2 path is already
hand-tuned; comparison therefore measures current implementations,
not a fundamental format speed limit.

## Reproducible results

Local AMD EPYC 9V74 Linux x86-64, pinned Rust 1.101.0, single-thread
each, 16 repeated evaluations per launch; median of three trials.
Exact same synthetic weights/activations and entire expected output
vectors (independently computed from unpacked weights during input
generation). All 36 timed launches matched. Time includes launch,
data read, validation, computation and output. Shared execution host
can vary; Rust benchmark compiled with -C opt-level=3
-C target-cpu=native. Existing CLI reference uses its normal release
flags. No external framework or full-model measurement.

| Shape | 2-bit weight bytes | 5-trit weight bytes | 2-bit native AVX2 (ms) | 2-bit safe Rust (ms) | 5-trit decode (ms) | 5-trit LUT (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 × 4,096 | 1,048,576 | 839,680 | 4.047 | 36.564 | 27.906 | 32.901 |
| 4,096 × 4,096 | 4,194,304 | 3,358,720 | 13.966 | 138.131 | 71.895 | 73.905 |
| 8,192 × 8,192 | 16,777,216 | 13,426,688 | 56.343 | 442.139 | 265.125 | 315.265 |

At the largest shape the five-trit encoding reduces weight storage
by approximately 19.97%; direct decode is 1.67x faster than the
current safe packed Rust reference, but 4.71x slower than the
optimized two-bit native path. The full LUT is slower than direct
decode in these trials. Do not switch the default on this evidence.

```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/ternary-pack5.py target/release/niyam
```
Raw measurements: benchmarks/ternary-pack5-linux-x86_64.tsv.

## Research landscape and competitive gates

Five-trit packing itself is established. llama.cpp TQ1_0/PTQ1_0
use base-3 encoding and scales: https://github.com/ggml-org/llama.cpp/blob/master/tools/quantize/README.md
. Original BitNet paper describes optimized low-bit GEMM/GEMV with
ternary LUT and scaled int2: https://arxiv.org/abs/2502.11880.
T-MAC explores LUT-based mixed-precision CPU kernels:
https://arxiv.org/abs/2407.00088. Recent BITCOS research explores
zero-density-sensitive encoding and SIMD unpacking below conventional
1.6-bit packing, and reports improvements on measured hardware:
https://arxiv.org/abs/2609.16338.

Priority experiments:
1. Same-weight SIMD base-3 decode on AVX2/AVX-512 and VNNI,
   including sign-coded lane arithmetic, exact tail handling and
   no unnecessary unpacked matrix. Compare both hot/cold working sets.
2. Factor 243-entry LUT into small 9/27-entry tables, exploit
   sign symmetry and cache-aware tiles; measure table build cost.
3. Zero-density-sensitive lossless encoding and efficient skips,
   benchmark densities from actual model weights, not uniform-only.
4. Verified worker partitions, memory bounds, multicore scaling,
   topology and memory bandwidth; reuse E4 scheduler.
5. External same-hardware BitNet/llama.cpp comparison with identical
   model, tokenizer, prompt, context length, quantization/scale,
   threads/pinning and implementation versions. Compare prefill
   and decode separately, logits/tokens/accuracy, peak RAM,
   throughput and energy. Include warmup, multiple repeated trials
   and raw data. No superiority claims before this comparison.

Theory: if a single-token decode is strictly weight-bandwidth-bound,
80 GB/s divided by 4 GB gives roughly 20 tokens/s before compute,
cache, attention and runtime overheads; no theoretical guarantee
of a speedup on different workloads. Reduce compute and bytes both.
