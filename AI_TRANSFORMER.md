# AI9 — functional synthetic ternary decoder block (research)

This is the first end-to-end *single transformer block* research
harness, not a trained model, tokenizer, .nym compiler feature,
BitNet-compatible checkpoint loader, or production inference runtime.
The previous native/strict compiler paths are unchanged.

## Definition

A four-head causal pre-normalized decoder block with model dimension
d (8..1024, divisible by eight), FFN width 2d, and append-only context
capacity 1..256. Deterministic synthetic ternary weights have
10d² entries, chosen with a seeded fixture generator. This is not
a checkpoint and outputs hidden-state vectors, not tokens or logits.

1. RMSNorm (epsilon 1e-5, unit gain).
2. Fused Q/K/V pack5 matrix projection, symmetric dynamic activation
   quantization to [-127,127], exact signed i32 dot products, synthetic
   weight scale 1/sqrt(input width). Nonzero activation scale is clamped
   to at least the smallest positive normal f32 to avoid zero scale
   on tiny inputs. No expanded weight matrix in the optimized engine.
3. Rotary position embeddings (base 10000, adjacent pairs, table
   prepared once), append K and V at the current position, four-head
   scaled dot-product attention over the initialized prefix only,
   max-subtracted softmax, output projection and residual.
4. RMSNorm, fused gate/up projection, SiLU(gate) times up (SwiGLU),
   down projection and residual.

The scalar and feature-gated AVX2/VNNI/VBMI/packed row kernels share
exact integer accumulation. Floating-point arithmetic, exp, sqrt,
quantization rounding and platform behavior remain trusted; results
are not claimed mathematically exact real numbers or platform-invariant.
The automatic mode selects packed2 if supported, then VNNI, AVX2 or
scalar. This is feature dispatch, not AI7/AI8 timing calibration.
Single-core here; no cross-layer worker pool. No new unsafe code
outside the existing separately trusted SIMD module.

## Resource design

The model, KV cache, rotary table, activation layouts and working
vectors allocate before stepping. Existing SIMD preparation gains a
refresh path that reuses reserved tile/planar buffers; the constructor
retains capacity for the maximum projection shape (2d input, 4d
output). The block step reuses fixed vectors and never grows cache
or allocates a new vector in its own code; tests assert capacities
remain unchanged. This is a source-level resource property and tests,
not an allocator-level memory proof. Input and output adapter buffers
and process/library overhead are not counted in the vector payloads.

Cache capacity is 8 × context × d bytes (two f32 planes). Full cache
rejects further inputs before touching the state. A valid input must
have exactly d finite f32 components with absolute value at most 1e6.
The current slot is written before attention; position advances only
after a finite result. On an error no new slot is logically committed.
Future positions are never read. No sliding window, eviction,
quantized KV cache or persisted checkpoint format yet.

## Mathematical verification

Seven Lean theorems in TernaryTransformer.lean cover append end
bounds, prior token offsets, current index bounds, prefix preservation,
current slot reads, equality of abstract folds over equal visible
prefixes, and the 2,097,152-byte maximum logical KV payload. Five
are axiom-free, two use propext only; no admitted theorem or
additional axiom. Abstract Nat/Int offset and prefix laws do not
prove Rust/source/ISA correspondence, memory allocation, or
floating-point attention and softmax.

## Reproducible local measurements

Pinned Rust 1.101.0, Lean 4.19.0, Linux x86-64 AMD EPYC 9V74 VM,
one allowed logical CPU, generic optimized Rust executable, five
interleaved runs per shape/mode. Auto selected packed2 (VBMI/VNNI).
Each measured launch processed changing synthetic input vectors.
For d=64/128 the oracle is a separate unpacked implementation
recomputing all prior K/V from scratch; for d=512/1024 the full
packed scalar block is the oracle. This checks agreement on these
inputs, not accuracy against a trained model.

40/40 timed processes, 3,040/3,040 hidden-state output vectors,
2,017,280 f32 values with maximum observed absolute error **0** on
this host (tolerance 1e-5). 480 vectors compared to the independent
unpacked prefix oracle, 2,560 to packed scalar. Four transformer
unit tests pass (all supported SIMD modes, independent prefix
reference, capacity invariance, context exhaustion, malformed
inputs, finite extreme values and causal prefix behavior).
12/12 sparse/session and 3/3 pack5 regression tests passed.
56/56 standard workspace tests, formatting and Clippy passed.

| d | Context | Scalar execution median ms | SIMD execution median ms | Speedup | Scalar cold wall median ms | SIMD cold wall median ms |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 16 | 0.850 | 0.212 | 4.01× | 3.337 | 5.779 |
| 128 | 32 | 6.239 | 0.850 | 7.34× | 9.599 | 4.275 |
| 512 | 128 | 344.257 | 34.875 | 9.87× | 351.605 | 43.661 |
| 1024 | 128 | 1232.670 | 81.358 | 15.15× | 1260.493 | 105.603 |

Execution timing includes input generation, full block steps, FP
attention and output serialization, after constructor; cold wall
includes process startup and synthetic model construction. Small
cold launches are noisy and auto did not beat scalar at d=64.
These are single-block speeds, **not model tokens/s**, and not
comparisons to a trained BitNet/llama.cpp model.

| d / context | Pack5 weight bytes | KV payload bytes | Auto scratch/rotary capacity bytes | Auto median peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| 64 / 16 | 8,320 | 8,192 | 6,020 | 1,348 |
| 128 / 32 | 33,280 | 32,768 | 13,768 | 1,428 |
| 512 / 128 | 526,848 | 524,288 | 104,194 | 2,496 |
| 1024 / 128 | 2,099,200 | 1,048,576 | 207,556 | 4,652 |

The largest fixture contains 10,485,760 ternary weights, 19.92%
fewer raw weight bytes than ideal two-bit packing of the same
entries (2,621,440 bytes); current float KV is independent of
weight packing. Largest auto block median 0.636 ms/step for 128
steps and 4.54 MiB observed peak RSS. Vector capacity sum for weight,
KV, scratch and rotary is 3.20 MiB. The stripped benchmark executable
is 421,664 bytes (Rust std, synthetic generator, reference, SIMD
dispatch and block code; no model file embedded). It is not a
tiny directly emitted Niyam executable.

Raw evidence:
[ternary-transformer-linux-x86_64.tsv](benchmarks/ternary-transformer-linux-x86_64.tsv).

## Reproduce

```sh
rustc --edition=2024 -C opt-level=3 -D warnings --test benchmarks/ternary-transformer.rs -o /tmp/niyam-ai9-tests
/tmp/niyam-ai9-tests
lean proofs/TernaryTransformer.lean
python3 benchmarks/ternary-transformer.py
rustc --edition=2024 -C opt-level=3 -C strip=symbols benchmarks/ternary-transformer.rs -o /tmp/niyam-transformer
/tmp/niyam-transformer auto 1024 128 > /tmp/hidden.bin
```

CLI generates synthetic inputs internally. Output is context × d
little-endian f32 hidden values; stderr reports kernel, reserved byte
counts, execution time and process peak RSS. Next: real checkpoint
format, multi-layer runtime, embeddings/logits and tokenizer,
model-specific scaling, quantized KV cache and an equivalent-model
external benchmark.
