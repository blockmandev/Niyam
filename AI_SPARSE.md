# AI5 — Lossless sparse ternary encodings

Standalone Linux x86-64 benchmark, not a production backend or
general model format. The AI1 native executable remains unchanged.
Two encodings preserve the original ternary values; no pruning,
retraining, or approximation takes place.

## Encodings and exact arithmetic

* Group bitmap: a five-trit byte is all-zero weights precisely when
  it is 121. Each tile has 64 five-trit groups (up to 320 weights).
  Store an eight-byte little-endian occupancy mask followed in lane
  order by only the nonzero-group bytes. At evaluation VBMI2 masked
  expand-load restores code 121 in inactive lanes, then AI4's packed
  register lookup and VNNI evaluate the tile. All-zero tiles skip
  SIMD entirely, including their raw-code activation correction.
  Nonempty tiles still evaluate every lane; this is not individual
  zero-weight operation skipping. No whole matrix decompression.
* Sign bitmap: for each 64 real weights store an eight-byte
  occupancy mask, then ceil(nonzero-count/8) packed sign bytes.
  BMI2 PDEP deposits sign bits in occupied lanes, partitioning
  positives from negatives. Two VNNI dot sums and subtraction
  avoid negating signed i8 -128. All-zero tiles skip math.
  This representation is substantially slower on the test CPU.

The group tile uses 8+n bytes for n active groups (including mask).
For a complete tile, it beats 64 bytes dense pack5 if n<56.
For independent zero probability p, the full-tile expected size is
8+64*(1-p^5), ignoring tail padding; savings require p^5>1/8.
For a sign tile size is 8+ceil(n/8) bytes. Its bit cost approaches
1+(1-p) per weight excluding rounding and padding. Density alone
does not determine performance, or even group compression ratio when
zeros are correlated.

Safe slice parsing checks complete input, truncated/trailing bytes,
tail-mask bounds, invalid group codes, forbidden explicit all-zero
groups, and unused sign bits. Shapes are bounded; inactive padded
activation positions are zero. Feature checks gate unsafe SIMD calls
in the standalone benchmark. The executable is host-tuned, not a
portable distribution binary. No proof of instruction semantics.

## Verification

Lean 4.19.0: seven generic theorems use the AI1 standard axioms
(propext and/or Quot.sound), including arbitrary-list round-trip
of group/ternary sign storage, skipping zero terms, positive-minus-
negative arithmetic, and payload bounds. Two closed theorems are
axiom-free, including the exhaustive 243-code uniqueness check.
Three Rust test functions pass, including all 243 group and small
sign patterns, boundary activations, full zero tiles, malformed
data, partial tiles and exact reference comparison. The Lean model
does not certify the actual decoder instructions or parser.

## Benchmarks

AMD EPYC 9V74 shared host, pinned CPU 0, Rust 1.101.0, compile
-C opt-level=3 -C target-cpu=native. Same synthetic matrix/activation
and independent unpacked dot reference for each input profile.
Five randomized-order launches per mode and profile, 16 repetitions
per launch, 4096x4096. 120/120 output vectors match. End-to-end
process timings include read, validation, activation prep, execution
and output. Recorded raw results: benchmarks/ternary-sparse-linux-x86_64.tsv.

| Zero target | 2-bit AVX2 ms | AI4 dense pack5 ms | Group mask ms | Group bytes | Sign mask ms | Sign bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 33% random | 11.024 | 12.851 | 13.900 | 3,770,355 | 86.977 | 3,617,737 |
| 50% random | 12.126 | 14.716 | 12.813 | 3,677,304 | 87.702 | 3,260,325 |
| 70% random | 10.236 | 18.582 | 16.831 | 3,217,483 | 95.496 | 2,842,227 |
| 90% random | 17.772 | 17.782 | 16.261 | 1,800,603 | 133.060 | 2,408,226 |
| 99% random | 12.075 | 12.562 | 8.266 | 590,361 | 51.306 | 2,221,568 |
| 90% clustered | 9.751 | 12.966 | 7.631 | 781,587 | 13.610 | 2,307,392 |

Raw 2-bit weights: 4,194,304 bytes; dense pack5: 3,358,720 bytes.
The clustered generator chooses entire 64-weight source blocks to
zero (not perfectly aligned with 320-weight group tiles).
At 99% random zeros, group mask cuts raw 2-bit weight storage by
85.92% (82.42% vs dense pack5), with 1.46x measured speedup vs native
2-bit. At 90% clustered zeros, 81.37% smaller than 2-bit and 1.28x
measured speedup. At 33/50% random zeros group storage is larger
than dense pack5, and at 70% it is slower than native 2-bit.
Choose formats by actual encoded size and measured target hardware
speed, not a universal sparsity threshold. Shared-host variability
and synthetic inputs limit conclusions. No real model sparsity,
peak RSS, external BitNet, quality or full-token performance measured.

```sh
rustc --edition=2024 -C opt-level=3 --test benchmarks/ternary-sparse.rs -o /tmp/sparse-tests
/tmp/sparse-tests
lean proofs/SparseTernary.lean
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/ternary-sparse.py target/release/niyam
```
