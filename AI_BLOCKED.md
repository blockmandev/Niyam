# AI4 — Packed register lookup and cache-aware row blocks

Standalone benchmark research on the AI1–AI3 foundation. No production
ELF change, full AI inference, or external BitNet comparison.

## Mathematics

1. Factor byte b = lo + 9*hi. The two low trits have 9 possibilities,
   and the three high trits have 27. Their dot products add exactly.
   The activation-specific LUT shrinks from 243 i16 values to 36,
   a reduction of 85.19% (796,554 to 118,008 bytes at 8,192 columns).
   The two indexed reads and split arithmetic are slower than the
   full LUT in the measurements below.
2. Pack the first four trits into one byte in base 4, P(b).
   Reflection is P(242-b)=170-P(b), because 170=0xaa is four
   digits of 2. There is no borrow across base-4 digits. One folded
   128-byte register table replaces AI3's five 128-byte tables
   (80% reduction in register-lookup constant bytes). Four digits
   are obtained by shifts/masks; the fifth is the sum of two threshold
   indicators [b>80]+[b>161]. VPDPBUSD computes unsigned codes
   times signed activations; subtract activation sum at row end.
3. Process groups of one, two, or four rows with shared activation
   tiles and independent vector accumulators. Tail rows use the
   one-row variant; partial 64-group tiles use a masked byte load.
   This is single-threaded, not a multicore benchmark.
4. The packed paths prepare only the planar activation layout,
   omitting the 16-group gather preparation. At 8,192 columns
   this changes SIMD activation preparation payload from 21,376
   to 8,320 bytes (excludes Vec metadata, input and common i16
   activation groups). No expansion of the whole weight matrix.

## Tests and proof scope

Nine generic mathematical theorems in Pack5Blocked.lean use pinned
Lean standard axioms as in AI3; the closed all-243-code check is
axiom-free. They model the split, reflection, packed extraction,
cross-byte shift/mask, row partition, and range bounds. Three Rust
test functions pass locally (all 243 codes at SIMD lane positions,
groups 1 through 1639 at boundaries, activation values -128 and
127, and row tails of sizes 1..9). Unsafe intrinsic code remains
isolated to the benchmark and its semantics are not formally
verified at the ISA level. CI checks the new model and tests.

## Benchmark

Same independent unpacked reference; same activation and weights.
AMD EPYC 9V74 shared Linux x86-64 host, Rust 1.101.0; experimental
executable compiled -C opt-level=3 -C target-cpu=native. 5 randomized
interleaved process launches per shape per mode, 16 evaluations in
each. Launch, input validation, activation preparation, evaluation
and output included. Final run pinned to one allowed CPU (0),
not an isolated physical core. All 105 launches matched exactly.

| Shape | 2-bit AVX2 | AI2 full LUT | split LUT | AI3 VBMI | packed1 | packed2 | packed4 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 × 4,096 | 2.650 | 15.592 | 23.821 | 3.388 | 3.878 | 3.782 | 4.072 |
| 4,096 × 4,096 | 11.002 | 90.718 | 116.217 | 10.936 | 11.191 | 11.310 | 8.566 |
| 8,192 × 8,192 | 44.058 | 251.248 | 427.937 | 61.633 | 37.560 | 70.988 | 54.270 |

All times milliseconds. Best AI4 packed choice yields 1.28x and
1.17x speedup vs 2-bit native on middle and largest shapes in this
run. Largest packed1 vs same-run AI3 = 1.64x, 28.587 billion terms/s.
Largest raw weight bytes 13,426,688 vs 16,777,216 (19.97% saving).
No peak RSS measurement or end-to-end model speed claim.

The exploratory unpinned run also matched 105 launches, but largest
packed1 (60.412 ms) was slower than 2-bit AVX2 (51.025 ms). A shared
host and different ISA implementations do not establish a consistent
performance advantage. Four-row blocking is not always fastest.
Keep all modes experimental; use calibrated CPU/shape selection later.

Raw pinned and exploratory data are checked in under benchmarks/.
Use identical model/format/quality and hardware in future external
comparison. Next: zero-density lossless compression and workload
adaptive execution.

```sh
rustc --edition=2024 -C opt-level=3 --test benchmarks/ternary-pack5.rs -o /tmp/pack5-tests
/tmp/pack5-tests
lean proofs/Pack5Blocked.lean
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/ternary-pack5-blocked.py target/release/niyam
# optional unpinned trial: NIYAM_PIN=0
```
