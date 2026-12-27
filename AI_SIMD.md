# AI3 — SIMD five-trit decoding research

Experimental standalone Rust benchmark only. The production AI1 .nym
kernel and its 1,046-byte ELF remain unchanged. No full model inference,
BitNet comparison, or claim of native instruction verification.

## Mechanism

A packed byte b in 0..242 encodes five digits c in 0..2, corresponding
to weights c-1. AVX2 and AVX-512 VNNI gather the first four digit bytes
from a 1,024-byte shared table; the fifth digit equals
[b>80] + [b>161]. Both accumulate uncorrected unsigned-code times
signed-activation terms and subtract the activation sum once per row.

The AVX-512 VBMI/VNNI path exploits 242-b's five digits being 2-c.
Reflect codes above 122 into 0..121, reducing the lookup domain to
0..122. Each digit needs two 64-byte tables instead of four.
Process 64 packed bytes (320 terms) per tile with register byte
permutations and masked reflection followed by VPDPBUSD. Tail loads
use a lane mask; activation lanes beyond the real group count are zero.
There is no expanded matrix. The experiment prepares both a 16-group
gather layout and 64-group planar activation layout per evaluation;
both are O(columns), and this additional scratch is not zero.
Table constants: 1,024 bytes for gathers and 640 bytes for VBMI.

Raw terms fit [-256,254]. Two-product AVX2 pair bounds [-512,508]
ensure the saturating instruction cannot saturate. Full padded
row accumulation and final activation correction fit signed i32.
Input length and valid bytes are checked before execution. Runtime
feature detection gates intrinsic calls; the standalone native-tuned
benchmark executable is intentionally compiled for the current host,
not for distribution on older CPUs.

## Verification

`proofs/Pack5SIMD.lean` checks nine generic arithmetic statements
(reflection, reconstruction, threshold digit, table word, bounds, etc.)
using the standard Lean axioms permitted by AI1, plus an axiom-free
finite-domain check of all 243 codes. This is an abstract model, not
an instruction correspondence proof. Rust boundary tests exercise
all codes across every position of tiles, 1/15/16/17/31/32/33/63/64/65/1639
groups, and signed activation extremes. SIMD paths use explicitly
scoped unsafe intrinsics in the isolated benchmark; the production
workspace's unsafe-code prohibition remains unchanged.

## Measurement

Same synthetic unpacked reference, packed weights/activation vectors,
three interleaved trials and 16 repetitions per launched process.
All 63 timed launches matched. AMD EPYC 9V74 x86-64, pinned Rust
1.101.0; experimental executable `-C opt-level=3 -C target-cpu=native`.
Time includes process launch, input validation, activation packing,
evaluation and output. Shared host, no external benchmark, no
thread pinning; results vary and do not establish a speed advantage.

| Shape | 2-bit native AVX2 | 5-trit scalar | 5-trit LUT | 5-trit AVX2 | 5-trit VNNI gather | 5-trit VBMI/VNNI |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 × 4,096 | 3.421 ms | 17.807 ms | 29.510 ms | 13.611 ms | 17.775 ms | 7.330 ms |
| 4,096 × 4,096 | 16.223 ms | 86.278 ms | 100.282 ms | 54.668 ms | 54.901 ms | 15.928 ms |
| 8,192 × 8,192 | 99.914 ms | 405.960 ms | 331.484 ms | 188.892 ms | 200.823 ms | 99.963 ms |

Largest shape: 4.06x faster than scalar five-trit decoding in this
run, approximately tied with the native two-bit kernel. 16,777,216
vs 13,426,688 raw weight bytes (19.97% smaller). Not a claim of 20%
lower peak RAM. The previous AI2 two-bit timing was much lower
(56.343 ms), highlighting host variability; do not compare across runs.
The recommended default remains two-bit AVX2 on older CPUs.
The next experiment is cache-aware tiles/multi-row reuse and fair
same-ISA, same-thread comparison against mature ternary kernels.

```sh
rustc --edition=2024 -C opt-level=3 --test benchmarks/ternary-pack5.rs -o /tmp/niyam-pack5-test
/tmp/niyam-pack5-test
lean proofs/Pack5SIMD.lean
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/ternary-pack5-simd.py target/release/niyam
```

Raw data: benchmarks/ternary-pack5-simd-linux-x86_64.tsv.
