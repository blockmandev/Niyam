# AI1 — experimental native ternary matrix-vector kernel

AI1 is a separate research profile. It does not replace the strict
numeric/native proof profiles or implement a complete AI inference engine.

```nym
kernel ternary_matvec 4096 4096 1 auto
```

This dedicated .nym kernel declaration specifies rows, columns,
repetitions and dispatch mode (scalar, avx2, auto), in that order.
Rows: 1..8192; columns: 128..8192 and a multiple of 128; repetitions:
1..128. This is not a general tensor type or ordinary scalar .nym
syntax. It accepts no untrusted code, arbitrary pointers or FFI.

```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean target/release/niyam ai-build examples/ternary_matvec.nym 2048
NIYAM_LEAN=/path/to/lean target/release/niyam ai-verify <bundle> 2048
<bundle>/program < input.bin > output.bin
target/release/niyam ai-reference examples/ternary_matvec.nym < input.bin > reference.bin
cmp output.bin reference.bin
```

## Binary format and mathematics

Input is exactly columns signed i8 activation bytes (all values,
including -128, allowed), then rows*columns/4 packed unsigned bytes.
Weights are ternary: code 0=-1, 1=0, 2=+1, 3=invalid.
For each row, group 128 columns into a tile. Tile byte j (0..31)
stores codes for columns j, 32+j, 64+j and 96+j, starting in bits
0..1, then bits 2..3, 4..5 and 6..7. Tiles and rows are contiguous.
Output is exactly rows little-endian signed i32 dot products.

Each term is (c-1)*x. The SIMD path computes unsigned-code times
signed-activation pairs using VPMADDUBSW then subtracts the activation
pair sum, avoiding the signed-i8 negation overflow at -128. The
uncorrected pair is in [-512,508]; the corrected pair is in
[-256,256]. All pairs, lanes, partial reductions and full rows fit
the chosen i16/i32 widths. The row's absolute bound is cols*128,
at most 1,048,576. Integer addition permits exact regrouping;
no floating point rounding or saturation is used.

AVX2 operates on a 32-byte packed tile per step, consuming 128
activation terms. Automatic dispatch checks CPUID, OSXSAVE and XCR0
before accessing YMM registers; explicit AVX2 rejects unsupported
hardware. Scalar fallback uses the same packed representation. This
is a hand-authored backend template, not automatic discovery of the
optimal kernel for every CPU. The authoring assembly and corresponding
hex bytes are in crates/niyam-cli/src/ai; CI checks identical assembly
output. At Niyam build time the Rust emitter patches nine bounded
u32 metadata fields and writes a direct ELF image. No assembler,
linker, libc, runtime dependency or model is embedded in the executable.

The Linux program uses a single anonymous bounded mapping of
columns + rows*columns/4 + rows*4 bytes. It reads the complete
input, verifies EOF and every packed code, evaluates repeatedly
if requested, writes the complete vector and unmaps on success.
Error exits reclaim the mapping via the OS. No expanded matrix or
allocator; model/input/output storage still grows with problem size.
All weights use two bits, not entropy-packed 1.58 bits per weight.
The theoretical ternary information limit is log2(3) ≈ 1.585 bits;
real model sizes additionally include scales, embeddings and metadata.

## Verification boundary

Eight generic Lean `4.19.0` theorems in `proofs/TernaryKernel.lean`
(`namespace NiyamTernary`) cover admitted contribution bounds, row bounds,
ordered append/reduction, pre-correction pair bounds, the correction identity,
corrected pair bounds, i32 result safety, and tile index bounds:

- `[propext]` only (1): `NiyamTernary.dot_append`.
- `[propext, Quot.sound]` (2): `NiyamTernary.pair_correction`, `NiyamTernary.tiled_column`.
- `[propext, Classical.choice, Quot.sound]` (5): `NiyamTernary.contribution_bound`,
  `NiyamTernary.dot_bound`, `NiyamTernary.pair_safe`,
  `NiyamTernary.corrected_pair_bound`, `NiyamTernary.row_word_safe`.

The generated concrete shape-and-layout certificate
`NiyamGenerated.program_ok` (emitted by `crates/niyam-proof/src/ternary.rs`) is
**axiom-free**. `validate_lean_output_policy` pins all 9 exact `#print axioms`
report lines (1 axiom-free + 8 `NiyamTernary.*` lines) and rejects `sorry`,
`sorryAx`, and any unlisted axiom unconditionally; strict compiler profiles'
axiom-free policy is unchanged.

### Execution-layer split and `r10` role

AI1 serves as the packed-kernel baseline for the internally selected `r10`
**experimental synthetic ternary inference** workload (paired with the
`AI_MODEL.md` `NYMMDL01` synthetic checkpoint baseline and indexed
`benchmarks/ternary-session.rs` `stream-*`/`stream-fixed-*` modes via
`benchmarks/ternary-sparse.rs` `main`).

- **Not compiler-generated scalar Niyam code:** `crates/niyam-cli/src/ai.rs`
  patches 9 bounded `u32` metadata fields into the hand-authored x86-64
  template (`crates/niyam-cli/src/ai/ternary.S` / `ternary.hex`); it is not
  lowered from ordinary `.nym` scalar IR.
- **Standalone Rust host wrappers:** The `AI2`–`AI10+` benchmarks
  (`benchmarks/ternary-sparse.rs`, `benchmarks/ternary-session.rs`,
  `benchmarks/ternary-parallel.rs`, `benchmarks/ternary-tune.rs`,
  `benchmarks/pack5-simd.rs`, `benchmarks/ternary-transformer.rs`) are
  separate Rust host harnesses outside the Cargo workspace. Do not report
  their throughput as compiler-generated Niyam speed.
- **Non-claims:** AI1 is not production trained-model serving, GGUF/safetensors
  compatibility, BitNet/llama.cpp parity, full machine-code verification, or
  natural-language quality evidence.

### Trusted computing base and negative fail-closed rejections

The following remain explicitly in the **TCB**:
- Host Rust wrappers and standalone SIMD/AVX2/VNNI/VBMI intrinsics
  (`benchmarks/pack5-simd.rs`, `benchmarks/ternary-parallel.rs`,
  `benchmarks/ternary-sparse.rs`).
- Hand-authored x86-64 template instruction semantics, CPUID/OSXSAVE/XCR0
  checks, AVX2/ISA semantics, `mmap`/`munmap`/syscall ABI, and OS loader.
- Allocator and OS thread scheduling (for multi-worker `r10` session modes),
  source parsing, metadata patching, emitter, `rustc`/linker, and Lean kernel.
- For `AI9`/`AI10` layers built alongside AI1: `f32` rounding, INT8 KV
  quantization error, and unauthenticated checkpoint provenance.

**Negative fail-closed rejection requirements:** reject malformed
`kernel ternary_matvec` syntax (`E_AI_SYNTAX`), invalid dispatch modes
(`E_AI_MODE`), out-of-range shapes/alignment/repeats (`E_AI_SHAPE`), invalid
2-bit weight code `3` (or out-of-range 5-trit codes `243..255` and nonzero
final-trit padding in pack5/session modes), truncated or trailing stdin bytes,
forged AI kernel bundle/proof hashes or mutated ELF images even when manifest
digests are recomputed, missing or unpinned `NIYAM_LEAN`, and any `sorryAx` or
unlisted axiom in Lean checker output.

Exact regenerated ELF and source-bound proof must match, even if someone
changes the binary and refreshes its manifest hash. External authorship still
requires a signature/trusted source.

## Measurements and next milestones

See BENCHMARKS.md and benchmarks/ternary-matvec.py for reproducible
synthetic single-core, same-input comparisons against the safe Rust
reference. The 1,046-byte file contains both scalar and AVX2 paths,
does not include the model or certificate. No claim about model
accuracy, complete tokens/second or BitNet/llama.cpp speed is made.

Per owner decision, `m1` (`M1`, `M2`, `M8`) and `m2` (`r7`, `r9`) remain marked
done while managed Linux x86-64 native ELF execution (`r7` `M6`–`M7`) and
pinned Linux P1 hardware telemetry (`>= 15` samples, `r9` `E1`–`E6`) remain
tracked prerequisites before final `r10` gate closeout and `M3`–`M5`. See
[docs/ROADMAP.md](docs/ROADMAP.md), [docs/VERIFICATION.md](docs/VERIFICATION.md),
and [docs/SECURITY.md](docs/SECURITY.md).

AI2–AI10 research notes live in `AI_RESEARCH.md`, `AI_SIMD.md`,
`AI_BLOCKED.md`, `AI_SPARSE.md`, `AI_PARALLEL.md`, `AI_TUNING.md`,
`AI_SESSION.md`, `AI_TRANSFORMER.md`, and `AI_MODEL.md`. Future real
trained-model format conversion, verified lowering, speculative decoding, and
external parity benchmarking remain planned.
