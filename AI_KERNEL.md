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

Eight generic Lean theorems cover admitted contribution bounds,
row bounds, ordered append/reduction, pre-correction pair bounds,
the correction identity, corrected pair bounds, i32 result safety,
and tile index bounds. They currently use standard Lean axioms
(propext, Quot.sound and/or Classical.choice); the generated concrete
shape-and-layout certificate is axiom-free. AI1 explicitly pins the
expected reports and rejects sorryAx/new axioms; strict profiles'
axiom-free policy is unchanged. The abstract model does not prove
the template's x86 instructions, CPUID, memory accesses, system calls,
source parsing or emitter; this is not a full native safety proof.
Exact regenerated ELF and source-bound proof must match, even if
someone changes the binary and refreshes its manifest hash.
External authorship still requires a signature/trusted source.

## Measurements and next milestones

See BENCHMARKS.md and benchmarks/ternary-matvec.py for reproducible
synthetic single-core, same-input comparisons against the safe Rust
reference. The 1,046-byte file contains both scalar and AVX2 paths,
does not include the model or certificate. No claim about model
accuracy, complete tokens/second or BitNet/llama.cpp speed is made.

AI2: externally comparable kernel formats, ARM/AVX-512/VNNI,
multi-core scheduling, stronger per-instruction and lane proof,
blocked/prefill matrix-matrix and cache-aware layout.
AI3: quantization/scales, embeddings, normalization, attention,
RoPE, bounded KV cache, stable softmax reference and tokenizer.
AI4: import a permitted real ternary model, validate layer outputs
and logits against an established runtime, deterministic decoding,
then benchmark actual token throughput, RSS and model accuracy.
AI5: speculative decoding only with a tested target-model
acceptance algorithm; compare memory overhead and throughput.
