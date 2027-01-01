# AI10 — native multi-layer checkpoint inference (experimental)

This milestone completes the bounded **synthetic decoder-only
inference pipeline**: byte tokenizer, embeddings, stacked AI9
blocks, final RMSNorm, vocabulary projection, greedy selection
and autoregressive byte generation. It accepts actual serialized
tensor values in a new research format. No trained checkpoint,
GGUF, safetensors, BitNet or llama.cpp model has been loaded, and
there is no claim of natural-language quality or .nym backend support.

## Native checkpoint v1

Little-endian binary, no dependency, no mandatory runtime proof
process. Header 24 bytes: ASCII NYMMDL01 (8 bytes), dimension d,
context, layer count and vocab (four u32). Vocab fixed to 258:
literal byte IDs 0..255, BOS=256, EOS=257. Text is tokenized as UTF-8
bytes, not BPE. Dimension 8..1024 divisible by 8; 4 attention heads,
FFN width 2d, 1..8 layers, context 1..256. File cap 32 MiB.

Payload in order:

- vocab*d f32 embeddings, row-major.
- Per layer QKV (3d × d), output (d × d), gate/up (4d × d),
  down (d × 2d).
- Final vocabulary projection (258 × d).

Each matrix: one positive finite f32 gain at most 4, then
rows*ceil(cols/5) pack5 bytes. Projection factor is dynamic
activation scale divided by sqrt(cols), multiplied by gain.
Unit RMSNorm gains and fixed RoPE base 10000 are architectural
parameters. Codes 0..242 only, partial final trits canonical zero
weights (trit 1). Finite embeddings bounded to abs ≤1000. Header,
shape, size, vocabulary, gains, code range, padding, truncation and
trailing bytes checked before admitting a model. The reader consumes
exact section lengths and limits allocation by admitted dimensions;
the file CLI also rejects oversized metadata lengths. No signature,
authenticated provenance or cryptographic integrity is claimed.
A structurally valid swapped checkpoint is not necessarily authentic.

The fixture writer serializes actual synthetic tensors, not a
compressed seed. It is untrained; random bytes generated from it
do not establish useful language generation. The separate
constructive test with identity layers and manually serialized
known readout weights is a deterministic numerical oracle.

## Runtime and memory

The same loaded immutable weights and preallocated per-layer
buffers are reused across positions. A successful step advances all
layer caches and the model position; a partial failure poisons the
session so a skewed layer cannot be reused. Input prompt is BOS then
UTF-8 bytes, one greedy next ID at a time, ties pick the lowest ID,
BOS excluded, EOS stops. The last emitted token is not fed back
unless another token is requested. Context exhaustion is rejected
before generation. Output is raw bytes and may be invalid UTF-8.

Default comparison cache is f32. Optional INT8 cache uses two
signed byte planes and one f32 scale per position/plane, with
symmetric quantization [-127,127] and minimum positive normal scale.
The logical payload per layer is 8*d*ctx for f32 versus
(2*d+8)*ctx for INT8. Dequantization happens while reading attention,
without a full expanded cache. Quantization is **lossy**; the
float cache remains the accuracy baseline. Weight storage, embedding
storage, scratch capacity and process RSS are separately reported.
No proof of allocator behavior or runtime ISA correspondence.

## Verification

Ten abstract Lean `4.19.0` theorems in `proofs/TernaryModel.lean`
(`namespace TernaryModel`) establish cache payload reduction and bound
(including at least 3× reduction when `d >= 12`), byte token bounds, distinct
special tokens, generation context bound, sections inside their declared
length, exact EOF accounting, layer position alignment after a successful step,
and poison rejection:

- **Axiom-free (6):** `TernaryModel.quantized_payload_bound`,
  `TernaryModel.byte_id_valid`, `TernaryModel.special_distinct`,
  `TernaryModel.section_bound`, `TernaryModel.no_trailing`,
  `TernaryModel.poisoned_rejected`.
- **`[propext, Quot.sound]` only (4):** `TernaryModel.quantized_smaller`,
  `TernaryModel.quantized_threefold`, `TernaryModel.generation_bound`,
  `TernaryModel.advance_aligned`.

The full nine-file `r10` ternary proof and axiom inventory (78 theorems:
27 axiom-free, 51 standard-axiom `propext`/`Quot.sound`/`Classical.choice`,
zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms) is recorded in
[docs/ROADMAP.md](docs/ROADMAP.md#lean-4190-theorem-and-axiom-inventory-all-9-ternary-proof-files).

### Execution-layer split, `r10` role, and non-claims

`AI_MODEL.md` defines the synthetic multi-layer checkpoint baseline for the
internally selected `r10` **experimental synthetic ternary inference**
workload, paired with the `AI_KERNEL.md` AI1 packed kernel baseline and the
indexed `benchmarks/ternary-session.rs` persistent `stream-<mode>` / per-token
`stream-fixed-<mode>` modes dispatched through `benchmarks/ternary-sparse.rs`
`main` (rows/cols `1..=8192`, tokens `1..=128`, workers `1..=8` or `auto`,
optional weight byte `cap`).

- **Rust host wrapper (not compiler-generated Niyam):**
  `benchmarks/ternary-transformer.rs` and `benchmarks/ternary-model.py` are
  standalone Rust/Python research harnesses outside the Cargo workspace. Do
  not report their latency or throughput as compiler-generated Niyam speed.
- **Non-claims:** Experimental synthetic ternary inference only — not
  production trained-model serving, not GGUF/safetensors compatibility, not
  BitNet/llama.cpp parity, not full machine-code verification, and no
  natural-language quality or real-model accuracy claims.

### Trusted computing base and negative fail-closed rejections

The following remain explicitly in the **TCB**:
- Host Rust wrappers and standalone SIMD/AVX2/VNNI/VBMI intrinsics
  (`benchmarks/pack5-simd.rs`, `benchmarks/ternary-parallel.rs`,
  `benchmarks/ternary-sparse.rs`).
- x86/AVX2 ISA semantics, OS loader, allocator, and OS thread scheduling.
- `f32` rounding and lossy INT8 KV quantization error (`f32` remains the
  baseline).
- Unauthenticated checkpoint provenance (structural validation checks format
  integrity, not cryptographic publisher authenticity).
- Lean `4.19.0` kernel, Rust parser/loader fidelity, `rustc`/linker, and
  unproved floating-point attention/softmax code.

**Negative fail-closed rejection requirements:** reject truncated checkpoint
prefixes, malformed magic/header/shape/vocab, oversized metadata lengths,
zero/non-finite/out-of-range gains, out-of-range 5-trit codes (`243..255`),
nonzero partial final-trit padding, non-finite or out-of-range embeddings
(`|v| > 1000`), trailing bytes, context exhaustion, layer-position skew
(session-poison rejection), forged AI kernel bundle or proof hashes, and
missing or unpinned `NIYAM_LEAN`.

10/10 combined transformer/model/cache tests, 12/12 sparse/session
and 3/3 pack5 tests pass. Cases include all truncated prefixes of the
small fixture, malformed metadata/embeddings/codes/padding, zero gain,
trailing data, known readout oracle, context exhaustion, deterministic
generation, poison on hypothetical layer skew and exact scalar/SIMD
comparisons for both cache formats. Standard Rust 56/56 tests,
formatting and Clippy passed locally.

Per owner decision, `m1` (`M1`, `M2`, `M8`) and `m2` (`r7`, `r9`) remain marked
done while managed Linux x86-64 native ELF execution (`r7` `M6`–`M7`) and
pinned Linux P1 hardware telemetry (`>= 15` samples, `r9` `E1`–`E6`) remain
tracked prerequisites before final `r10` gate closeout and `M3`–`M5`. See
[docs/ROADMAP.md](docs/ROADMAP.md), [docs/VERIFICATION.md](docs/VERIFICATION.md),
and [docs/SECURITY.md](docs/SECURITY.md).

## Measured synthetic scoring (not trained-model token/s)

Rust 1.101.0, Lean 4.19.0, generic optimized Linux x86-64 binary,
one logical CPU on AMD EPYC 9V74. 4 layers, fixed token-ID sequence
for each shape, three runs per cache/kernel, 36/36 timed launches,
3,072 vocabulary vectors, 792,576 f32 logits bitwise equal to
same-cache scalar oracles. Separate greedy generation for prompt
"Niyam" produced 32 bytes in each cache mode; scalar and auto
identical within each mode, float and INT8 generated different
sequences. Raw generation evidence:
[ternary-model-generation.txt](benchmarks/ternary-model-generation.txt).
Raw timing/logit evidence:
[ternary-model-linux-x86_64.tsv](benchmarks/ternary-model-linux-x86_64.tsv).

| d / context | f32 scalar median ms | f32 SIMD median ms | INT8 SIMD median ms | f32 SIMD speedup |
| --- | ---: | ---: | ---: | ---: |
| 128 / 64 | 36.991 | 5.615 | 7.510 | 6.59× |
| 512 / 128 | 1164.857 | 122.361 | 88.145 | 9.52× |
| 1024 / 64 | 2624.611 | 154.970 | 133.150 | 16.94× |

Median execution times include the full four-layer forward step
and serialization of logits but exclude checkpoint loading. Auto
selected packed2. Largest cold wall median: f32 scalar 2652.565 ms,
f32 auto 177.081 ms, INT8 auto 151.354 ms. Largest f32 score
rate 413.0 positions/s; INT8 480.7 positions/s, not a trained
full-model decode benchmark. No external engine comparisons.
INT8 slowed the smallest case and helped larger fixtures in this
run; platform, numeric kernel and context influence performance.

| d / context | f32 KV bytes | INT8 KV bytes | INT8 top-1 agreement with f32 | INT8 max logit difference | INT8 RMSE |
| --- | ---: | ---: | ---: | ---: | ---: |
| 128 / 64 | 262,144 | 67,584 | 61/64 | 0.0776343 | 0.0188444 |
| 512 / 128 | 2,097,152 | 528,384 | 127/128 | 0.0993896 | 0.0237632 |
| 1024 / 64 | 2,097,152 | 526,336 | 59/64 | 0.1193200 | 0.0266637 |

Largest checkpoint: 9,506,550 bytes including 9,506,458 bytes
of embedding and packed weight payload. KV payload reduction
74.90%; median f32 auto process RSS 13,364 KiB, INT8 11,800 KiB.
The stripped combined experimental CLI is 456,840 bytes (includes
Rust std, block harness, fixture writer, reference and SIMD);
checkpoint weights are separate. These are not production binary
or total-model memory guarantees. Real model comparison requires
compatible checkpoint conversion, tokenizer/norm/scale conventions,
quality evaluation, equivalent tokens and full-model benchmarks.

## Commands

```sh
rustc --edition=2024 -C opt-level=3 -D warnings --test benchmarks/ternary-transformer.rs -o /tmp/niyam-ai10-tests
/tmp/niyam-ai10-tests
lean proofs/TernaryModel.lean
python3 benchmarks/ternary-model.py
rustc --edition=2024 -C opt-level=3 -C strip=symbols benchmarks/ternary-transformer.rs -o /tmp/niyam-model
/tmp/niyam-model model make /tmp/demo.nymmdl 128 64 4
/tmp/niyam-model model generate /tmp/demo.nymmdl auto f32 Niyam 32 > /tmp/output.bin
/tmp/niyam-model model score /tmp/demo.nymmdl auto i8 64 > /tmp/logits.bin
```

Next: support a documented real trained model format and model-specific
normalization/tokenization, compare quality and tokens/s against
the equivalent reference engine on the same hardware.
