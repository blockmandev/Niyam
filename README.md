<img width="2172" height="724" alt="NIYAM_ Mathematics-first, proof-driven code" src="https://github.com/user-attachments/assets/e9b8b952-f783-4618-8b78-b70c1d31aa19" />

# Niyam

**A language governed by mathematics.**

Niyam is a proposed native systems programming language for AI-assisted and human software development. Its design combines deterministic computations, mathematical contracts, explicit resource ownership, a small runtime, and access to existing Rust libraries.

**Status: M8.7 + E3 + AI1 + IO1 experimental prototype.** The strict path checks supported numeric functions and runtime-input programs using pinned Lean 4.19.0 and Rust 1.101.0. The compact Linux x86-64 backend emits standalone native executables, including custom interval loops and two-state simultaneous conservation loops, ranked while loops and nested countdowns with axiom-free abstract loop proofs and independent instruction-level loop-core decoding and execution correspondence, plus decoded bounded native stack frames, explicit logical moves, checked register spills and a bounded dynamically sized native heap lease, plus a bounded native fused register stream. General-purpose multi-state, arbitrary relational/iteration-dependent invariants and arbitrary while loops, general native heap ownership, Rust library interoperability, and full machine-code/ISA correspondence remain pending. Measured size and runtime results are limited to the documented workloads; no production release or independent security audit yet.

**Experimental M2.1:** closed ownership traces can now be checked independently by Lean for valid resource transitions, bounded live payload bytes and final cleanup. See [memory prototype](MEMORY_PROTOTYPE.md). No native heap operations or changes to .nym syntax yet.

## AI10 — native multi-layer checkpoint inference (research)

Bounded NYMMDL01 checkpoint loader, byte tokenizer, embeddings,
stacked decoder blocks, final vocabulary logits and greedy byte
generation. Float/INT8 KV selectable. 36/36 timed four-layer
synthetic launches (3,072 output vectors) matched same-cache scalar
logits bitwise. At d=1,024, context 64, SIMD f32 scored in 154.970 ms
vs 2,624.611 ms scalar (16.94×); INT8 took 133.150 ms and reduced
KV payload 74.90%, but agreed on only 59/64 top-1 predictions with
f32. Ten abstract Lean theorems passed (six axiom-free, four using
propext/Quot.sound). Untrained checkpoint; no BitNet compatibility,
model quality, or external speed claim. See [AI10 research](AI_MODEL.md).

## AI9 — functional synthetic ternary transformer block (research)

Four-head causal attention, RoPE, RMSNorm, fused pack5 projections,
SwiGLU, append-only bounded KV cache and reusable inference buffers.
On 40 synthetic launches, 3,040 hidden-state vectors matched the
unpacked-prefix (small shapes) or packed-scalar oracle (large shapes),
with zero observed absolute error. At dimension 1,024 and context 128,
single-core packed SIMD took 81.358 ms versus 1,232.670 ms scalar
(15.15× execution speedup), with 2,099,200 weight bytes and 1 MiB
KV payload. Four block tests and seven abstract cache/prefix theorems
passed (five axiom-free, two propext-only). No trained model, full-model
token/s or external BitNet comparison. See [AI9 research](AI_TRANSFORMER.md).

## AI8 — reusable ternary sessions (standalone benchmark)

Reuse validated immutable weights and scoped workers across changing
activations. On 4,096 × 4,096 matrices, 57/57 timed sessions
(3,648 output vectors) matched the scalar oracle. Compared with
revalidating and rebuilding the same kernel per token, the reusable
eight-worker dense session was 7.00× faster on the random profile;
the one-worker sparse session was 5.12× faster on clustered weights.
12/12 kernel tests and eight abstract protocol theorems passed
(seven axiom-free, one propext-only). Auto calibration remains
slower cold than fixed execution; no external BitNet or real model
benchmark. See [AI8 research](AI_SESSION.md).

## AI7 — hardware-aware kernel selection (standalone benchmark)

The bounded tuner checks CPU features, exact encoded-weight size, and
sample outputs against scalar arithmetic, then selects the lowest
median measured candidate. On 4,096 × 4,096 synthetic weights,
93/93 full reference comparisons and 9/9 kernel tests passed.
Clustered group masking used 76.73% fewer weight bytes than pack5.
Seven abstract Lean selection theorems passed (one axiom-free; six
using only propext and/or Quot.sound). Cold tuning was slower than
fixed execution and underestimated the benefit of extra workers;
**not enabled by default**. No external BitNet comparison.
See [AI7 research and raw results](AI_TUNING.md).

## AI6 — shared-weight multicore matvec research (standalone benchmark)

Static fork/join row partitions reuse the E2 partition model, share
encoded weights and activation preparation, and write disjoint outputs.
On synthetic 8,192 × 8,192 inputs, 80/80 reference vectors matched.
Best dense scaling reached 2.525× at eight workers and best clustered
group-mask scaling 2.123× at four. Eight-worker peak RSS was 160–168
KiB higher than one worker (same encoded input). Four axiom-free and
five propext-only mathematical theorems passed. Specialized benchmark,
not arbitrary DAG scheduling or complete inference. See [AI6 research](AI_PARALLEL.md).

## AI5 — lossless sparse ternary research (standalone benchmark)

Group-occupancy masks omit all-zero five-trit bytes and skip entire
empty SIMD tiles; sign masks are a second experimental encoding.
On synthetic 99% random-zero weights, group masking used 85.92%
fewer raw weight bytes than 2-bit and ran 1.46× faster in the pinned
single-core benchmark. 120/120 reference comparisons passed; seven
generic Lean theorems and two axiom-free closed checks passed.
At lower sparsity, overhead can outweigh the benefits. No real model
or BitNet comparison and no production backend change.
See [AI5 research](AI_SPARSE.md).

## AI4 — cache-aware five-trit research (standalone benchmark)

Packed register lookup and one/two/four-row variants retain 19.97% less
raw weight storage than two-bit packing at the largest test shape.
In the CPU-pinned run, 105 exact-output comparisons passed. Best AI4
was 1.28× faster than two-bit AVX2 at 4,096 × 4,096 and 1.17× at
8,192 × 8,192 (37.560 ms vs 44.058 ms); the earlier unpinned run did
not show the same largest-shape advantage. Nine generic arithmetic
theorems and one axiom-free finite check passed. No new production
backend or external BitNet comparison. See [AI4 research](AI_BLOCKED.md).

## AI3 — five-trit SIMD research (standalone benchmark)

The experimental AVX-512 VBMI/VNNI register lookup uses the reflection
law of base-3 packed codes. On a shared AMD EPYC x86-64 host, 63 timed
launches matched the independent expected outputs. The largest synthetic
matrix used 19.97% fewer weight bytes than two-bit packing and the
five-trit SIMD prototype was 4.06× faster than its same-run scalar
counterpart (99.963 ms vs 405.960 ms); the native two-bit AVX2 kernel
was approximately tied (99.914 ms). No full-model or BitNet comparison,
no production backend change. See [AI3 research](AI_SIMD.md) and
[AI2 packing experiments](AI_RESEARCH.md).

## Verified implementation results — IO1

Local IO1 candidate: **56/56 standard Rust test functions passed**, formatting and Clippy passed. **33 generic axiom-free Lean I/O theorems** plus six generated certificate theorems bind actual compact ELF bytes to decoded U64 parser and printer models, including printer digit-loop instruction reachability. No binary growth. New build-stage and bundle regressions reject printer/parser mutations and forged I/O certificates. Full IO1 CI pending.

Completed [AI1 CI (PR #26)](https://github.com/blockmandev/Niyam/actions/runs/52118368445): 55 standard and 41 explicit test functions passed (96 total).

## Verified implementation results — AI1 (historical local measurements)

Local AI1 candidate: **55/55 standard Rust test functions passed**, the new explicit proof/bundle regression passed, formatting and Clippy passed, and all 27 timed, 9 memory-sampled, and 3 automatic-dispatch matrix output comparisons passed. The generated AI1 concrete shape certificate is axiom-free; eight generic abstract Int arithmetic theorems use pinned Lean standard axioms (isolated experimental profile, not strict ISA verification). AI1 full CI subsequently passed.

### Completed CI baseline — E3

Latest completed [GitHub Actions verification (PR #25, E3)](https://github.com/blockmandev/Niyam/actions/runs/52116900365), with pinned Rust 1.101.0 and Lean 4.19.0:

| Verification metric | Result |
| --- | ---: |
| Standard Rust test functions | 53/53 passed |
| Explicit integration and proof test functions | 40/40 passed |
| **Total test functions** | **93/93 passed** |
| E3 generic stream theorems | 14 axiom-free |
| Rust formatting and Clippy (warnings denied) | Passed |
| First-party unsafe Rust code | Forbidden |

### Measured runtime and binary results

| Benchmark metric | Result |
| --- | ---: |
| Smallest closed native executable (M6.1) | 222 bytes |
| Smallest runtime-input executable (M7.7) | 317 bytes |
| M7.8 cross-language timed launches | 1,800/1,800 validated |
| M7.8 contract and fault checks | 864/864 passed |
| M7.9 bounded-loop executable | 371 bytes |
| M7.9 sustained benchmark executions | 675/675 validated |
| M7.9 contract and fault checks | 180/180 passed |
| M7.9 10 million iterations, median | 9.055 ms |
| M8.2 guarded transfer | 398 bytes |
| M8.2 simultaneous swap | 360 bytes |
| M8.3 ranked while | 359 bytes |
| M8.3 nested countdown | 370 bytes |
| M8.4 instruction-verified ranked while | 359 bytes (identical) |
| M8.4 instruction-verified nested countdown | 370 bytes (identical) |
| M8.5 two-local stack program | 374 bytes |
| M8.5 U64 boundary stack program | 372 bytes |
| M8.5 modeled owned frame | 16 bytes |
| M8.6 multi-local move/borrow program | 413 bytes |
| M8.6 U64 boundary frame program | 398 bytes |
| M8.6 admitted owned frame sizes | 8–64 bytes |
| M8.7 dynamic heap executables | 444–446 bytes |
| M8.7 maximum requested payload | 8,388,608 bytes |
| M8.7 native allocation/release fault cases | 2/2 passed |
| E1 host full scan, 1 billion candidates (8 workers) | 683.548 ms median |
| E1 1-billion-scan one-worker median | 2,770.307 ms |
| E1 sampled high-water RSS (8 workers, 1 billion) | 1,620–1,680 KiB |
| E1 Kahn host chain (100,000 nodes) | 86.908 ms median |
| E2 source-generated sample graph | 11 nodes, 12 data uses, 2 fault edges |
| E2 checked graph/outcome launches | 9/9 passed |
| E3 native stream ELF (all three fixtures) | 390 bytes |
| E3 native stream core | 73 bytes |
| E3 actual billion-candidate full scan (one worker) | 3,208.827 ms median |
| E3 sampled HWM, 10M–1B candidates | 16 KiB |
| E3 paired E1 one-worker HWM at 1B | 1,312 KiB |
| AI1 ternary matvec executable | 1,046 bytes |
| AI1 peak measured single-thread AVX2 throughput | 28.491 billion terms/s |
| AI1 largest 8,192 × 8,192 matrix, 16 evaluations | 38.824 ms median |
| AI1 same-input safe Rust reference (same workload) | 425.268 ms median |
| AI1 largest synthetic matrix packed weight storage | 16 MiB (2 bits per weight) |

Benchmark checks are separate from the Rust test functions. File sizes exclude external proof bundles and build tools. The measured latency is specific to the documented Linux x86-64 host and workload. See [BENCHMARKS.md](BENCHMARKS.md) for methodology, comparator configurations and raw data. Native calculation encoding, CPU/ABI and legacy adapters remain profile-specific or trusted; current compact decimal adapters require IO1; these results are not a security audit or proof of general performance superiority.

### Historical M2.1 ownership-model baseline

| Verification metric | Result |
| --- | ---: |
| Original local test functions | 21/21 passed |
| Named memory-model theorems | 7, no axioms |
| Valid ownership traces | 5/5 accepted |
| Invalid ownership traces | 20/20 rejected |
| New third-party Cargo dependencies at M2.1 | 0 |

The ownership trace cases were included in the M2.1 integration tests, not additional test functions. They describe the abstract ownership model, not native heap safety.

## Mathematical memory ownership (M2.1)

The experimental `.nymem` checker validates resource transitions in an independent Lean model.

| Checked protection | Experimental model status |
| --- | --- |
| Leaked allocation at trace completion | Rejected |
| Double release and use-after-release | Rejected |
| Ownership transfer and stale owner access | Checked |
| Shared and exclusive borrowing | Checked |
| Conflicting borrows and invalid permissions | Rejected |
| Out-of-bounds and zero-width access | Rejected |
| Live payload memory budget | Checked at every transition |

The resource ledger satisfies:

```math
M_{\mathrm{allocated}} = M_{\mathrm{released}} + M_{\mathrm{live}}
```

Accepted closed traces must finish with:

```math
M_{\mathrm{live}} = 0
```

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- memory-check examples/ownership.nymem
```

These guarantees apply to the abstract closed-trace model, not native heap operations, arbitrary Rust libraries or actual machine memory. The proof checker, parser/lowering, toolchain and host remain trusted. Native allocator correspondence and control-flow cleanup are the next ownership milestone.

## Dynamic native heap lease — experimental M8.7

A runtime input determines the requested mapping size (8 bytes to 8 MiB). An independent Lean ABI-block decoder and abstract lease model check size, initialized last-word access, ownership revocation and cleanup outcomes. Success requires a successful `munmap`; allocation failure exits 3 and release failure exits 4 with no successful output. Actual Linux fault-injection tests passed. The 444–446-byte executables contain no linked allocator. Linux, ISA conformance and exit reclamation remain trusted; this is not a general heap or kernel proof. See [heap-machine specification](HEAP_MACHINE.md).

## Execution graph and bounded-memory streaming — experimental E1

Niyam's separate host research commands execute a checked Kahn DAG plan and deterministic lazy range search, with optional symbolic evaluation for `n*n % 9999 == 0`. No external scheduler or extra Cargo dependencies. One billion actual no-match candidate tests completed in 683.548 ms median with eight workers (4.05x the one-worker median); the sampled high-water RSS was 1,620–1,680 KiB, while virtual address reservations were much larger (530,380 KiB). The original billion-range first-match fixture returns 11,108,889 in sequential, parallel and symbolic modes; the symbolic path checks one candidate. These are host Rust std/OS-thread results, not freestanding Niyam binaries or Rust/Rayon comparisons. Kahn node evaluation is still sequential. See [execution graph specification](EXECUTION_GRAPH.md) and [benchmarks](BENCHMARKS.md).

```sh
cargo run --release --locked -p niyam-cli -- dag-run examples/execution_diamond.nydag
cargo run --release --locked -p niyam-cli -- stream-square 1 1000000000 9999 auto
```

## Compiler-generated DAG — experimental E2

Ordinary `.nym` programs can now generate typed dependency graphs from scalar runtime parameters, immutable locals and eager inlined helper functions. Independent pinned Lean reconstructs the exact graph from stack IR and audits rank, type and ordered-fault dependencies. Axioms are forbidden in generated certificates. Concrete input evaluation agrees with the existing AST evaluator and Lean stack/graph outcomes. The example has 11 nodes, 12 data uses, 2 fault edges and 6 levels; graph evaluation is still sequential, and full universal/native correspondence, contracts, control flow and heap references remain pending. See [compiler DAG specification](COMPILER_DAG.md).

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- dag-check examples/compiler_dag.nym
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- dag-eval examples/compiler_dag.nym 2 3 true
```

## Standalone native fused streaming — E3

The restricted `stream_first_square(n, D)` profile fuses range, square, filter and deterministic first-match into a 73-byte register-only block. All three example ELF files are 390 bytes, with no heap, dynamic loader or external runtime. The billion-candidate forced full scan completed in 3.209 seconds median with one worker; sampled resident high-water memory remained 16 KiB from 10M to 1B candidates. In the same comparison the E1 host one-worker median at 1B was 2.893 seconds, with 1,312 KiB observed HWM. This establishes constant native working state for this operation, not general speed superiority, zero process memory, or quantum execution. Exact byte regeneration and an independent axiom-free abstract loop/decoder certificate guard the executable. General DAG fusion, native parallel scheduling, full CPU/OS correspondence and arbitrary stream operations remain pending. See [Native streaming specification](NATIVE_STREAM.md).

```sh
cargo run --locked -p niyam-cli -- build-stream-machine examples/native_stream.nym 512
cargo run --locked -p niyam-cli -- verify-stream-machine <bundle> 512
```

## Shared native decimal adapter proofs — IO1

All ten current compact runtime-input profiles require a separate `io.lean` certificate at build and verify. Independent Lean checks the actual ELF header, 77-byte parser prefix, 64-byte printer suffix, operands and relative branches; proves U64 range/length/rejection and decimal round-trip, and executes the modeled printer digit-loop instructions to its mathematical output. The binary is unchanged. The parser and setup/exit are block models, hardware/OS/argv/syscalls and computation/guard bridges remain trusted. Earlier milestones' trusted-adapter descriptions below describe the original implementations, not the upgraded compact shared I/O regime. Older noncompact and AI1 binary tensor adapters are outside IO1. See [native I/O specification](NATIVE_IO.md).

## Native AI compute — experimental AI1

The separate kernel profile `kernel ternary_matvec 4096 4096 1 auto` consumes two-bit packed ternary weights and signed i8 activations and produces exact i32 dot products. It emits a 1,046-byte standalone x86-64 ELF with scalar fallback and CPU/OS-checked AVX2 dispatch, without a linked runtime or model. The 8,192 × 8,192 synthetic matrix (16 MiB packed weights) performed 16 evaluations in 38.824 ms median; the same-input safe Rust reference took 425.268 ms. All output vectors matched. These are synthetic single-core dot-product measurements, not BitNet/llama.cpp comparisons or tokens/second. The concrete shape proof is axiom-free; eight generic signed arithmetic theorems currently use standard Lean axioms. CPU instructions, ABI and source lowering remain trusted. No full model inference yet. See [AI kernel specification](AI_KERNEL.md) and [benchmarks](BENCHMARKS.md).

## Proof-driven optimization roadmap

The E5 track covers associative ordered reductions, closed forms, matrix powers, FFT/NTT, affine/polyhedral loop optimization, bounded equality saturation and near-base multiplication. Three foundational Lean laws are now axiom-free (ordered associative reduction, exact distributivity and witnessed complement multiplication). No new optimizer rewrite is enabled yet. See [mathematical optimization roadmap](MATH_OPTIMIZATION.md).

## Development progress

| Milestone | Status |
| --- | --- |
| M0 — Foundation | Initial foundation implemented |
| M1 — Deterministic language and universal function verification | In progress; numeric-helper prototype |
| M2 — Mathematical memory ownership | M2.1 experimental prototype |
| M3 — Rust library interoperability | Planned |
| M4 — Effects, capabilities and security | Planned |
| M5 — Deterministic concurrency | Planned |
| M6 — Native binary optimization | M6.1 direct ELF prototype |
| M7 — Verified compiler backend | M7.9 experimental verified bounded repetition; measured sustained runtime |
| M8 — Developer-defined verified control flow | M8.7 bounded dynamic native heap lease |
| E — Verified execution and scalability | E3 native fused streaming, constant working state; E4 parallelism pending |

**Next ownership milestone:** extend M8.7 to multiple mappings, general indexing, and ownership cleanup across control-flow paths. Full acceptance gates are defined in [ROADMAP.md](ROADMAP.md).

## Ultra-small native executable — experimental M6.1

M6.1 local suite: **27/27 test functions passed** (19 standard and 8 explicit integration/proof tests).

**222 bytes** for the same proved closed program that prints `42` plus a newline.
No linked standard runtime, proof engine, assembler or linker is required
by tiny emission. The actual binary byte list is checked by Lean against an
explicit budget; verification regenerates the identical bytes.

| Measured implementation | Executable bytes | Relative size |
| --- | ---: | ---: |
| **Niyam direct ELF** | **222** | **1x** |
| GNU assembly + ld | 4,352 | 19.6x |
| C (GCC, dynamic) | 14,472 | 65.2x |
| C++ (G++, dynamic) | 14,488 | 65.3x |
| Rust (size optimization + LTO) | 281,088 | 1,266.2x |
| Niyam legacy Rust backend | 336,248 | 1,514.6x |
| C (GCC, static) | 676,288 | 3,046.3x |

**99.93% smaller than our existing Rust backend for this fixture.**
Every measured executable successfully produced identical stdout.
This is a Linux x86-64 constant-output microbenchmark, not a comparison
of real applications or general-purpose runtime computation. Dynamic
library sizes and separate proof bundles are excluded. See
[BENCHMARKS.md](BENCHMARKS.md) for compiler flags, raw evidence and caveats.

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build-tiny examples/universal_add.nym 222
# Supply the printed bundle path and the same budget:
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify-tiny target/niyam/tiny-build-... 222
```

An insufficient budget rejects the build. The encoder remains trusted;
instruction semantics and native allocator correspondence are not proved.
See [tiny backend specification](TINY_BACKEND.md).

## Native runtime computation — experimental M7.1

M7.1 local suite: **31/31 test functions passed** (21 standard and 10 explicit integration/proof tests).

The new opt-in runtime profile executes actual native arithmetic, locals,
conditional branches, short-circuit logic and inlined pure helper calls.
Lean checks the original source theorem and the concrete structured stack
IR against the same result witness; a separate theorem checks the exact
binary size. The constant-output 222-byte profile remains available.

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build-runtime examples/runtime_arithmetic.nym 512
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify-runtime target/niyam/runtime-build-... 512
```

Measured actual runtime executables (Linux x86-64):

| Fixture | Specialized profile | Runtime profile |
| --- | ---: | ---: |
| Universal add helper | 222 B | 302 B |
| Conditional multiplication with locals | 222 B | 352 B |

The runtime program is still closed and the x86 instruction encoder is
trusted, not formally verified. See [runtime backend specification](RUNTIME_BACKEND.md).

## Independent native-byte verification — experimental M7.3

Latest full local suite: **35/35 test functions passed** (22 standard and 13 explicit integration/proof tests). Twelve named native-model theorems report no axioms, including Boolean negation and stack-depth join consistency. Six additional structural assertions checked by kernel reduction.

A separate native-checked profile validates the *actual* emitted x86-64
calculation bytes using an independent Lean decoder and abstract register/
stack/flag model. Three general arithmetic-agreement theorems establish
add/sub/mul agreement with the Core checked numeric semantics. The concrete
native result must agree with the same source and stack witness. All
required proofs must be axiom-free, including the exact file-size bound.
No additional executable bytes are needed for the external certificate.

| Measured fixture | Runtime ELF | Native-checked ELF |
| --- | ---: | ---: |
| Universal add | 302 B | 302 B |
| Straight-line multiplication | 309 B | 309 B |
| Conditional arithmetic | 352 B | 352 B |
| Short-circuit Boolean | 322 B | 322 B |

Identical executable hashes, independently replayed proofs and correct
stdout in both profiles. See [BENCHMARKS.md](BENCHMARKS.md).

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build-native-checked examples/universal_add.nym 512
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify-native-checked target/niyam/native-checked-build-... 512
```

M7.3 supports U64 arithmetic, comparisons, Boolean results, short-circuiting,
nested forward branches, stack access and inlined helpers. Both structural
branch paths must have valid instruction-boundary targets and consistent
stack depth at joins. Only the concrete taken path's value and fault avoidance
are checked. General runtime inputs, backward branches, ELF loading, real
stack addresses and the output adapter remain outside the calculation proof. Exact regeneration detects changed image bytes but is not full
machine-code equivalence. See [native verification scope](NATIVE_VERIFICATION.md).

## Real runtime inputs — experimental M7.4

Niyam can build a direct Linux x86-64 ELF that accepts one decimal U64
argument at runtime, with a universally proved source and stack-body
calculation. The executable checks input syntax, U64 overflow and the
precondition. It does not contain Lean or a mandatory runtime.

| Fixture | Native ELF | Input 41 | Input 100 |
| --- | ---: | ---: | ---: |
| Add 1 | 441 B | 42 | 101 |
| Square | 446 B | 1681 | 10000 |

```sh
bundle="$(NIYAM_LEAN=/path/to/lean cargo run --locked -q -p niyam-cli -- build-input examples/input_add.nym 512)"
"$bundle/program" 41
"$bundle/program" 100
NIYAM_LEAN=/path/to/lean cargo run --locked -q -p niyam-cli -- verify-input "$bundle" 512
```

Only the single-parameter interval-proved arithmetic fragment is currently
supported. The input adapter, machine-code encoding, precondition guard
lowering and output adapter remain trusted. Exact regeneration and
byte-count proofs are required; this is not universal native-byte
verification. See [INPUT_BACKEND.md](INPUT_BACKEND.md).

## Proof-driven check elimination — experimental M7.5

Niyam can now remove body arithmetic overflow/underflow checks **only
after an axiom-free universal Lean theorem proves that none can fire for
any permitted U64 input**. The guarded profile stays available.

| Same runtime program | Guarded | Proof-optimized | Saved |
| --- | ---: | ---: | ---: |
| Add one | 441 B | 435 B | 6 B |
| Square | 446 B | 440 B | 6 B |
| Subtract and multiply | 477 B | 465 B | 12 B |

The executable retains input syntax, decimal overflow and precondition
guards. Proofs remain external, and verification regenerates identical
bytes. One branch is removed per arithmetic operation; no measured speedup
or universal native-code proof is claimed. See [M7.5](INPUT_OPTIMIZATION.md)
and [benchmarks](BENCHMARKS.md).

## Verified arithmetic rewriting — experimental M7.6

A new opt-in profile simplifies arithmetic only after an independent
axiom-free Lean certificate binds the original and rewritten trees,
the exact stack code, equal results and no arithmetic carry/borrow.
Constant folding and redundant zero/one operations are supported.
The original source must pass verification before any rewrite, including
multiplication by zero. The guarded input parser and preconditions remain.

| Demonstration | Guarded | M7.5 | M7.6 |
| --- | ---: | ---: | ---: |
| Redundant identity arithmetic | 457 B | 427 B | 387 B |
| Constant folding | 474 B | 450 B | 426 B |
| Zero multiplication | 446 B | 434 B | 413 B |

See [M7.6 design](INPUT_REWRITE.md) and [measured results](BENCHMARKS.md).
Native admission guards, encoder and adapters remain trusted; no timing
claim or universal native-code theorem is implied.

## Compact native instruction selection — experimental M7.7

The compact profile checks an abstract register-selection plan with
Lean and emits smaller Linux x86-64 executables. It uses register
arithmetic, compact immediates and branches, and minimal native argument
parsing/decimal output. Input validation and unsigned bounds remain
enabled; the native encoder and adapters are still trusted.

| Runtime program | M7.6 | M7.7 |
| --- | ---: | ---: |
| Add one | 435 B | 333 B |
| Square | 440 B | 336 B |
| Subtract and multiply | 465 B | 343 B |
| Identity arithmetic | 387 B | 317 B |
| Constant folding | 426 B | 333 B |
| Zero multiplication | 413 B | 325 B |

The actual runtime argument is parsed, calculated and printed; no linked
language runtime or proof engine. See [compact backend](INPUT_COMPACT.md)
and [benchmarks](BENCHMARKS.md). No general native-code verification or
measured speedup is claimed.

## M7.8 — real runtime comparison

Measured add-one CLI with the same checked decimal U64 input and output
on Linux x86-64; 100 measured launches per profile. File sizes exclude
external shared libraries, proof bundles and compiler binaries.

| Implementation | Executable bytes | Median launch-to-exit | p95 |
| --- | ---: | ---: | ---: |
| **Niyam M7.7 compact** | 333 B | 181.4 µs | 472.2 µs |
| Rust std | 282,608 B | 1150.4 µs | 2206.2 µs |
| Rust no_std + C entry/I/O | 8,696 B | 187.9 µs | 495.1 µs |
| C libc PIE | 14,384 B | 773.6 µs | 1467.6 µs |
| C freestanding | 8,624 B | 177.9 µs | 510.4 µs |
| Zig ReleaseSmall | 4,928 B | 195.6 µs | 542.2 µs |

Niyam's three measured executable sizes range from **333 to 343 bytes**.
The benchmark verifies actual executable replay and exercises invalid
input/output failures across all profiles. The Rust no_std baseline is a
safe Rust kernel linked to freestanding C entry/I/O. Latency includes
startup and I/O; it is not isolated compute speed. The sizes are
measured configurations, not language-wide lower bounds.
[Full benchmark, other workloads, proof costs and raw data](BENCHMARKS.md#m78--cross-language-runtime-size-and-latency).

## M7.9 — bounded verified repetition

**371 bytes**, real native backwards branch, 0–10 million runtime
iterations of an admitted conditional recurrence. Lean checks the
abstract loop's result bound, source agreement, no accumulator
overflow/underflow and exact iteration count. Proofs remain offline;
native encoder, backwards branch semantics and adapters remain trusted.

The measured 10-million-step program took **9.055 ms median** (13.842 ms
p95) on one Linux x86-64 host; estimated sustained slope **0.747 ns/step**.
Comparable to measured freestanding Rust/Zig configurations on this
recurrence, not a claim of general compute superiority.

[Loop profile, example and trust boundary](INPUT_LOOP.md) ·
[675 measured runs and comparison](BENCHMARKS.md#m79--sustained-bounded-native-repetition).

## M8.1 — developer-defined loop invariants

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result >= 1 && result <= 99
{
    repeat_verified(n, 3, state >= 1 && state <= 99,
        if state < 50 { state * 2 + 1 } else { state - 49 })
}
```

Lean checks initialization, preservation, checked U64 arithmetic,
the stated postcondition, and exact abstract iteration count. The
conditional arithmetic example builds to **385 bytes**, and the
saturating counter to **376 bytes**, both verified with a 512-byte budget.
They take a real runtime count up to 10 million. Native opcode encoding,
actual countdown/branch correspondence and adapters remain trusted.
Arbitrary multi-state/relational invariants and general while loops are
not yet supported; M8.2 adds the restricted conservation profile below. See [custom loop profile](CUSTOM_LOOP.md) and
[measured sizes](BENCHMARKS.md#m81--custom-interval-invariants-executable-size).

## M8.2 — simultaneous state and relational invariants

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result <= 100
{
    repeat_pair(n, 20, 80, left + right == 100,
        if left < 50 { pair(left + 3, right - 3) } else { pair(left - 7, right + 7) }, left)
}
```

The developer declares a conservation law across two U64 states.
Lean checks initialization, preservation, abstract checked arithmetic,
exact iteration count and the projected postcondition. The guarded
transfer example builds to **398 bytes**; the simultaneous swap builds
to **360 bytes**. Both independently replay-verify with a 512-byte budget.
The native body uses two state registers and no extra arithmetic fault
branches. The encoder, source bridge and native loop/adapters are still
trusted. General relational invariants and iteration-dependent proofs
remain future work.

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build-pair-loop examples/pair_loop.nym 512
# Verify the printed bundle path:
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify-pair-loop target/niyam/pair-loop-build-... 512
```

See [pair loop profile](PAIR_LOOP.md) and [measured sizes](BENCHMARKS.md#m82--relational-conservation-loops-executable-size).

## M8.3 — mathematically ranked while loops

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result <= 10000000
{
    while_verified(n, state > 0, state,
        if state < 3 { 0 } else { state - 3 }, iterations)
}
```

The natural state measure strictly decreases at every positive outer
iteration. Lean establishes termination of the checked abstract run,
zero final state, and a count bounded by the input. The nested
countdown variant also proves the inner loop completes. Independent
Lean template decoding checks the actual loop-core immediate, register
and branch bytes, binds them to the abstract plan and checks its
termination theorem. The complete ELF is regenerated exactly.
The real x86 interpretation, ELF core boundaries, source lowering
and platform adapters remain trusted; no general machine-code proof.

The single while executable is **359 bytes**; nested countdown is
**370 bytes**. Both replay-verify under a 512-byte cap, and return
the actual outer iteration count. At 13 the outputs are 5 and 2.

See [ranked while profile](WHILE_LOOP.md) and [measured sizes](BENCHMARKS.md#m83--ranked-while-and-nested-countdown-executable-size).
General ranking measures, arbitrary loop bodies and deeper nesting
remain open.

## M8.4 — decoded native loop instruction semantics

The stronger opt-in `build-while-machine` / `verify-while-machine`
profile independently decodes each actual loop-core instruction,
including signed branch targets, register operands, immediate values
and instruction offsets. Lean proves a finite sequence of individual
modeled machine steps gives the same returned iteration count as the
abstract program, avoids modeled arithmetic faults, and preserves RSP.
The core uses no memory operands or stack instructions. This is a
hand-written x86 subset model, not a full ISA conformance proof; the
source/region bridge, CPU conformance and I/O wrappers remain trusted.

Both executables are **byte-identical to M8.3**: 359 bytes and 370 bytes.
The stronger certificates are external; no new runtime code or
dependencies are added.

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build-while-machine examples/while_loop_nested.nym 512
# Verify the printed bundle path:
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify-while-machine target/niyam/while-machine-build-... 512
```

See [instruction model](WHILE_MACHINE.md) and [measured zero growth](BENCHMARKS.md#m84--instruction-model-verification-zero-executable-growth).

## M8.5 — mathematically checked native stack memory

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result <= 10000003
{
    let saved = n;
    let raised = saved + 3;
    if saved < 50 { raised } else { saved }
}
```

The opt-in `build-stack-machine` / `verify-stack-machine` profile
emits a real 16-byte owned frame and two U64 locals. The independent
Lean decoder binds actual instructions to an instruction-model safe
trace proving live-frame ownership, full-width in-frame accesses,
alignment, initialized reads, result agreement, restoration of RSP
and release on both branch paths. The calculation core is 49 bytes.
The normal example is **374 bytes** and the U64 boundary example is
**372 bytes**; each verifies within 512 bytes.

The frame backing/alignment, hand-written x86 model, source and
region bridge and platform wrappers remain trusted. No general heap,
arbitrary pointer or whole-process memory safety proof is claimed.

See [stack-memory profile](STACK_MACHINE.md) and [measured sizes](BENCHMARKS.md#m85--decoded-bounded-stack-memory-core).

## M8.6 — variable frames and mathematical lifetime tracking

```niyam
fn main(n: U64) -> U64
    requires n <= 1000000
    ensures result <= 3000017
{
    let first = n;
    let second = borrow(first) + 7;
    let renamed = move(first);
    let combined = borrow(second) + borrow(renamed);
    let extra = combined + 3;
    let total = extra + second;
    total
}
```

The `build-frame-machine` / `verify-frame-machine` profile supports
1–8 owned U64 slots (8–64 bytes), immutable locals and checked
RAX/RCX loads, spills and addition. A logical move transfers the
same slot to a fresh binding and revokes the old name; a borrow
is a non-escaping read of a value, not a reference. Lean checks
the exact lease plan, symbolic value agreement and a finite decoded
instruction-model safe trace with matched allocation/release.

The multi-local example builds to **413 bytes** with a 40-byte
owned frame; the U64 boundary example builds to **398 bytes** with
a 32-byte frame. Both independently replay-verify within 512 bytes.
The source bridge, hand-written instruction semantics, stack
backing, core region and platform adapters remain trusted. General
references, mutable borrowing, and native heap ownership are future
work.

See [frame profile](FRAME_MACHINE.md) and [measured sizes](BENCHMARKS.md#m86--variable-frames-logical-moves-and-spills).

## Design principles

- **Defined behavior:** a pure computation has a unique specified result for every permitted input; total functions additionally prove termination. Effects are explicit.
- **Proof before execution:** strict builds reject unsupported constructs and undischarged proof obligations. An independent checker, not an AI model or solver's reported success, accepts proofs.
- **Resource accountability:** track allocation, borrows, transfers, and release; eventually prove cleanup for defined execution paths and resource bounds where required.
- **Rust ecosystem first:** use Cargo and audited interfaces, without rewriting the entire ecosystem or implicitly trusting arbitrary crates.
- **Native and small:** compile to native code via Rust initially; erase proof terms from runtime and avoid mandatory garbage collection.
- **Honest guarantees:** publish precisely what is verified, trusted, isolated, or unsupported. Determinism is not correctness, and no language can promise universal security.

## Universally checked function and native program

```niyam
fn add1(x: U64) -> U64
    requires x < 18446744073709551615
    ensures result == x + 1
{
    x + 1
}

fn main() -> U64 {
    add1(41)
}
```

The generated Lean theorem quantifies over all U64 inputs, not just the call at 41. Rejecting an unproved helper is mandatory even if main never calls it. Reached calls also check pre- and postconditions in the concrete source model.

Linux x86-64; install pinned Rust (rust-toolchain.toml), Lean 4.19.0 (proofs/lean-toolchain), GNU timeout and sha256sum. Set NIYAM_LEAN to the trusted Lean executable path if not on PATH.

```sh
cargo test --workspace --locked
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- check examples/universal_add.nym
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- run examples/universal_add.nym
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build examples/universal_add.nym
# Pass the printed bundle directory from build to verify:
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify target/niyam/build-...
```

The result is 42. Builds publish source, generated Lean theorem (including universal helper theorems), Rust constant-result emitter, native executable and SHA-256 provenance manifest. Verify replays the proof, regenerates Rust in a private scratch directory, independently rebuilds with the pinned Rust compiler and compares exact executable bytes in addition to checking hashes. A replaced executable and rewritten manifest digest are rejected. This is reproducible-build validation, not a native binary equivalence theorem or authenticated signature. Rebuild legacy v2 bundles; the v3 format requires matching build and verification toolchains/linkers. Bundles include source and proof, not zero-knowledge proofs; do not share full bundles to conceal source. The separate eval command is explicitly unverified. See [implementation status](IMPLEMENTATION.md), [proof model](proofs/README.md) and [universal subset specification](UNIVERSAL_PROOFS.md).

## First milestone

A minimal deterministic language of Boolean and bounded unsigned integer expressions, pure nonrecursive functions and contracts; a formal reference model; independently checked safety/correctness obligations; a first Rust backend; and reproducible positive and negative tests. Rust compilation is initially trusted, not formally verified.

## Project documents

- [Product requirements](docs/PRD.md)
- [Workspace architecture and layout](docs/ARCHITECTURE.md)
- [Stack and toolchain pins](docs/STACK.md)
- [Project assumptions](docs/ASSUMPTIONS.md)
- [Project risks](docs/RISKS.md)
- [Verification and testing](docs/TESTING.md)
- [Verification workflow and proof boundaries](docs/VERIFICATION.md)
- [Security and trust boundaries](docs/SECURITY.md)
- [Contributor conventions](docs/CONVENTIONS.md)
- [Verification area review](docs/review/verification.md)
- [CLI runbook](docs/RUNBOOK.md)
- [Foundation changelog](docs/CHANGELOG.md)
- [Approved development sequence](docs/ROADMAP.md)
- [Review and handoff process](docs/PROCESS.md)
- [Language specification](LANGUAGE_SPEC.md)
- [Compiler architecture](ARCHITECTURE.md)
- [Memory model](MEMORY_MODEL.md)
- [Experimental ownership checker](MEMORY_PROTOTYPE.md)
- [Security model](SECURITY_MODEL.md)
- [Rust interoperability](RUST_INTEROP.md)
- [Roadmap and gates](ROADMAP.md)
- [Agent and contributor rules](AGENTS.md)
- [Benchmark methodology](BENCHMARKS.md)
- [Two-state conservation loops](PAIR_LOOP.md)
- [Ranked while and nested countdown](WHILE_LOOP.md)
- [Instruction-level loop-core correspondence](WHILE_MACHINE.md)
- [Native bounded stack memory](STACK_MACHINE.md)
- [Generalized native frames and leases](FRAME_MACHINE.md)

## Influences, not dependencies or endorsements

[Rattle](https://github.com/anthropics/rattle), [Lean 4](https://github.com/leanprover/lean4), [Verus](https://github.com/verus-lang/verus), [Z3](https://github.com/Z3Prover/z3), [Blood](https://github.com/anomalyco/blood), and Rust. Evaluate each project's licensing, maturity and compatibility before incorporating code.

## License

[Apache License 2.0](LICENSE).
