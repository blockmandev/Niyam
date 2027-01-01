# Niyam benchmark protocol and measured baseline

The following constant-output size comparison is measured. All other targets remain hypotheses; do not market unmeasured sizes or speeds as evidence. Compare against pinned Rust, C/Zig, Blood and Rattle versions where features and build models are comparable and available.

## Metrics

| Metric | Method |
|---|---|
| Cold build | Clean cache, full compilation plus proof time, dependency setup separately |
| Incremental build | Warm build after controlled one-line relevant change; report invalidated proofs/modules |
| Proof search / check | Wall time, CPU time, peak RSS, obligations solved/total, unknown/timeouts, certificate size |
| Native performance | Identical inputs and outputs, release settings recorded, runtime median and tail |
| Binary size | Raw and stripped file bytes, linked shared dependencies and required runtime files reported separately |
| Runtime memory | Peak RSS, allocation count, peak live bytes where measurable, cleanup/resource tests |
| Compile memory | Peak RSS of complete build subprocess tree, including solver/compiler |
| Verification | Positive/negative fixture outcomes, verified coverage, assumptions and excluded features |
| Interop | Call overhead, adapter setup, copied bytes, isolation cost, trust class and feature coverage |

## Initial workload suite

- Closed pure return value; report entrypoint/printing overhead separately and ensure code is not optimized to a meaningless empty program.
- Bounded arithmetic and conditional expressions; vary sizes and boundary inputs.
- Acyclic calls with pre/postconditions; scale number of functions and proof obligations.
- Negative proof obligations: overflow, underflow, division by zero, violated contracts, invalid certificates and recursive functions.
- After ownership milestone: allocate/use/release bounded buffer; measure live memory and check negative ownership cases.
- After interop milestone: one supported pure crate wrapper and isolated vs direct trusted boundary where comparable.
- After concurrency milestone: replay deterministic scheduling workload and measure effects explicitly.

## Reproducibility

Record commit, toolchain/model/proof policy versions, dependency lock, CPU/RAM/OS, architecture, compiler and linker flags, cache state, environment, power settings if relevant, workload hashes and seed. Keep raw machine-readable samples and scripts. Prefer at least 10 measured repetitions for timing when practical after warm-up, report sample count, median, p95 (or clearly labeled range for very small samples), variance and failures. Do not drop unexplained outliers. Record elapsed wall time and peak memory, not estimates. Report build dependency download/setup separately. Use fresh processes where appropriate, validate results, prevent dead-code elimination in performance workloads, and pin inputs. Separate interpreter from native comparisons.

## Fairness and claims

Compare equal behavior, precision, platform, linkage and optimization goals. Explicitly separate builds with proof checking from ordinary unchecked builds; disclose coverage, toolchain trust and functionality differences. Include linking/runtime deployment requirements, not just one executable file. No claims of fastest, smallest, leak-free or universally secure without scoped evidence. Aspirational goals: low overhead, compact native executables, near-native performance and efficient incremental proof reuse; numeric thresholds remain unset until baseline measurements.



## M6.1 — closed constant-output binary size (2026-12-26)

All executables were run and stdout compared byte-for-byte to `42\n`;
successful exit was required. Linux x86-64 (kernel 6.18.64), Rust 1.101.0,
Lean 4.19.0, GCC/G++ 14.2.0 and GNU binutils 2.44. Raw file bytes, without
compression. The tiny and standard Niyam paths both prove the same
universal-add source, then specialize the closed result.

| Implementation / configuration | Bytes | Relative to Niyam tiny | Linkage |
| --- | ---: | ---: | --- |
| Niyam direct ELF | 222 | 1.0x | No interpreter or shared library |
| GNU assembly + ld | 4,352 | 19.6x | Static, fixed-address ELF |
| C GCC -Os stripped PIE | 14,472 | 65.2x | Dynamic libc |
| C++ G++ -Os stripped PIE | 14,488 | 65.3x | Dynamic C++ runtime, libc |
| Rust size optimization + fat LTO | 281,088 | 1,266.2x | Dynamic libc, libgcc |
| Niyam existing Rust backend | 336,248 | 1,514.6x | Dynamic libc, libgcc |
| C GCC -Os stripped static | 676,288 | 3,046.3x | Static libc |

Reproduce from the repository root:

```sh
NIYAM_LEAN=/path/to/lean bash benchmarks/binary-size.sh
```

The script uses the pinned Rust version, compares exact output and records
SHA-256 and byte lengths. [Raw results](benchmarks/binary-size-linux-x86_64.tsv).
External runtime and interpreter file sizes are not included in the numbers;
dynamic comparators therefore have additional deployment dependencies not
counted here. The direct ELF strips the section table and omits language
runtime and generic startup. The GNU assembly baseline is important because
ordinary compiler startup differs; it uses the same normal-output contract,
but retains standard linker layout and has a fixed load address. The source
and byte-count proofs are separate files and are not counted as executable
size; the retained proof bundle and compiler are larger. The conventional C,
C++, Rust and assembly builds do not prove source correctness. Go toolchain
was unavailable; Zig, Blood and Rattle were not benchmarked. Do not infer
language-wide superiority, memory safety, performance, or size for real
applications from a constant-output fixture.

## M7.1 — actual native runtime operations

Measured on the same Linux x86-64 host, Rust 1.101.0 and Lean 4.19.0.
Every build was proof checked, verified again, and run; stdout matched
the reference check output byte-for-byte. The earlier C/Rust/assembly
comparison is a constant-output fixture and must not be treated as a
runtime-arithmetic benchmark.

| Fixture | Constant-output ELF | Runtime-computing ELF |
| --- | ---: | ---: |
| Universal add helper (inlined) | 222 bytes | 302 bytes |
| Local values, comparison, conditional multiply | 222 bytes | 352 bytes |

Reproduce: `NIYAM_LEAN=/path/to/lean bash benchmarks/runtime-size.sh`.
[Raw results with hashes](benchmarks/runtime-size-linux-x86_64.tsv).
Runtime executables perform the stack operations and output conversion on
launch; proof validation and the closed-result witness are still computed
at build time. No external inputs or general function ABI are implemented.
No claim of speed or application-size superiority.

## M7.2 — native computation byte validation overhead

Measured on the same Linux x86-64 host, Rust 1.101.0 and Lean 4.19.0.
Both profiles were built, verified and executed; stdout matched the
reference output. This experiment measures overhead of the additional
native calculation certificate, not language-wide performance.

| Fixture | Runtime profile | Native-checked profile |
| --- | ---: | ---: |
| Universal add helper | 302 bytes | 302 bytes |
| Straight-line locals and multiplication | 309 bytes | 309 bytes |

Both pairs have identical SHA-256 executable hashes. Native validation adds
zero bytes to these executable files; the external proof bundle grows.
Reproduce: `NIYAM_LEAN=/path/to/lean bash benchmarks/native-checked-size.sh`.
[Raw results](benchmarks/native-checked-size-linux-x86_64.tsv).
The source programs remain closed and the native output adapter is trusted.


## M7.3 — verified control flow and Boolean result size

Measured with the same profiles, Rust 1.101.0, Lean 4.19.0, Linux x86-64.
Both builds were replay-verified and executed; output matched the checked
source result. All four pairs have identical SHA-256 executable hashes.

| Fixture | Runtime | Native-checked | Extra bytes |
| --- | ---: | ---: | ---: |
| Universal add | 302 | 302 | 0 |
| Straight-line multiplication | 309 | 309 | 0 |
| Conditional local arithmetic | 352 | 352 | 0 |
| Short-circuit Boolean (untaken invalid RHS) | 322 | 322 | 0 |

This is zero executable-size overhead of the proof relative to the same
runtime-profile bytes, not a general performance comparison against other
languages. Identical executable bytes mean the proof adds no instructions;
no new timing measurement is claimed. Build and verification do additional
offline work. Reproduce with
`NIYAM_LEAN=/path/to/lean bash benchmarks/native-checked-size.sh`.
[Raw hashes](benchmarks/native-checked-size-linux-x86_64.tsv).


## M7.4 — real runtime input, direct ELF

| Program | ELF bytes | Input 41 | Input 100 |
| --- | ---: | ---: | ---: |
| Add one | 441 | 42 | 101 |
| Square | 446 | 1681 | 10000 |

Same executable per source for both distinct arguments. Both proof bundles
replayed and both outputs matched expected. The file sizes include the ELF
header, argument parser, precondition guards, calculation, decimal output
and exit stubs. The proof remains external. Reproduce:
`NIYAM_LEAN=/path/to/lean bash benchmarks/input-size.sh`.
[Raw SHA-256 and output values](benchmarks/input-size-linux-x86_64.tsv).
This does not compare speed with Rust, C or Zig or establish universal
machine-code correctness.

## M7.5 — proof-driven arithmetic branch removal

Measured local Linux x86-64, pinned Rust 1.101.0 and Lean 4.19.0.
All six artifacts built, replay-verified and executed with both 41 and 100;
outputs matched the checked baseline and expected values.

| Program | Guarded ELF | Optimized ELF | Saved | Reduction |
| --- | ---: | ---: | ---: | ---: |
| Add one | 441 | 435 | 6 | 1.36% |
| Square | 446 | 440 | 6 | 1.35% |
| Subtract and multiply | 477 | 465 | 12 | 2.52% |

One six-byte conditional branch per proved body arithmetic instruction
is eliminated. This is a static size/instruction-count result, not a
measured runtime speedup. The parser and precondition remain guarded.
Reproduce: `NIYAM_LEAN=/path/to/lean bash benchmarks/input-opt-size.sh`.
[Raw SHA-256 and output results](benchmarks/input-opt-size-linux-x86_64.tsv).

## M7.6 — proof-checked arithmetic rewriting

Local Linux x86-64, pinned Rust 1.101.0 and Lean 4.19.0. The same sources
are compiled by the three input profiles, verified, and executed at 41
and 100, checking expected output against both baseline profiles.

| Demonstration | Guarded M7.4 | No-carry M7.5 | Rewrite M7.6 | Saved vs guarded |
| --- | ---: | ---: | ---: | ---: |
| Redundant identity arithmetic | 457 B | 427 B | 387 B | 15.32% |
| Constant folding | 474 B | 450 B | 426 B | 10.13% |
| Zero multiplication | 446 B | 434 B | 413 B | 7.40% |

The arithmetic code is simplified while retaining the original input
contract/guard and the native parser. The 387-byte identity executable
returns the actual runtime argument. The zero example has a proven
source precondition even though its computation simplifies to zero.
These deliberately redundant fixtures demonstrate the optimization, not
a claim of general native application size or a measured speedup.
Reproduce: `NIYAM_LEAN=/path/to/lean bash benchmarks/input-rewrite-size.sh`.
[Raw SHA-256 and output results](benchmarks/input-rewrite-size-linux-x86_64.tsv).

## M7.7 — compact native instruction selection

Measured local Linux x86-64 with Rust 1.101.0 and Lean 4.19.0. All twelve
artifacts built, replay-verified and executed at both inputs 41 and 100,
with identical expected output from the two profiles.

| Runtime program | M7.6 | M7.7 | Reduction |
| --- | ---: | ---: | ---: |
| Add one | 435 B | 333 B | 23.45% |
| Square | 440 B | 336 B | 23.64% |
| Subtract and multiply | 465 B | 343 B | 26.24% |
| Identity arithmetic | 387 B | 317 B | 18.09% |
| Constant folding | 426 B | 333 B | 21.83% |
| Zero multiplication | 413 B | 325 B | 21.31% |

The full 176-byte ELF/header structure with non-executable stack remains.
Register/short-immediate instruction selection and shorter native
argument parsing/output/exit routines account for the reduction. All
source admission guards are retained. No timing measurement or general
application-size claim is made. Reproduce:
`NIYAM_LEAN=/path/to/lean bash benchmarks/input-compact-size.sh`.
[Raw hashes and outputs](benchmarks/input-compact-size-linux-x86_64.tsv).


## M7.8 — cross-language runtime size and latency

Measured on one Linux x86-64 host, AMD EPYC 9V74 80-Core Processor, pinned to one
allowed logical CPU. Rust 1.101.0, Lean 4.19.0, GCC 14.2.0 and
Zig 0.15.2. Three real argv U64 sources: add one, square and bounded
subtract/multiply. All 18 executables passed 48 contract/fault
checks each (864 total), including /dev/full. Niyam's three
source proofs, rewrite/selection certificates and exact ELF replays passed.
100 measured processes per workload/profile after 10 warm-ups:
1,800 checked timing samples, shuffled deterministically.

### Executable bytes (uncompressed)

| Profile | Add | Square | Affine | Median size / Niyam |
| --- | ---: | ---: | ---: | ---: |
| **Niyam M7.7 compact** | 333 B | 336 B | 343 B | 1.00x |
| Rust std | 282,608 B | 282,624 B | 282,624 B | 841.14x |
| Rust no_std + C entry/I/O | 8,696 B | 8,696 B | 8,696 B | 25.88x |
| C libc PIE | 14,384 B | 14,384 B | 14,384 B | 42.81x |
| C freestanding | 8,624 B | 8,624 B | 8,624 B | 25.67x |
| Zig ReleaseSmall | 4,928 B | 4,928 B | 4,928 B | 14.67x |

The Rust no_std comparator links a safe Rust arithmetic kernel with the
same C parser/admission/output/entry used by freestanding C. It is not
an all-Rust executable. Rust std and C libc use platform shared
libraries not included in file size; all other measured builds are
self-contained with no ELF interpreter or DT_NEEDED library. Conventional
ELF linker layout/padding contributes to the freestanding baseline sizes;
these builds are not theoretical minimum-size binaries.

### End-to-end invocation latency, p50 / p95 (µs)

| Profile | Add | Square | Affine |
| --- | ---: | ---: | ---: |
| **Niyam M7.7 compact** | 181.4 / 472.2 | 177.1 / 704.5 | 189.6 / 684.3 |
| Rust std | 1150.4 / 2206.2 | 1046.2 / 2769.8 | 1011.4 / 2676.4 |
| Rust no_std + C entry/I/O | 187.9 / 495.1 | 174.9 / 545.0 | 208.2 / 833.9 |
| C libc PIE | 773.6 / 1467.6 | 789.3 / 2486.1 | 796.9 / 2468.6 |
| C freestanding | 177.9 / 510.4 | 181.9 / 591.8 | 190.6 / 608.4 |
| Zig ReleaseSmall | 195.6 / 542.2 | 204.0 / 567.2 | 189.7 / 781.2 |

Measured from just before posix_spawn to pipe drain and wait4. Includes
startup, argument parsing, operation, decimal formatting, stdout and
exit, as well as harness and scheduling costs. The raw data preserves
outliers and dispersion. This is not arithmetic throughput: the current
fragment cannot run a long in-process loop. All baselines are tuned for
size, not maximum speed. Do not extrapolate to general applications.
Shared-host timings can vary substantially, and a tiny single operation
cannot establish which compiler generates faster compute code.
All profiles reported the same 15,616 KiB median wait4 max RSS in this
run; inherited/host accounting makes it unsuitable for a runtime memory
comparison, so no memory ranking is reported.

### Offline Niyam cost (single observations, excluding Cargo CLI setup)

| Source | Proof + build | Replay verification | Retained bundle including executable |
| --- | ---: | ---: | ---: |
| add | 15.65 s | 17.63 s | 75,733 B |
| square | 16.82 s | 18.46 s | 75,707 B |
| affine | 18.06 s | 18.33 s | 77,447 B |

These build timings are single observations with potentially warm
toolchain caches, not stable cold-build benchmarks. Proof costs are
off the execution path, but real. Only Niyam replays mathematical
certificates in this suite; its native encoder and admission/I/O
adapters remain trusted. No absolute security or leak-freedom claim.

Reproduce: [benchmark sources and protocol](benchmarks/runtime-comparison/README.md).
[Raw 1,800 samples](benchmarks/runtime-comparison/results/linux-x86_64/samples.tsv) ·
[full summary](benchmarks/runtime-comparison/results/linux-x86_64/summary.tsv) ·
[environment and exact commands](benchmarks/runtime-comparison/results/linux-x86_64/environment.json).


## M7.9 — sustained bounded native repetition

One Linux x86-64 shared host (AMD EPYC 9V74, logical CPU 0 affinity),
Rust 1.101.0, Lean 4.19.0, GCC 14.2.0, Zig 0.15.2. Nine profiles,
three actual iteration counts (0, 1m, 10m), three warmups and 25 measured
samples each, 675 checked executions. All 180 contract/fault checks passed;
Niyam source/word-plan proof and exact ELF replay passed. Output at 10m
iterations is 51375 followed by a newline; the same 371-byte executable
runs every admitted count. No precomputed result table.

| Profile | File bytes | 10m p50 (ms) | 10m p95 (ms) | Estimated ns/iteration |
| --- | ---: | ---: | ---: | ---: |
| **Niyam compact loop** | 371 B | 9.055 | 13.842 | 0.747 |
| C freestanding -Os | 8,624 B | 13.500 | 16.798 | 1.181 |
| Rust std -z | 282,640 B | 11.299 | 17.351 | 0.870 |
| Rust no_std + C -z | 8,696 B | 8.849 | 12.585 | 0.752 |
| Zig ReleaseSmall | 4,928 B | 8.985 | 14.647 | 0.762 |
| C freestanding -O3 | 8,624 B | 10.333 | 23.869 | 0.899 |
| Rust std -O3 | 290,704 B | 12.021 | 16.104 | 0.981 |
| Rust no_std + C -O3 | 8,696 B | 9.371 | 13.756 | 0.806 |
| Zig ReleaseFast | 4,928 B | 8.842 | 25.209 | 0.760 |

The estimate is (10m median - 1m median) / 9m, not direct CPU-cycle or
instruction timing. Compiler flags are size and speed profiles, not
globally optimal compiler configurations. Rust no_std uses a safe
Rust kernel linked to C/assembly entry and I/O. Niyam had the smallest
executable and similar sustained recurrence throughput to Rust no_std
and Zig on this run; those two had marginally lower full 10m invocation
medians in some configurations. Large p95 variability and one small
recurrence on a shared host do not establish general speed leadership.
The Python subprocess harness differs from the earlier M7.8 posix_spawn
harness, so zero-count overhead is not directly comparable to M7.8.
Raw sizes exclude external proof/stdlib/tool needs; Niyam's proof bundle
is 5,895 B including the executable. Native machine-code semantics
remain trusted. No timing threshold is used in CI.

[Protocol and sources](benchmarks/loop-comparison/README.md) ·
[Raw samples](benchmarks/loop-comparison/results/linux-x86_64/samples.tsv) ·
[Summary](benchmarks/loop-comparison/results/linux-x86_64/summary.tsv) ·
[Environment](benchmarks/loop-comparison/results/linux-x86_64/environment.json).

## M8.1 — custom interval invariants, executable size

Rust 1.101.0 and Lean 4.19.0, Linux x86-64. Both actual source-defined
loops independently build and replay-verify with a 512-byte cap. The
same binary for each source runs all three input counts.

| Source | ELF bytes | Input 0 | Input 3 | Input 10,000,000 |
| --- | ---: | ---: | ---: | ---: |
| Conditional doubling/add or literal subtract | 385 | 3 | 31 | 3 |
| Saturating counter | 376 | 0 | 3 | 10 |

Reproduce with `NIYAM_LEAN=/path/to/lean bash benchmarks/custom-loop-size.sh`.
[Raw sizes, SHA-256 and observed outputs](benchmarks/custom-loop-size-linux-x86_64.tsv).
The custom profile supports restricted user-defined transitions; these
are different workloads from M7.9, so no incremental speed comparison
is inferred. Proof bundles and compiler are external; native encoder and
platform adapters remain trusted.

## M8.2 — relational conservation loops, executable size

Measured locally on Linux x86-64 using Rust 1.101.0 and Lean 4.19.0.
Each source builds and independently replay-verifies within 512 bytes.
The same executable runs all three inputs.

| Source | ELF bytes | Input 0 | Input 3 | Input 10,000,000 |
| --- | ---: | ---: | ---: | ---: |
| Guarded balanced transfer | 398 | 20 | 29 | 50 |
| Simultaneous swap | 360 | 80 | 20 | 80 |

Reproduce with `NIYAM_LEAN=/path/to/lean bash benchmarks/pair-loop-size.sh`.
[Raw byte sizes, hashes and outputs](benchmarks/pair-loop-size-linux-x86_64.tsv).
These are different workloads from previous milestones; not a speed
comparison. Sizes exclude source, proof, compiler and verifier. Encoder,
native loop control and I/O remain trusted.

## M8.3 — ranked while and nested countdown, executable size

Measured locally on Linux x86-64, Rust 1.101.0 and Lean 4.19.0. Both
actual runtime-count executables independently replay-verify within
512 bytes. The returned value is the actual outer iteration count.

| Source | ELF bytes | Input 0 | Input 13 | Maximum input | Output at maximum |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ranked while (stride 3) | 359 | 0 | 5 | 10,000,000 | 3,333,334 |
| Nested countdown (batch 4, stride 3) | 370 | 0 | 2 | 2,500,000 | 208,334 |

Reproduce with `NIYAM_LEAN=/path/to/lean bash benchmarks/while-loop-size.sh`.
[Raw sizes, hashes, inputs and outputs](benchmarks/while-loop-size-linux-x86_64.tsv).
These are distinct workloads; no speed comparison is inferred. External
proof bundles, compiler and verifier are excluded. Native template
semantics and platform adapters remain trusted.

## M8.4 — instruction-model verification, zero executable growth

Rust 1.101.0, Lean 4.19.0, Linux x86-64. The enhanced proof is external.
Both examples replay-verify within 512 bytes; the same executable
SHA-256 hashes as M8.3 establish zero growth.

| Source | M8.3 bytes | M8.4 bytes | Change |
| --- | ---: | ---: | ---: |
| Ranked while | 359 | 359 | 0 |
| Nested countdown | 370 | 370 | 0 |

Reproduce with `NIYAM_LEAN=/path/to/lean bash benchmarks/while-machine-size.sh`.
[Raw sizes, hashes and outputs](benchmarks/while-machine-size-linux-x86_64.tsv).
No runtime speed change is inferred; executables are byte-identical.
Proof bundle, compiler and verifier sizes are excluded.

## M8.5 — decoded bounded stack-memory core

Measured locally on Linux x86-64 with pinned Rust 1.101.0 and Lean
4.19.0. Both examples replay-verify under 512 bytes.

| Source | ELF bytes | Core bytes | Modeled live frame bytes | Input 0 | Input 49 | Largest input | Output at largest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Two locals, conditional return | 374 | 49 | 16 | 3 | 52 | 10,000,000 | 10,000,000 |
| U64 boundary | 372 | 49 | 16 | 0 | 50 | 18,446,744,073,709,551,614 | 18,446,744,073,709,551,615 |

Reproduce with `NIYAM_LEAN=/path/to/lean bash benchmarks/stack-machine-size.sh`.
[Raw sizes, hashes and outputs](benchmarks/stack-machine-size-linux-x86_64.tsv).
The owned calculation frame is 16 bytes, not total process memory.
Separate proof artifacts and compiler/verifier sizes are excluded.
The workloads differ from M8.4, so no speed or size superiority is
inferred. Wrapper and stack backing remain trusted.

## M8.6 — variable frames, logical moves and spills

Measured on Linux x86-64, Rust 1.101.0 and Lean 4.19.0. Both actual
runtime executables replay-verify within 512 bytes.

| Source | ELF bytes | Modeled frame bytes | Input 0 | Input 49 | Largest input | Output at largest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Multiple locals and move | 413 | 40 | 17 | 164 | 1,000,000 | 3,000,017 |
| Two-register addition to U64 max | 398 | 32 | 1 | 99 | 9,223,372,036,854,775,807 | 18,446,744,073,709,551,615 |

Reproduce with `NIYAM_LEAN=/path/to/lean bash benchmarks/frame-machine-size.sh`.
[Raw sizes, hashes and outputs](benchmarks/frame-machine-size-linux-x86_64.tsv).
Moves reuse the original slot. Frame bytes exclude stack use of
trusted platform adapters and are not total process memory; build
tools and proof artifacts are external. Different workloads do not
establish a speed or incremental size comparison.

## M8.7 — input-sized native mapping

Pinned Rust 1.101.0, Lean 4.19.0, Linux x86-64. Both fixtures were built
and independently verified with a 512-byte file budget.

| Fixture | ELF bytes | Maximum requested payload | Checked inputs |
| --- | ---: | ---: | --- |
| heap_word | 446 | 8,388,608 B | 0, 7, 1,048,575 |
| heap_word_small | 444 | 256 B | 0, 7, 31 |

All six valid outputs matched. Requested payload is not RSS or page-rounded
mapping size. Actual child-only fault injection produced exit 3 on an
address-space-limited mmap and exit 4 on seccomp-injected munmap errno,
with zero stdout bytes on both. No latency or cross-language heap comparison
was measured. See the raw heap-machine-size-linux-x86_64.tsv and
heap-failure-linux-x86_64.tsv in benchmarks/ and reproduction in HEAP_MACHINE.md.

## E1 — host execution graph and bounded stream prototype

Linux x86-64, AMD EPYC 9V74, 9 visible CPUs, Rust 1.101.0;
medians of three launch-to-exit observations per combination, no
allocator environment tuning. This is the Rust-hosted CLI prototype
(not the freestanding native Niyam ELF). Its whole release CLI file
was 1,461,680 bytes; no new native ELF size is claimed.

Full scan: every root in 1..N is squared and tested against U64_MAX,
which has no match in this positive admitted interval. All 36 full
scans verified candidate count N and output none. No constant-output
or symbolic substitution on this workload.

| Candidate count | 1 worker, ms | 4 workers, ms | 8 workers, ms |
| --- | ---: | ---: | ---: |
| 1 million | 6.029 | 5.084 | 7.508 |
| 10 million | 35.318 | 23.360 | 17.531 |
| 100 million | 347.844 | 233.082 | 117.767 |
| 1 billion | 2,770.307 | 1,075.911 | 683.548 |

For one billion tests the observed 8-worker median was 4.05x faster
than the one-worker median. These are host-specific results, not a
comparison against Rayon or other languages.

Separate 5 ms /proc status sampling, three repetitions per cell:
observed high-water RSS min–max across runs (KiB).

| Items | 1 worker | 4 workers | 8 workers |
| --- | ---: | ---: | ---: |
| 10 million | 1,304–1,380 | 1,560–1,620 | 1,652–1,684 |
| 100 million | 1,356–1,380 | 1,604–1,680 | 1,624–1,672 |
| 1 billion | 1,352–1,480 | 1,600–1,656 | 1,620–1,680 |

Observed maximum virtual size at each worker count across these scans:
3,916 KiB (1 worker), 267,148 KiB (4 workers), 530,380 KiB (8 workers).
This is address-space reservation, not RSS. The host thread/allocator
implementation has significant virtual-memory overhead; this is a
target for E3/E4, not a claim of zero extra memory. Sampling can miss
short peaks, and the wait4 data in the wall-time run includes process
launch overhead. Neither is a proof of total memory usage.

The 9999 first-match fixture returned 11,108,889 in all 12 launches;
the sequential scan tested 3,333 roots and the symbolic route checked
one candidate. The symbolic route did not beat the median one-worker
launch time (1.931 ms vs 1.730 ms); startup noise and small early-match
work dominate. Its benefit here is eliminated candidate work, not a
measured time advantage. Concurrent candidate counts can vary but the
minimum result cannot under the intended model.

Kahn sequential weighted chain (all output rows checked): 1,000 nodes
median 3.285 ms; 10,000 nodes 11.056 ms; 100,000 nodes 86.908 ms.
This is O(V+E) graph storage, not O(P) streaming state.

57 timed launches and 27 sampled-memory launches passed, with raw data
in benchmarks/execution-graph-linux-x86_64.tsv and
benchmarks/execution-memory-linux-x86_64.tsv. Reproduce:

```sh
cargo build --release --locked -p niyam-cli
python3 benchmarks/execution-graph.py target/release/niyam
python3 benchmarks/execution-memory.py target/release/niyam
```

## E2 — compiler-generated typed scalar DAG

Pinned Rust 1.101.0 and Lean 4.19.0 on Linux x86-64. The following are
ordinary .nym sources lowered to an independently reconstructed and
audited typed DAG. Kahn evaluates sequentially; these are not speed
comparisons or emitted native ELF sizes.

| Fixture | Nodes | Data operand uses | Fault edges | Levels | Max level width |
| --- | ---: | ---: | ---: | ---: | ---: |
| compiler_dag (runtime params, helper) | 11 | 12 | 2 | 6 | 5 |
| compiler_dag_closed | 7 | 6 | 2 | 4 | 4 |
| compiler_dag_fault | 7 | 4 | 1 | 3 | 5 |

All nine recorded launches passed expected checks (3 plan checks, 3
successful concrete executions, 3 expected-fault concrete executions).
Plan stdout: 431, 287 and 279 bytes respectively; text plan metadata,
not machine code or certificate size. Successful and fault outcomes
were matched against the AST reference evaluator and Lean graph/stack
replay. Single-run launch/Lean checking latency ranged from 1.796 to
3.607 seconds, not runtime computation throughput. No new native ELF
or parallel speedup is claimed.

Reproduce:
```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/compiler-dag.py target/release/niyam
```
Raw observations: benchmarks/compiler-dag-linux-x86_64.tsv.

## E3 — standalone native fused stream

Local Linux x86-64 (AMD EPYC 9V74 80-Core Processor), Rust 1.101.0,
Lean 4.19.0. Three verified standalone ELF fixtures (first hit,
full scan, U32_MAX root boundary) were 390 bytes each, including
headers and input/output wrappers; 73 bytes are the native core.
No PT_INTERP, PT_DYNAMIC or writable PT_LOAD segments. File size
excludes proof/build artifacts.

Full scan uses U64_MAX as the divisor, roots 1..=n and n at most
one billion. No match is possible, and no shortcut replaces the
native loop; it actually executes n candidate tests. E1 host
one-worker uses the same bounds and divisor; native miss is 0,
host miss is none. Three interleaved launch-to-exit wall times
per implementation at each n; median milliseconds:

| Candidates | E3 native | E1 host (1 worker) | Native/host time ratio |
| ---: | ---: | ---: | ---: |
| 10,000,000 | 36.968 | 46.064 | 0.80 |
| 100,000,000 | 294.166 | 305.200 | 0.96 |
| 1,000,000,000 | 3,208.827 | 2,892.720 | 1.11 |

Separate process runs sample /proc status at 5 ms intervals:

| Candidates | Native observed HWM (KiB) | Host observed HWM (KiB) | Native VmSize (KiB) | Host VmSize (KiB) |
| ---: | ---: | ---: | ---: | ---: |
| 10,000,000 | 16 | 1,376 | 172 | 4,004 |
| 100,000,000 | 16 | 1,304 | 172 | 4,004 |
| 1,000,000,000 | 16 | 1,312 | 172 | 4,004 |

All samples observed one thread. At one billion candidates the native
observed resident high-water counter is 98.78% lower (82x smaller),
while native wall time is about 11% longer. Working state is register
only; wrappers have fixed scratch storage. VmSize includes virtual
mappings/reservations, HWM is kernel accounting sampled during the run,
not a guarantee of exact physical usage; short-lived peaks may be
missed. Real elapsed times vary on shared hardware. This is not a
general comparison against optimized Rust or Rayon applications.

Three builds and verifications, five boundary/first-match result
checks, 18 timed full scans and six additional sampled-memory full
scans passed. In the divisor-9999 case the first hit is root 3333
(square 11,108,889); a billion-item upper bound does not mean a
billion iterations for that case.

Reproduce with:
```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/native-stream.py target/release/niyam
```
Raw data: benchmarks/native-stream-linux-x86_64.tsv.

## AI1 — packed ternary matrix-vector kernel

Linux x86-64, AMD EPYC 9V74, Rust 1.101.0, Lean 4.19.0. Same
deterministic synthetic packed weights and signed i8 activations for
all paths; 16 evaluations per timed launch on one thread. No
float math, model, model loading format, tokenizer, attention or
tokens/s comparison. The Rust safe packed reference is not an
optimized BitNet/llama.cpp kernel. Auto-selected output and every
timed/sampled full output vector matches the reference.

| Rows × columns | Weight bytes | Scalar median (ms) | Rust reference (ms) | AVX2 median (ms) | AVX2 Gterms/s |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1,024 × 4,096 | 1,048,576 | 55.346 | 26.838 | 3.559 | 18.855 |
| 4,096 × 4,096 | 4,194,304 | 251.378 | 91.762 | 9.422 | 28.491 |
| 8,192 × 8,192 | 16,777,216 | 898.918 | 425.268 | 38.824 | 27.657 |

Each median has 3 interleaved launches; wall time includes process launch,
allocation, input, validation, 16 evaluations and output. Synthetic
repeat data may remain cached; throughput is counted as rows*cols*16
divided by elapsed time (one term is not one generated token).
27 timed launches, 9 separate sampled launches and 3 auto comparisons;
9 native bundles built and exactly verified, each 1,046 bytes.
AVX2 was 7.54x–10.95x faster than this Rust reference and 15.55x–26.68x
faster than the scalar native path. Timing on shared CPU varies.

| Weights | AVX2 observed peak resident (KiB) | Rust reference (KiB) | Native mapped payload (bytes) |
| ---: | ---: | ---: | ---: |
| 4,194,304 | 1,048 | 2,576 | 1,056,768 |
| 16,777,216 | 4,136 | 5,680 | 4,214,784 |
| 67,108,864 | 16,444 | 17,876 | 16,818,176 |

Separate /proc sampling at 1 ms may miss short-lived peaks. Mapping
payload includes the packed matrix, i8 input, i32 output; memory is
not O(1) with matrix size. Packed weight storage is 25% of i8,
12.5% of FP16 and 6.25% of FP32, excluding model overhead.
BitNet and llama.cpp weren't installed; direct kernel comparison
and full inference remain future work.

```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/ternary-matvec.py target/release/niyam
```
Raw measurements: benchmarks/ternary-matvec-linux-x86_64.tsv.

## r9 (E1–E6) — portable P1 scalability benchmark and parity harness

Standalone zero-unsafe (`#![forbid(unsafe_code)]`, zero external crate
dependencies) P1 harness at [benchmarks/r9-scalability-p1.rs](benchmarks/r9-scalability-p1.rs)
(with cohesive submodules under `benchmarks/r9_scalability_p1/`).
It enforces the P1 protocol strictly:

1. **Oracle-first parity and negative rejection gate (before any timing):**
   Verifies exact output parity and ordered arithmetic fault parity against
   sequential reference oracles across all configured worker counts `P` (and
   both forward and reversed within-level DAG schedules), plus fail-closed
   rejection of cyclic Kahn graphs, forged ranks, missing fault-chain edges,
   quota exhaustion, unsafe `0 * (1 / 0)` fault-masking rewrites, forged
   SHA-256 partition digests, and conflicting duplicate partition receipts.
2. **Separated phase timing & repeated interleaved sampling:**
   Runs warmup (`3` rounds) followed by `>= 15` interleaved measured rounds per
   `(workload, P)` cell (`--samples < 15` rejected unless `--allow-short-samples`
   is explicitly passed for non-P1 smoke tests). Records separated `setup_ns`,
   `decode_ns`, `compute_ns`, `sync_ns`, and `end_to_end_ns`, unbiased sample
   standard deviation (`n - 1` denominator), median, IQR, MAD, p95, p99,
   min/max, speedup vs. `P = 1`, efficiency, throughput, `O(P)` auxiliary
   algorithm state bytes, and RSS where supported.
3. **Graceful cross-platform metadata without external tools:**
   Resolves Git commit directly from `.git`, CPU/ISA flags via `/proc/cpuinfo`
   or x86 feature detection, and Linux `/proc/self/status` `VmHWM`/`VmRSS`,
   affinity, and governor when present; records `"unavailable"` cleanly with
   explicit caveats on non-Linux or restricted hosts without fabricating metrics.

### Target promotion thresholds (E4–E6, dedicated pinned Linux x86-64)

| Track | Hard correctness gate | Target performance / resource gate (pinned Linux x86-64) |
| --- | --- | --- |
| E4 parallel stream & Kahn DAG | `100%` exact output and ordered fault parity across `P in [1..=64]` and within-level permutations before timing | Full scan `N >= 10^8`: `>= 0.70 * P` speedup (`P <= 4`), `>= 0.50 * P` (`P = 8`), `sync <= 15%`, `p95/p50 <= 1.50`, `<= 5%` RSS drift across `10x` `N`; sequential fallback below granularity break-even |
| E5 active optimization & reduction | `100%` exact value + fault-order equivalence; `<= 4,096` e-graph nodes, `<= 256` steps; axiom-free replay | `>= 10%` measured compute or static code-byte reduction with `<= 5%` RSS increase; parallel reduction only when `sync <= 15%` |
| E6 distributed partition-merge | Arrival-permutation invariance, idempotent duplicate replay (`R <= 3`), SHA-256 receipt check, `K <= 64`, `<= 1 MiB`/chunk | Framing + receipt verification + merge sync `<= 20%` of end-to-end latency for `>= 1 MiB` payloads; `0` silent truncations |

### Observed Windows x86-64 baseline run (2026-12-30, non-pinned desktop host)

Host: Windows x86_64 (`Windows_NT`), `Intel64 Family 6 Model 167 Stepping 1`
(12 logical cores, `sse2 sse4.2 avx avx2 avx512f`), `rustc 1.101.0`, commit
`9263e364408f798928c51c31734a5e2cd65c5986` (with persistent bounded-channel
Kahn DAG worker pool and modular `benchmarks/r9_scalability_p1/` split).
Pre-timing parity gate passed (`stream=22`, `dag=36`, `opt=8`, `dist=8`,
`negative_rejected=9`). Warmup: `3`; measured samples per cell: `15` (240
checked timed executions total, `100%` parity verified).

| Workload | Items | Workers `P` | Median (ms) | p95 (ms) | Compute med (ms) | Sync med (ms) | Speedup vs `P=1` | Efficiency | Aux state (B) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `stream_full_scan` | 10,000,000 | 1 | 26.385 | 27.853 | 26.384 | 0.000 | 1.00x | 1.00 | 128 |
| `stream_full_scan` | 10,000,000 | 2 | 14.322 | 25.830 | 14.076 | 0.245 | 1.84x | 0.92 | 192 |
| `stream_full_scan` | 10,000,000 | 4 | 9.924 | 16.040 | 9.573 | 0.306 | 2.66x | 0.66 | 320 |
| `stream_full_scan` | 10,000,000 | 8 | 6.829 | 11.069 | 6.298 | 0.389 | 3.86x | 0.48 | 576 |
| `kahn_dag_parallel` | 1,024 | 1 | 0.092 | 0.132 | 0.061 | 0.002 | 1.00x | 1.00 | 48,192 |
| `kahn_dag_parallel` | 1,024 | 2 | 0.209 | 0.271 | 0.049 | 0.131 | 0.44x | 0.22 | 48,256 |
| `kahn_dag_parallel` | 1,024 | 4 | 0.367 | 0.560 | 0.035 | 0.309 | 0.25x | 0.06 | 48,384 |
| `kahn_dag_parallel` | 1,024 | 8 | 1.056 | 1.416 | 0.032 | 0.991 | 0.09x | 0.01 | 48,640 |
| `opt_assoc_reduce` | 200,000 | 1 | 0.110 | 0.186 | 0.110 | 0.000 | 1.00x | 1.00 | 128 |
| `opt_assoc_reduce` | 200,000 | 2 | 0.178 | 0.261 | 0.053 | 0.123 | 0.62x | 0.31 | 192 |
| `opt_assoc_reduce` | 200,000 | 4 | 0.224 | 0.428 | 0.028 | 0.194 | 0.49x | 0.12 | 320 |
| `opt_assoc_reduce` | 200,000 | 8 | 0.384 | 0.537 | 0.015 | 0.369 | 0.29x | 0.04 | 576 |
| `dist_partition_merge` | 10,000,000 | 1 | 24.583 | 25.294 | 24.581 | 0.001 | 1.00x | 1.00 | 192 |
| `dist_partition_merge` | 10,000,000 | 2 | 13.397 | 23.726 | 13.130 | 0.230 | 1.83x | 0.92 | 320 |
| `dist_partition_merge` | 10,000,000 | 4 | 12.220 | 13.290 | 11.937 | 0.337 | 2.01x | 0.50 | 576 |
| `dist_partition_merge` | 10,000,000 | 8 | 6.377 | 6.862 | 6.005 | 0.416 | 3.86x | 0.48 | 1,088 |

**P1 bottleneck conclusion & caveats:**
- Coarse-grained full scans (`stream_full_scan` and `dist_partition_merge` at
  10M items) scale cleanly to `3.86x` at `P = 8` with low sync overhead
  (`5.7%–6.5%` median sync share, including SHA-256 receipt framing and
  verification in `dist_partition_merge`).
- Replacing per-level thread spawns in `kahn_dag_parallel` (32 levels, `61 µs`
  sequential compute) with `P - 1` persistent bounded-channel (`sync_channel`)
  workers cut end-to-end latency by `13.4x–25.4x` (from `5.32–14.12 ms` down to
  `0.21–1.06 ms` across `P = 2..=8`). At `61 µs` total DAG compute and `110 µs`
  short reduction compute (`opt_assoc_reduce`), one-time pool spawn/teardown
  and level handoff still exceed sequential compute, empirically confirming
  that E4.2/E5 sequential granularity fallback remains required below the
  per-call work break-even threshold.
- Host caveats: run on unpinned Windows x86-64 (no `/proc` RSS, no Linux CPU
  governor or physical-core affinity pin, no `perf` PMU counters); final E4–E6
  promotion thresholds remain pending pinned Linux x86-64 hardware validation.
  Host Rust threads and OS scheduling remain in the TCB.

Reproduce on Linux, Windows, or macOS (zero external crates, zero unsafe Rust):

```sh
rustc --edition 2021 -D warnings --test benchmarks/r9-scalability-p1.rs -o r9-p1-tests && ./r9-p1-tests
rustc --edition 2021 -O -D warnings benchmarks/r9-scalability-p1.rs -o r9-p1
./r9-p1 --out-dir benchmarks --prefix r9-scalability-p1 --workers 1,2,4,8 --warmup 3 --samples 15
```

Raw artifacts:
[benchmarks/r9-scalability-p1-samples.tsv](benchmarks/r9-scalability-p1-samples.tsv) ·
[benchmarks/r9-scalability-p1-summary.csv](benchmarks/r9-scalability-p1-summary.csv) ·
[benchmarks/r9-scalability-p1-report.json](benchmarks/r9-scalability-p1-report.json).
