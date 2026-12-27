# M7.8 — comparable native U64 command-line programs

Run from the repository root on Linux x86-64:

```sh
export NIYAM_LEAN=/absolute/path/to/lean-4.19.0/bin/lean
python3 benchmarks/runtime-comparison/run.py \
  --zig /absolute/path/to/zig-0.15.2/zig \
  --revision "$(git rev-parse HEAD)" \
  --out target/m78-results --samples 100 --warmups 10
```

Requires pinned Rust 1.101.0, Lean 4.19.0, GCC, GNU binutils,
Python 3.9+ (Linux posix_spawn/wait4), and Zig 0.15.2. Optional
`--cpu N` pins the launcher, compilers, and child processes to an
allowed logical CPU. No downloads occur in the script.
All artifacts are built in a new temporary directory; only measurements
are written to the nominated output directory. The script fails on any
build, proof verification, correctness or runtime error.

## Comparators

| Profile | Build | Startup and I/O |
| --- | --- | --- |
| Niyam compact | M7.7, proof and exact byte replay, 512-byte budget | Direct Linux ELF, parser/guards/syscalls |
| Rust std | size optimization, fat LTO, panic abort, strip | Rust std, dynamic platform libraries |
| Rust no_std+C-entry | safe Rust arithmetic object, size optimization, panic abort | Shared freestanding C parser, guard, I/O and assembly entry; static fixed-address ELF |
| C libc | GCC -Os, stripped PIE | libc and usual dynamic loader |
| C freestanding | GCC -Os, stripped static fixed-address ELF | Same C parser, guard, I/O and assembly entry as Rust no_std |
| Zig | Zig 0.15.2 ReleaseSmall, stripped, x86_64-linux | Zig std argument and POSIX I/O, no libc flag |

Rust no_std is intentionally labeled as a mixed-language executable, not
an all-Rust benchmark. Its safe Rust kernel is linked by its actual
mangled C ABI symbol using the C fixture. All comparators perform
the same parsing/admission and arithmetic, but their internal I/O and
startup mechanisms differ. The Niyam and freestanding profiles do not
require a dynamic loader. ELF file sizes are uncompressed, not
installation sizes. Required interpreter and DT_NEEDED names are stored,
but system shared library file sizes are not included.

## Protocol

- Sources: the repository's input_add, input_square and input_affine.
  One ASCII decimal argv value of length 1–20, no sign or whitespace,
  checked U64 accumulation, source-specific unsigned bound, result plus
  newline, status 0 for success, status 2 for input/precondition failure,
  status 1 for the tested output-write failure (/dev/full).
- For every executable, compare exact stdout, stderr and exit against the
  independent Python oracle on boundary/malformed/seeded random cases,
  and check /dev/full separately. Run Niyam's real verifier on each bundle.
- 10 warm-up rounds, then 100 measured rounds by default. Same argument
  for all profiles within each round (41 or 100), seeded shuffled order,
  sequential processes, no sample filtering. Every timed output is checked.
- Time monotonic wall clock from immediately before posix_spawn until
  stdout is drained and wait4 returns. Includes process launch, dynamic
  loader if applicable, parsing, calculation, formatting, pipe I/O, exit,
  kernel scheduling and the launcher. Pipe creation is outside the timer.
  Report median, nearest-rank p95 and population standard deviation.
  This is **end-to-end CLI latency**, not arithmetic throughput or an
  isolated measurement of startup. No long-running loop/function ABI
  is available in this Niyam fragment to isolate compute throughput.
- wait4 max RSS is retained as an exploratory host-reported counter;
  short processes, accounting floors and inherited process memory can
  distort it, and it cannot establish allocator behavior or leak freedom.
- Build and verify times are separate single observations, not benchmark
  distributions: Cargo release compiler setup is separate, compiler
  caches may already be warm, and proof bundle bytes include the executable
  plus all retained files. Other builds do not prove correctness.
- Use a quiet dedicated machine for stronger timing claims. No timing
  pass/fail thresholds or cross-host rankings.

Outputs: samples.tsv (every measured invocation), summary.tsv
(size, SHA-256, linkage, latency, dispersion, exploratory RSS, build and
verification timings, proof bundle size and checks), environment.json
(toolchains, host, input hashes, seed, flags and commands).
