# M7.9 sustained conditional recurrence

Reproduce on Linux x86-64 with pinned Rust 1.101.0, Lean 4.19.0,
Zig 0.15.2, GCC/binutils, and Python 3.9+:

```sh
export NIYAM_LEAN=/absolute/path/to/lean-4.19.0/bin/lean
python3 benchmarks/loop-comparison/run.py --out target/m79-results \
  --zig /absolute/path/to/zig-0.15.2/zig --revision "$(git rev-parse HEAD)"
```

Optional `--cpu N` constrains the launcher and children to one allowed
logical CPU. Compiler setup is outside measurement. Three actual runtime
counts: 0, 1,000,000 and 10,000,000. All nine executables implement
the exact recurrence from examples/input_loop.nym with the same checked
decimal input grammar, upper count guard and decimal result line.
C uses a freestanding parser/entry/output; Rust std uses its own CLI;
Rust no_std is a safe Rust kernel linked with the same C/assembly
entry/parser/output (not an all-Rust executable); Zig uses its own
std/POSIX CLI. Size- and speed-optimized builds are recorded for each
comparator. Niyam uses the direct compact experimental loop emitter.

Every profile is tested on the independent Python recurrence, malformed
inputs, count-limit violations, and /dev/full. Real native Niyam proof
and byte replay must pass. Three warm-up rounds and 25 measured rounds
(default) over three counts and nine profiles; shuffled by fixed seed,
one execution at a time, all outputs checked. Time one complete
subprocess run via Python monotonic clock (launch, pipe setup, parsing,
recurrence, formatting, output, wait and scheduling). No outlier removal.
Median and nearest-rank p95 per profile/count. Estimate sustained
nanoseconds per iteration from (median at 10m minus median at 1m) / 9m.
This amortizes fixed launch costs but does not isolate instruction latency,
measure cycles, or prove general compute superiority. Compilers may
choose differing optimizations, including unrolling or conditional moves.
Shared machine noise and a single benchmark limit the interpretation.

Raw file sizes exclude proof bundles, platform shared libraries and tools.
Build/proof cost is outside timings. All comparators except Niyam are
ordinary unchecked compilers executing the same explicitly guarded
function. The native Niyam encoder, backward branches and adapters remain
trusted; the proof relates the source recurrence and abstract word/count
plan, not machine semantics.
