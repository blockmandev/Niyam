# E3 — bounded native fused square stream

E3 is an opt-in Linux x86-64 profile, not the general E2 DAG compiler.
It fuses range creation, square mapping, divisibility filtering and
ordered first-match selection into one native register loop. No array
of candidates, heap allocation, allocator, Rust runtime, dynamic
loader, thread pool or external scheduler is linked into the emitted ELF.

```nym
fn main(n: U64) -> U64
    requires n <= 1000000000
    ensures result <= 1000000000000000000
{
    stream_first_square(n, 9999)
}
```

Use `niyam build-stream-machine examples/native_stream.nym 512`,
`niyam verify-stream-machine <bundle> 512`, and `niyam r9-certify stream`
(to replay the bounded `NiyamScalableStream` envelope against pinned Lean). The artifact's sole
argument is an unsigned decimal integer; output is an unsigned
decimal followed by newline. A value outside its contract exits 2.
The divisor must be a positive source literal; the input bound L must
not exceed U32_MAX and declared result bound must be at least L².
Positive roots 1 through n are visited in ascending order. Return
the square of the earliest divisible root, or zero on an empty range
or miss. This is deterministic first-match, not find_any.
No arbitrary closure, runtime divisor, symbolic shortcut, quantum
execution or native parallel worker support is admitted in E3.

## Proof and resource boundary

A 73-byte x86-64 register-only core includes the admission guard,
multiply/divide, branch, increment and result selection. It has no
memory operands or stack mutation. The reused fixed argv/decimal
adapters use at most 40 bytes below entry RSP (32-byte output buffer
and an 8-byte temporary); the kernel-provided argv/initial stack,
virtual mappings, kernel storage and build-time proof memory are
not included. Working state is independent of n: O(1), not zero
process memory. Worst-case time is O(n); early hits stop the scan.

The independent Lean decoder matches the complete core template,
validates every byte and decodes the embedded limit and divisor.
Fourteen generic theorems in `NiyamNativeStream` are checked strictly
axiom-free. They cover the source first-match specification, least witness,
bounded arithmetic, progress/termination and result/test counts, the abstract
register-loop agreement, and decoded admission/rejection. Generated
certificates require exact decoding and universal admitted result/word safety.
When `L² < divisor`, the generated full-scan theorem certifies exactly `n`
abstract tests and a miss for every admitted input. Verification regenerates
the entire ELF and proof, checks a size budget, and compares exact bytes
before checking consistency of recorded hashes. A swapped executable with a
matching forged hash is rejected.

An additional 36 strictly axiom-free named theorems in `NiyamScalableStream`
(`proofs/NativeStream.lean`, zero `sorry`, zero `admit`, zero axioms) model
bounded E4 multi-worker and E6 distributed scalable stream execution:

- **Bounded `O(P)` auxiliary state & stack envelopes:** `auxStreamBytes_bounded`
  (`P * 64 B + 64 B <= 4,160 B` for `P <= 64`, independent of range length `n`)
  and `workerStackBytes_bounded` (`P * 256 KiB <= 16 MiB` host stack envelope).
- **Worker-count-independent & schedule-order-independent first-match parity:**
  axiom-free `Nat.div.go` partition boundary theorems (`chunkStart_zero`,
  `chunkStart_workers`, `chunkStart_mono`), range-splitting induction
  (`scan_split`), `parallelScanPrefix_eq_scan`, `parallelScan_eq_seq`,
  `parallelScan_worker_independent`, and arrival-order permutation invariance
  (`foldCombine_perm`) plus distributed duplicate-replay idempotence
  (`foldCombine_duplicate_idempotent`).
- **Fail-closed negative rejections:** `rejects_zero_workers`,
  `rejects_excess_workers` (`P > 64`), `rejects_zero_divisor`,
  `rejects_excess_root_limit` (`limit > u32::MAX`), and `rejects_truncated_core`.

## Bounded E4/E6 scalable stream scope and thresholds

Before multi-worker native stream emission or E6 distributed streaming is
promoted out of research status:

- **Deterministic resource bounds:** Single-worker E3 native ELF keeps its
  `<= 512 B` file cap, 73-byte register core, `<= 40 B` adapter scratch, and
  `O(1)` working registers. Multi-worker E4/E6 scalable streams enforce
  `1 <= P <= 64` workers/partitions, `limit <= 4,294,967,295`, `divisor > 0`,
  per-worker stack budget `256 KiB` (host) or `<= 64 KiB` + guard page (planned
  native worker), per-peer backpressure channel depth `<= 64`, per-partition
  payload `<= 1 MiB` (`<= 64 MiB` aggregate), retries `<= 3`, and auxiliary
  algorithm state `M_aux(P) = P * 64 B + 64 B = O(P)`. Never claim zero total
  process memory: OS stacks, virtual reservations (`VmSize`), allocator
  arenas, kernel page tables, and proof artifacts remain separate process costs.
- **Target metric thresholds (pinned Linux x86-64 P1 gates):** `100%` exact
  least-root and square parity against the sequential oracle across
  `P in {1, 2, 4, 8, ...}` verified before timing; warmup plus `>= 15` timed
  samples; `<= 5%` RSS growth across a `10x` increase in `n` at fixed `P`;
  strong scaling `>= 0.70 * P` at `P <= 4` and `>= 0.50 * P` at `P = 8` on full
  scans `n >= 10^8` with sync share `<= 15%` and tail ratio `p95 / p50 <= 1.50`.
- **Explicit TCB boundary:** This is a fixed-template decoder and abstract
  register-loop / partitioned first-match model, not a proof of every
  individual ISA step, ELF loader, syscall, host Rust thread scheduler, atomic
  memory-ordering implementation, OS affinity/NUMA policy, or E6 network
  transport/retry layer. The CPU semantics, source-to-plan admission,
  wrapper/encoder semantics, host P1 harness, and OS remain trusted. The
  certificate covers the source in the bundle, not external authorship or
  source confidentiality. No claim of zero memory use, quantum speedup,
  universal memory safety or superiority over Rust is made.

## Reproduce measurements

```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/native-stream.py target/release/niyam
```

The separate full-scan fixture sets the divisor to U64_MAX,
which is above all squares at its admitted bound of one billion.
No optimization replaces the loop; the native execution actually
visits all roots. The original divisor-9999 fixture only tests
through root 3333 when the bound allows it. The benchmark compares
matching full scans to E1 host one-worker mode, not arbitrary
programs or a separately optimized Rust baseline. See BENCHMARKS.md.
