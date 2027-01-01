# E1 — mathematical execution graph and bounded streaming (experimental)

This is a separate host-side research milestone alongside M8.7. It does
not replace M8.8 or add general parallel syntax to .nym yet. The existing
strict Lean admission policy and compact native ELF emitters are unchanged.
There are zero new third-party Cargo dependencies or external task schedulers.
The host CLI is ordinary Rust std code using OS threads, not a freestanding
parallel Niyam executable.

## Kahn graph execution

```sh
cargo run --release --locked -p niyam-cli -- dag-run examples/execution_diamond.nydag
cargo run --release --locked -p niyam-cli -- dag-run examples/execution_diamond.nydag 4
cargo run --release --locked -p niyam-cli -- stream-partition 1 1000000000 9999 8
NIYAM_LEAN=/path/to/lean cargo run --release --locked -p niyam-cli -- r9-certify exec-graph
```

The .nydag format is intentionally narrow: a node count (1–100,000), exactly
one `node ID WEIGHT` per dense ID, then up to 500,000 `edge FROM TO` records.
Records may be interleaved, blank lines and # comments are allowed. The file
is capped at 8 MiB. Repeated edges are distinct additive dependencies.
Each node computes its U64 initial weight plus all predecessor results.
Invalid IDs, missing or duplicate nodes, cycles and arithmetic overflow
reject without a result. Kahn uses an in-degree counter and FIFO ready
queue (initial order ID ascending; edge record order resolves other ties).
An independent linear rank/permutation replay rejects incomplete,
duplicated, out-of-range or dependency-violating orders. The plan reports
node ID, dependency level (longest incoming path in edges), and value.
A level is useful for future parallel execution; the current graph
evaluation is sequential, not a parallel DAG worker scheduler.
Kahn planning and replay are O(V+E) in time and memory; graph memory
grows with graph size. There is no claim of constant memory for arbitrary
graphs.

## Deterministic bounded-memory range processing

```sh
cargo run --release --locked -p niyam-cli -- stream-square 1 1000000000 9999 8
cargo run --release --locked -p niyam-cli -- stream-square 1 1000000000 9999 symbolic
cargo run --release --locked -p niyam-cli -- stream-square 1 1000000000 9999 auto
```

A range is represented by two endpoints, not an array. Admitted roots
are 0 through 4,294,967,295 so their squares fit U64. The divisor must
be positive. Partition the inclusive range into at most 64 contiguous,
half-open intervals using floor(count*i/workers) boundaries. Each worker
generates, squares and tests one root at a time. A shared monotone atomic
minimum enables early exit, but never skips a smaller candidate. All
scoped threads finish before returning. A fixed worker count needs only
O(P) auxiliary algorithm state independent of N; OS stack, allocator
reservations, runtime and process memory are additional costs.
The result is the square of the least matching root, or none; it is
not the scheduling-dependent find_any. Work and timing may vary.

`symbolic` supports only the predicate n*n % 9999 == 0. Using the exact
equivalence 9999 | n² iff 3333 | n, the first candidate is
ceil(lo / 3333)*3333, with a checked witness if it falls within hi.
For 1..=1,000,000,000 this yields 11,108,889 after one candidate check.
`auto` selects that exact shortcut, otherwise the lazy streaming path
with available parallelism capped at 64. No generalized symbolic solver,
quantum hardware or claims of quantum speedup.

## Mathematical model and trust boundary

Lean 4.19.0 checks `proofs/ExecutionGraph.lean` under the pinned restricted
`propext`-only policy (zero `sorry`, `admit`, `native_decide`, custom axioms,
`Classical.choice`, or `Quot.sound`; strict axiom-free admission for M1/M2/M8
and E2/E3/E5 profiles remains unchanged):

- `NiyamExecutionGraph` (26 named theorems: 10 axiom-free, 16 `propext`-only):
  strict rank implies acyclicity and dependency-safe prefixes; partition
  coverage, disjointness, and bounds; least-witness uniqueness and minimum
  combination; safe pruning and fixed per-worker model slots; U64 square
  bounds; and exact symbolic first/no-solution semantics for `9999 | n² ↔ 3333 | n`.
- `NiyamScalableExecution` (27 named theorems: 23 axiom-free, 4 `propext`-only):
  bounded resource admission (`admitExecBounds`, `auxStateBytes_bounded`,
  `queueCapacity_bounded`, `partitionPayload_bounded`); associative, commutative,
  idempotent `optMin` combination; worker-count-independent partitioned
  first-match equivalence (`evalPartitioned_eq_seq`,
  `evalPartitioned_worker_independent`); schedule-order permutation invariance
  and batch-merge associativity (`foldOptMin_perm`, `foldOptMin_append`);
  distributed duplicate-replay idempotence, conflicting-duplicate detection,
  and forged-digest rejection (`distributed_duplicate_replay_idempotent`,
  `distributed_conflict_detected`, `distributed_forged_digest_rejected`); and
  negative rejection proofs for cyclic graphs (`rejects_cyclic_graph`), forged
  ranks (`rejects_forged_rank`), and node/edge/worker/queue/payload/retry quota
  exhaustion.

`proofs/ExecutionGraph.lean` uses only Lean 4's built-in `Init` prelude (no
`import Lean`) and remains compatible with `proofs/TernaryParallel.lean`
concatenation (5 `propext`-only, 4 axiom-free theorems).

## Bounded E4–E6 scope and deterministic resource bounds

Before any E4–E6 runtime scheduler or distributed protocol is promoted into
`niyam-cli`, every admitted graph, fused stream, parallel level scheduler, or
distributed batch must enforce these explicit bounded quotas and fail closed
(no silent truncation, no unbounded queue or heap growth):

| Resource dimension | Hard bound / formula | Fail-closed rule |
| --- | --- | --- |
| E1/E4 `.nydag` nodes `V` | `1 <= V <= 100,000` | Reject `0` or `> 100,000` before planning |
| E1/E4 `.nydag` edges `E` | `0 <= E <= 500,000`; file `<= 8 MiB` | Reject `> 500,000` edges or `> 8 MiB` input |
| E2/E4 source scalar DAG | `1 <= V <= 256`, params `<= 16`, AST visits `<= 128` | Reject unsupported syntax or excess nodes |
| Concurrent workers `P` | `1 <= P <= 64`, effective `P_eff = min(P, work)` | Reject `P = 0` or `P > 64` |
| Per-worker stack budget | Host scoped threads: `256 KiB` (`262,144 B`); planned E4 native worker envelope: `<= 64 KiB` + guard page | Fixed stack allocation at spawn; fail closed on spawn error |
| Per-worker ready queue `Q_cap` | `1 <= Q_cap <= 1,024` node descriptors (`<= P * 1,024` total in flight) | Slice oversized levels into bounded chunks or reject quota overflow |
| Backpressure channel depth `B_chan` | `1 <= B_chan <= 64` frames per peer | Bounded synchronous channel (`sync_channel`), no unbounded queues |
| Streaming auxiliary state `M_aux(P)` | `M_aux(P) = P * 64 B + 64 B = O(P) <= 4,160 B` at `P = 64` | Independent of range length `N`; explicitly **not** zero total process memory |
| Host payload / RSS budgets | E4 DAG working set `O(V + E)` capped at `<= 64 MiB` RSS at `V=100k, E=500k`; E4 host streaming `<= 16 MiB` RSS at `P <= 64` | Measured via `/proc/self/status` on Linux; fail closed on allocation/quota exceedance |
| E6 distributed partitions `K` | `1 <= K <= 64`, per-partition payload `<= 1 MiB`, aggregate in-flight `<= 64 MiB`, retries `R_max <= 3` | Verify SHA-256 receipt digest; reject missing, forged, conflicting, or over-quota frames |

Auxiliary memory for fixed-state streaming scales strictly as `O(P)` for worker
descriptors `(start, end, cursor, local_best, tested, status)` plus shared
atomic minimum state (`64 B`). OS thread stacks (`P * 256 KiB` on host),
allocator arenas, virtual address reservations (`VmSize`), kernel page tables,
and build-time proof memory are separate process costs and are never described
as zero memory.

## Target metric thresholds (E4–E6 promotion gates)

The thresholds below are pre-promotion acceptance gates on dedicated pinned
Linux x86-64 hardware (measured per `BENCHMARKS.md` and the P1 protocol with
warmup plus `>= 15` timed samples). They are target gates, not claims of
already-achieved production speed:

- **E4 deterministic parallel scheduler:**
  - Hard parity: `100%` bit-exact output and ordered arithmetic fault identity
    across all tested worker counts `P in {1, 2, 4, 8, ...}` and within-level
    schedule permutations, verified *before* timing.
  - Granularity fallback: dispatch parallel workers only above break-even
    (`N >= 100,000` stream items or DAG level width `W >= 4` with
    `>= 10,000` compute operations); otherwise execute sequentially without
    spawn overhead.
  - Scaling target (pinned physical cores, `N >= 10^8` full scan):
    `>= 0.70 * P` speedup for `P <= 4` and `>= 0.50 * P` for `P = 8`,
    sync/barrier overhead `<= 15%` of median end-to-end wall time, tail ratio
    `p95 / p50 <= 1.50`, and `<= 5%` RSS drift across a `10x` increase in `N`
    at fixed `P`.
- **E6 scalable streams & distributed partition-merge:**
  - Hard determinism: merged result invariant under arbitrary arrival
    permutations, chunk counts `1 <= K <= 64`, and idempotent duplicate replays
    within `R_max <= 3`.
  - Framing & merge overhead: serialization, SHA-256 receipt verification, and
    merge sync `<= 20%` of end-to-end latency for payloads `>= 1 MiB` on
    loopback/LAN, with `0` dropped/truncated frames and `100%` fail-closed
    rejection of forged digests, conflicting duplicates, missing partitions,
    and quota overflows.

## Explicit TCB boundary

- **Proved in Lean 4.19.0:** Rank-implies-acyclicity, partition coverage and
  disjointness, `O(P)` auxiliary state bounds, worker-count-independent and
  schedule-order-independent first-match combination, distributed duplicate
  replay idempotence, and negative counterexample/rejection predicates in
  `proofs/ExecutionGraph.lean`.
- **Trusted (outside proved machine-byte guarantees):** Host Rust execution and
  scheduler implementations (`crates/niyam-cli`, `benchmarks/r9-scalability-p1.rs`),
  Rust `std::thread` / `AtomicU64` / `sync_channel` memory ordering, OS kernel
  scheduler / thread stacks / CPU affinity / NUMA / allocator / syscalls, CPU
  microarchitecture beyond modeled subsets, E6 network transport / sockets /
  authentication / crash-recovery / Byzantine fault assumptions, and any E4
  parallel schedule or E5 rewrite not yet lowered and decoded to native machine
  bytes.

Do not advertise host commands or standalone benchmark harnesses as strict
verified native Niyam compilation.

## Next steps

- E4: lower bounded parallel worker pool, verified synchronization/transfer,
  and deterministic parallel DAG scheduling into native machine profiles once
  pinned Linux x86-64 P1 gates pass.
- E5: connect bounded proof-producing rewrites (`MATH_OPTIMIZATION.md`) to the
  E2/E4 DAG pipeline with target cost gating.
- E6: add native bounded transport framing, authenticated peer receipts, and
  explicit distributed failure/retry semantics.

These tracks complement M8.8/M8.9 memory/function ownership, M9 application
capabilities and M10 deterministic concurrency. Distributed work needs
network/host trust, recovery and authentication; DAGs alone do not guarantee
deadlock freedom or deterministic external effects.
