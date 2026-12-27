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

Lean 4.19.0 checks 26 named theorems in proofs/ExecutionGraph.lean:
10 have no axioms, 16 use only Lean's standard propositional
extensionality (propext). The model proves strict rank implies acyclicity
and dependency-safe prefixes; partition coverage, disjointness, bounds;
least-witness uniqueness and minimum combination; safe pruning and
fixed per-worker model slots; U64 square bounds; and exact symbolic
first/no-solution semantics. The modular rule is lifted from three small
kernel-reduced residue certificates (9, 11, 101) through divisibility
identities. No sorry, native_decide, custom axioms, Classical.choice or
Quot.sound. CI checks the reported policy; this experimental policy is
separate from and does not relax the existing axiom-free strict profiles.

The model does not prove Rust implementation correspondence, the Kahn
queue's full operational correctness, actual concurrent memory ordering,
OS/allocator memory consumption or end-to-end target machine code.
Runtime order replay and tests add independent checks, not proof certificates.
Do not advertise host commands as strict verified native Niyam compilation.

## Next steps

- E2: translate a typed .nym IR into a bounded DAG with explicit effect and
  ownership edges; source-bound independent rank/ownership certificates.
- E3: independently verified native stream/fusion backend with no
  general-purpose allocator or host Rust std runtime in the emitted ELF.
- E4: bounded native worker pool, verified synchronization/transfer and
  deterministic parallel DAG execution; choose sequential execution if
  task granularity cannot amortize overhead.
- E5: general provable rewrite certificates, constant folding, SIMD,
  and data-parallel reductions with explicit arithmetic semantics.
- E6: bounded channels/backpressure, deterministic network protocol,
  multi-node scheduling and fault-aware resource accounting.
- Benchmark equivalent optimized Rust/Rayon, C, Zig and Go workloads;
  report work, throughput, CPU, RSS, virtual memory, binary and proof size.
  No performance superiority claim until comparable tests exist.

These tracks complement M8.8/M8.9 memory/function ownership, M9 application
capabilities and M10 deterministic concurrency. Distributed work needs
network/host trust, recovery and authentication; DAGs alone do not guarantee
deadlock freedom or deterministic external effects.
