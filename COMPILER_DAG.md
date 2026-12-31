# E2 — compiler-generated typed scalar dependency graph (experimental)

E2 connects ordinary .nym source to the execution-graph research track.
Existing strict native profiles are unchanged; this is a host research
profile consisting of compilation, independent Lean graph checking, and
optional concrete input/outcome replay. No new third-party Cargo dependencies.

```sh
export NIYAM_LEAN=/path/to/lean
cargo run --release --locked -p niyam-cli -- dag-check examples/compiler_dag.nym
cargo run --release --locked -p niyam-cli -- dag-check examples/compiler_dag.nym 4
cargo run --release --locked -p niyam-cli -- dag-eval examples/compiler_dag.nym 2 3 true
cargo run --release --locked -p niyam-cli -- dag-eval examples/compiler_dag_closed.nym
cargo run --release --locked -p niyam-cli -- r9-certify dag
```

The example has U64 and Bool runtime parameters, immutable lets and an
inlined pure helper. It produces 11 distinct scalar nodes, 12 data operand
uses, 2 ordered-failure edges, and 6 dependency levels (maximum width 5).
The closed example produces 7 nodes and 4 levels, and returns 42.

## Admission and compiler

The existing parser/name/type checker runs first. Main can have up to 16
U64/Bool parameters; helper calls are acyclic and inlined. Source and token
limits are unchanged. Stack lowering is bounded to 128 AST visits; the
graph is capped at 256 nodes. Literals, immutable bindings and references,
pure eager helper calls, arithmetic, comparisons, and Boolean negation
are supported. Conditional and short-circuit operations encountered in
lowering reject (do not speculatively evaluate an unchosen branch).
Contract-bearing programs or helpers reject; existing strict compilation
profiles remain the way to check contracts. No mutable references, heap,
effects, loops, or external calls are admitted.

Compiler stack operations become an explicit SSA-like indexed graph:
inputs/literals have unique producer slots; a stack load reuses an existing
immutable slot; unary and binary operations refer to their operands;
drop-below removes stack aliases, not the producer value. Every node has
one output type and immutable result. Scalar copies may have many readers.
The model does not introduce general heap ownership or resource leases.

Checked arithmetic can fail. Every potentially failing operation follows
the previous potentially failing operation in source evaluation order via
a separate fault predecessor. This conservative ordering preserves first
faults, including failures in unused eager initializers. Pure total
comparisons/negation have only data edges. Kahn traversal deduplicates
identical data/fault edges, uses a FIFO ready queue, and verifies its full
permutation against all dependencies before sequential execution.
The plan exposes each node ID/type/operation, data operands, fault
predecessor, and level. A level width is potential concurrency, not measured
parallel speed. E4 must preserve these rules or prove a better alternative.

## Independent Lean certificates

Rust encodes the exact lowered stack Code and actual generated graph.
Lean 4.19.0 independently recompiles the stack code and checks exact
structural equality. A separate forward graph audit checks earlier
data/effect IDs, parameter order, scalar types, output type and the exact
ordered-fault chain. The generated graph_ok theorem must be axiom-free
before dag-check prints anything. Missing/wrong Lean fails closed.
Nine generic named theorems in `NiyamCompilerDag` are strictly axiom-free:
freshness, preservation of earlier immutable slots, fault-chain updates, strict
dependency rank/no self-edges, and deterministic reference outcome. E1's
experimental `propext` policy is not used for E2 or E4 DAG certificates.

An additional 25 strictly axiom-free named theorems in `NiyamScalableDag`
(`proofs/CompilerDag.lean`, zero `sorry`, zero `admit`, zero axioms) extend the
certificate layer for bounded E4 parallel scheduling and E5 DAG rewrites:

- **Bounded admission & quota rejection:** `admitBoundedDag_implies_audit`,
  `rejects_oversized_dag` (`> 256` nodes), `rejects_excess_dag_params`
  (`> 16` parameters), and `rejects_invalid_dag_workers` (`P = 0` or `P > 64`).
- **Schedule-order independence & ordered arithmetic fault preservation:**
  `storeWrite_comm`, `stepStore_write_indep`, `swap_ready_preserves_outcome`,
  `schedule_perm_preserves_outcome`, and `auditNodes_head_effect`. Because
  every fallible arithmetic node carries a strict `effect` predecessor to the
  prior fallible node, swapping any two independent ready nodes (or executing
  an arbitrary safe permutation across parallel level workers) preserves both
  final slot values on success and the exact first arithmetic fault on failure.
- **Negative rejection counterexamples:** `rejects_forged_rank_self_edge`,
  `rejects_cyclic_dag`, `rejects_missing_fault_dependency`,
  `rejects_forged_fault_order`, `rejects_non_eager_short_circuit`, and
  `fault_order_mutation_observable` (proving `divZero` followed by `range`
  overflow differs observably from `range` overflow followed by `divZero`).

## Bounded E4 parallel DAG and E5 rewrite scope

Before runtime CLI promotion of parallel DAG scheduling or active DAG rewrites:

- **Deterministic resource bounds:** Source-bound scalar DAGs stay capped at
  `1 <= V <= 256` nodes, `<= 16` scalar inputs, `<= 128` AST visits, at most
  `V - 1` ordered fault edges, `1 <= P <= 64` workers, per-worker host stack
  `256 KiB` (`<= 64 KiB` planned native worker stack), per-worker ready-queue
  cap `Q_cap <= 1,024`, and `O(V + E)` graph storage bounded inside a `<= 64 MiB`
  RSS envelope (with `O(P)` per-level worker coordination state `P * 64 B + 64 B`,
  not zero total memory).
- **Target metric thresholds:** `100%` exact value and ordered fault-category
  parity (`range`, `divZero`, `type`) across all worker counts `P` and forward
  vs. reversed within-level schedules before timing; parallel level dispatch
  enabled only when level width `W >= 4` and per-level compute exceeds
  synchronization overhead (`sync <= 15%` of median end-to-end wall time on
  pinned Linux x86-64 with `>= 15` timed P1 samples); Lean certificate replay
  target `<= 30 s` (`90 s` hard cap).
- **Explicit TCB boundary:** `proofs/CompilerDag.lean` proves exact stack-to-DAG
  translation validation, forward audit enforcement of backward edges and
  ordered fault chains, and abstract schedule-permutation equivalence. The
  source-to-stack lowerer, Rust sequential/parallel evaluators, Rust
  `std::thread` synchronization, OS scheduling/affinity/NUMA/syscalls, tool
  selection, and any unlowered E4 schedule or E5 rewrite remain trusted outside
  machine-byte guarantees until a connecting native-byte proof exists.

dag-eval additionally evaluates the Kahn order and compares with the
independent AST reference evaluator (including fault category). It then
checks an axiom-free concrete run_ok theorem that the exact supplied
input leads to the same result or fault in the Lean stack and graph
models. For invalid arguments the command rejects; for arithmetic faults
it checks the fault outcome before returning the diagnostic without
printing a successful value. It never authenticates a bundle-local hash.

This is exact structural translation validation at the source-lowered
stack/graph boundary and concrete outcome replay. Concrete run_ok is not a
universal safety or functional contract proof. The current CLI execution is
sequential on the host; no freestanding ELF, new binary size or parallel
speedup is claimed until E4 native lowering is proved and measured.

## Reproduction

```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/compiler-dag.py target/release/niyam
```

Measured graph metadata and one-shot launch/check durations are stored in
benchmarks/compiler-dag-linux-x86_64.tsv. These include Lean startup
and are not application execution throughput.
