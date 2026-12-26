# M2.1 — checked closed ownership traces (experimental)

This is a source-model experiment, not the v0.2 language release or an allocator.
The existing .nym syntax, M1 strict proof gate and native emitter are unchanged.
Run the pinned Lean 4.19.0 checker on Linux:

```sh
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- memory-check examples/ownership.nymem
```

## Trace syntax and semantics

One command per line, ASCII whitespace and optional // comments. A mandatory
first `budget N` sets the maximum simultaneously live payload bytes.
Names are fresh ASCII identifiers (letter/underscore followed by alphanumerics
or underscores, at most 64 bytes). Numbers are decimal U64 literals; the Lean
model uses Nat for mathematical accounting. All sizes and access widths must
be positive. No implicit name reuse, copying, allocation size arithmetic or raw
addresses. Only closed finite traces (64 KiB input, 128 operations maximum).

| Command | Meaning |
|---|---|
| alloc owner bytes | Acquire a fresh allocation identity and owner token. |
| move owner new | Require live unborrowed owner; replace with a fresh token. |
| borrow_shared owner view | Create a shared token from a live owner with no exclusive borrow. |
| borrow_mut owner view | Acquire exclusive token from an unborrowed owner. |
| end view | Consume a live shared/exclusive token. |
| read handle offset width | Require active read permission and a nonempty in-bounds range. |
| write handle offset width | Require exclusive write permission and a nonempty in-bounds range. |
| release owner | Require live owner and zero borrows; mark slot dead. |

Owner reads are allowed during shared borrowing; writes, moves and releases
are not. Exclusive borrowing suspends all owner access; the exclusive token
can read/write but cannot transfer ownership or release. Shared reads are
allowed concurrently in the abstract permission state, not across threads.
Released slots remain tombstones; token IDs advance on acquisition, move
and borrow. The parser retains consumed names so stale references actually
reach the Lean model rather than being silently rebound.

The trace represents access permission and payload sizes, not buffer contents
or an actual memory allocator. Invalid transitions yield none. Each successful
transition is budget checked. At the final state every allocation must be dead;
transfer within a trace is not discharge of the resource.

## Proof obligations

The Lean model in proofs/Memory.lean defines rawStep, step, run and the
inductive-by-recursion boundedTrace predicate. It proves without axioms:
- ledger: total acquired slot bytes = dead-slot bytes + live-slot bytes.
- clean_live_zero, clean_accounted: no live slots implies zero live bytes
  and total acquired slot bytes equal released bytes.
- step_budget, run_bounded: accepted execution from a bounded initial state
  guarantees the live payload budget along every prefix.
- bounds_sound: the range predicate entails positive width and mathematical
  offset + width <= size.
- shared_never_writable: the shared permission mode grants no write access.

The generated program_ok theorem includes successful model execution of the
exact lowered trace, boundedTrace from the empty state, final clean predicate,
zero live bytes, and the final accounting equality. Lean checks it using the
same pinned version, timeout and no-axioms policy as M1. No Rust-side
simulation can certify a trace. The accounting equality is an invariant of
the slot representation; it is not a measurement of physical memory.

## Acceptance and remaining work

Positive fixtures cover empty traces, shared and exclusive views, moves,
multiple allocations, reclamation and U64 boundary access. Negative fixtures
cover leaks, double release, stale references after move/release/end, invalid
borrow combinations, access by suspended owner, writes through shared
permissions, releases through a non-owner, out-of-bounds or zero-width access,
zero allocation, temporary budget violation and overflow-sized offsets.
Malformed/oversized source and missing Lean fail closed. The CLI promises
only a source-model check; build/run cannot emit a native program for .nymem.

Trust still includes Rust parser/name-to-token lowering, theorem generator,
Lean/tool selection, and OS. Generic preservation of all unique-token and
provenance invariants, typed buffer contents, actual allocator correspondence,
explicit acquisition failure and cleanup on every control-flow path, scoped
regions, loops, recursion, cancellation, FFI and concurrency remain open.
A bound on payload bytes is not a bound on compiler/host/metadata memory.
No persisted certificate bundle or native code is produced by memory-check.
Independent human review is still required before claiming production safety.
