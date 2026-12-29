# Complete Niyam M1, M2, and M8 Milestone Gates (`01MB171364VWYD0R6P03JMQYMS`)

- **Stage:** `implement` · **Status:** `active`
- **Project:** `niyam` (`D:\Projects\niyam`)
- **Orchestrator run:** `01MB171364VWYD0R6P03JMQYMS`
- **Timestamps:** created `2026-12-29T15:34:45.952495200+00:00` · updated `2026-12-29T15:34:45.952495200+00:00`

## Goal

Onboarding documents are now integrated in the lead checkout, resolving the stale-checkout block that stopped the previous M1 run while keeping r7, r9, r10, P1, and M3 through M5 paused per the approved roadmap order. Work is divided into five tasks respecting the parallel worker limit of 2: first a shared baseline hygiene and contract-alignment task across crates and proofs (including portable CRLF proof-test normalization and Clippy cleanup), next M1 (canonical typed IR, modular contract, and lowering acceptance) and M2 (formal Lean 4 memory ownership, borrow, cleanup, and negative cases) running in parallel on disjoint file scopes, then M8 (native control flow, multi-mapping, indexing, branching cleanup, and certificate replay), and finally a full repository verification and trust-boundary audit.

## Acceptance Criteria

- [ ] (none specified yet)

## Task Nodes

- `task-1` [pending] (task) Align shared contracts and cross-platform proof hygiene · owner: `antigravity` · updated: `2026-12-29T15:34:45.952495200+00:00`
- `task-2` [pending] (task) Complete M1 canonical typed IR, modular contract, and lowering · owner: `antigravity` · updated: `2026-12-29T15:34:45.952495200+00:00`
- `task-3` [pending] (task) Complete M2 memory ownership, borrow, cleanup, and negative proofs · owner: `antigravity` · updated: `2026-12-29T15:34:45.952495200+00:00`
- `task-4` [pending] (task) Complete M8 native control flow, resource gates, and certificate replay · owner: `antigravity` · updated: `2026-12-29T15:34:45.952495200+00:00`
- `task-5` [pending] (task) Run full M1, M2, and M8 verification suite and audit trust gates · owner: `antigravity` · updated: `2026-12-29T15:34:45.952495200+00:00`
