# Fix PR 37 AI1 Lean Axiom Policy Check and Reference-Model CI Timeout (`01MB507GN8B0VMBNSY088X7QDJ`)

- **Stage:** `done` · **Status:** `done`
- **Project:** `niyam` (`D:\Projects\niyam`)
- **Orchestrator run:** `01MB507GN8B0VMBNSY088X7QDJ`
- **Timestamps:** created `2026-12-31T02:52:54.039269100+00:00` · updated `2026-12-31T22:21:01.265219600+00:00`

## Goal

Milestones m1 (M1, M2, M8) and m2 (r7 and r9) are already implemented, verified locally, closed out in the roadmap, and pushed to GitHub review branch review/m1-m2-verified (PR 37 at commit de8766c), so m1 must not be rebuilt. On GitHub Actions Ubuntu 24.04, the rust job is already green in 22 seconds, and reference-model passed all 31 standalone Lean checks plus 22 completed ignored proof integration tests before hitting two remaining issues: validate_lean_output_policy omitted strict_reports membership when checking depends-on-axioms lines (causing check_ternary_shape and ai_kernel_bundle_and_forged_hash_rejection to fail), and the 15-minute job timeout canceled reference-model mid-suite. One focused worker fixes both issues and verifies pinned Lean replay locally, after which the lead commits and updates review/m1-m2-verified.

## Acceptance Criteria

- [ ] (none specified yet)

## Task Nodes

- `task-1` [done] (task) Restore pinned strict_reports axiom lines in validate_lean_output_policy and raise CI timeout · owner: `codex` · started: `2026-12-31T22:21:01.265219600+00:00` · completed: `2026-12-31T22:21:01.265219600+00:00`
- `task-2` [in_review] (task) Restore pinned strict_reports axiom lines in validate_lean_output_policy and raise CI timeout · owner: `antigravity` · updated: `2026-12-31T22:21:01.265219600+00:00`
