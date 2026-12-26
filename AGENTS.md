# Niyam contributor and AI-agent rules

Scope: entire repository. All human and AI contributors must respect the versioned language rules and avoid inventing incompatible semantics. These are repository development policies, not substitutes for host-enforced permissions.

## Required workflow

1. Read README.md, LANGUAGE_SPEC.md, ARCHITECTURE.md and the relevant memory/security/interop/roadmap docs before changes; inspect existing tree, tests and branch status.
2. State the milestone, acceptance tests, affected files, proposed design and trust impact before editing. Do not implement later milestones opportunistically or create empty placeholder modules to inflate progress.
3. If semantics, interfaces, trust assumptions, dependencies, permissions, licensing or architecture need to change, submit a written decision and obtain maintainer approval before committing the incompatible behavior. Keep spec and implementation synchronized.
4. Implement smallest coherent change with tests. Prefer native Rust, explicit interfaces, shared types, deterministic inputs/outputs, bounded resource use and few reviewed dependencies.
5. Run formatting/linting/tests and applicable proof checks, differential and adversarial cases. Record actual commands, output and gaps. If a tool is unavailable say so; do not fabricate test, proof, benchmark or audit results.
6. Review diffs for regressions, unsafe behavior, hidden authority, proof bypass, untracked dependencies and licensing. Independent reviewer/checker verifies security-relevant changes. Do not merge or deploy without authorization. For established branches preserve work; never force-push or destructively rewrite history without explicit approval.

## Non-negotiable verification policies

- Formal model is authoritative; no undocumented semantics copied from Rust.
- Never accept an AI assertion, solver verdict, testing-only result, admitted theorem, hidden axiom or stub as a proof. Check exact artifacts and approved dependencies; fail closed on incomplete obligations. Do not disable checks to make tests pass.
- Distinguish source/IR proof, compiler trust, runtime assumptions, isolated and unverified foreign code. Never claim full machine-code verification until proved.
- No unsafe Rust by default in first-party code; use forbid(unsafe_code) where feasible. Any future exception requires isolated module, justification, explicit review and separately stated proof/trust obligations.
- No hidden mutable global state, implicit effects, silent wraparound, silent nondeterminism, or resource ownership bypass. Follow defined checked arithmetic.
- No raw-pointer interop, foreign native linking, build scripts or procedural macros by default in verified mode. Explicit policy and appropriate review are mandatory before allowing them.
- Do not copy third-party code without checking licenses/notices; do not add new dependencies, credentials or telemetry without approval. Never commit secrets.

## Code and test standards

Use small modules by responsibility, typed errors with spans, canonical serialization, documented invariants, stable diagnostic codes, clear naming, and minimal public API. Prefer simple readable implementation over premature optimization. Avoid panics on untrusted input. Test both valid and rejected programs, numeric edges, malformed artifacts, version/hash mismatches, deterministic replay when applicable, and compiler failures. Keep golden fixtures reproducible; preserve existing regression tests unless a spec change justifies updates.

Suggested checks once a Rust workspace and proof setup exist: cargo fmt --all -- --check; cargo clippy --workspace --all-targets -- -D warnings; cargo test --workspace; pinned proof-project checker commands (document actual setup). No such commands are claimed to pass before workspace exists.

## Evidence and reporting

Each change summary states what was implemented, tests/proofs actually checked, remaining trusted code, known limitations, benchmark method/results if applicable, and follow-up work. Mark planned features as planned. Stop and ask the maintainer when a design conflict cannot be resolved within the approved specification.
