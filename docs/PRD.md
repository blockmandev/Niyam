# Product requirements

## Index

- Users: who will use Niyam and what they need
- Product: the approved first deliverable
- Success: evidence required for acceptance
- Non-goals: the limits of the approved scope
- Must never: product invariants

## Users

AI inference and edge ML teams need deterministic inference with precise, independently checkable guarantees and reproducible resource evidence.

## Product

Niyam is a headless, experimental Rust CLI and compiler for deterministic native Linux x86-64 programs with independently checked Lean 4 contracts. The first commercial deliverable is verified ternary inference under [Apache-2.0](../LICENSE) with paid support.

## Success

For the approved workload, reproduce exact output against a defined reference, show the independently checked properties of the delivered artifacts and document resource measurements and trusted layers. Follow the [approved track order](ROADMAP.md). The [current AI kernel profile](../AI_KERNEL.md) and the [handover](../NIYAM_MASTER_HANDOVER.md) describe prototype and research evidence.

## Non-goals

A production compiler, a general-purpose Rust replacement, full machine-code assurance and a visual interface are outside the approved scope.

## Must never

Never silently wrap arithmetic, hide effects or use unsafe first-party product Rust. Fail closed on missing, stale or invalid proofs. Only an independent Lean check can establish proof acceptance. Preserve the existing dependency set. See the [language specification](../LANGUAGE_SPEC.md) and [security model](../SECURITY_MODEL.md).
