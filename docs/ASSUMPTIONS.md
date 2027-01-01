# Project assumptions

## Index

- Operating scope: platform and trust assumptions
- M2 ownership model boundary: proved model invariants versus lowering/replay and runtime trust
- Scheduling decisions: approved order and deferred workload

## Operating scope

Native acceptance runs use Linux x86-64 and the pinned toolchain. Each certificate applies to its exact artifact and modeled properties. The trusted base depends on the profile and includes the Lean kernel and checker environment, source lowering where unverified, and relevant compiler, loader, ABI, OS and processor assumptions. See the [security model](../SECURITY_MODEL.md) and [native verification scope](../NATIVE_VERIFICATION.md).

The CLI is invoked on demand. Onboarding requires no application service, credentials, database or remote host. Explicit effects, checked arithmetic and safe first-party product Rust remain requirements.

## M2 ownership model boundary

[`proofs/Memory.lean`](../proofs/Memory.lean) formally proves abstract M2 resource invariants under the pinned Lean 4.19.0 kernel with zero `sorry`, `admit`, or custom axioms: single-owner token uniqueness and freshness preservation, move revocation, tombstone permanence, shared/exclusive borrow exclusivity, checked size/alignment acquisition (`Result`), deterministic LIFO scope and early-exit cleanup, payload and per-resource-class conservation accounting, acyclic nested ownership, and explicit negative rejections (use-after-move, use-after-release, aliased/conflicting borrows, escaping borrows, double cleanup, omitted cleanup, bounds/size overflow, and cycles). See the [memory model](../MEMORY_MODEL.md).

Concrete `.nymem` traces are checked at lowering and replay time by `niyam-ownership` and `niyam-proof` (`niyam-cli memory-check`), which translate ASCII resource traces into `NiyamMemory.Command` lists and replay the generated `program_ok` theorem through pinned Lean under the axiom-free policy.

The following remain outside `proofs/Memory.lean` and stay in the trusted base or future milestones:
- The pinned Lean 4.19.0 kernel and checker execution environment.
- Fidelity of `niyam-ownership` parsing/handle lowering and `niyam-proof` theorem generation.
- Native heap/allocator correspondence (`mmap`/`munmap`, libc/Rust allocators, physical/virtual memory layout), surface `.nym` ownership lowering, `rustc`/linker/ISA execution, and native machine-code equivalence.
- Host-level abrupt termination outside normal scoped cleanup semantics (process crash, power loss, host OOM, hardware faults, and OS process-exit reclamation).

## Scheduling decisions

The owner-approved sequence is M1/M2/M8, then r7 (M6/M7 verified direct ELF backend) and r9 (E1 through E6 execution and scalability), then r10 (AI), then M3–M5. Per owner decision, `m1` (`M1`, `M2`, `M8`) and `m2` (`r7`, `r9`) remain marked done while managed Linux x86-64 native ELF execution (`r7`) and pinned Linux P1 hardware telemetry (`>= 15` samples, `r9`) remain tracked prerequisites before final `r10` gate closeout and `M3`–`M5`. The internally selected `r10` workload is experimental synthetic ternary inference (AI1 packed kernel baseline, AI10 `NYMMDL01` synthetic checkpoint baseline, and indexed `ternary-session.rs` `stream-*`/`stream-fixed-*` modes via `ternary-sparse.rs` `main`), leaving host Rust wrappers and SIMD/AVX2 intrinsics, x86/AVX2 ISA semantics, allocator/OS thread scheduling, `f32` rounding, INT8 KV quantization error, and unauthenticated checkpoint provenance explicitly in the TCB. P1 measures synthetic kernels and gives no track completion credit. See the [roadmap](ROADMAP.md), [security boundaries](SECURITY.md), and the [P1 protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol).
