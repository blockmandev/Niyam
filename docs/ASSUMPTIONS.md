# Project assumptions

## Index

- Operating scope: platform and trust assumptions
- Scheduling decisions: approved order and deferred workload

## Operating scope

Native acceptance runs use Linux x86-64 and the pinned toolchain. Each certificate applies to its exact artifact and modeled properties. The trusted base depends on the profile and includes the Lean kernel and checker environment, source lowering where unverified, and relevant compiler, loader, ABI, OS and processor assumptions. See the [security model](../SECURITY_MODEL.md) and [native verification scope](../NATIVE_VERIFICATION.md).

The CLI is invoked on demand. Onboarding requires no application service, credentials, database or remote host. Explicit effects, checked arithmetic and safe first-party product Rust remain requirements.

## Scheduling decisions

The owner-approved sequence is M1/M2/M8, then r7 (M6/M7 verified direct ELF backend) and r9 (E1 through E6 execution and scalability), then r10 (AI), then M3–M5. The team picks the r10 workload internally after M1/M2/M8. P1 measures synthetic kernels and gives no track completion credit. See the [roadmap](ROADMAP.md) and the [P1 protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol).
