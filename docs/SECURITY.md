# Security

## Index

- Trust boundary: compiler, proof checker and artifacts
- M2 ownership assurance boundary: proved model guarantees versus runtime and lowering trust
- r7 and r9 assurance boundary (30 December 2026): ELF64 lowering, scalability certificates and workspace audit
- Build and interop: dependency and authority decisions
- Reporting: evidence and private disclosure

## Trust boundary

Treat source programs, bundles, proof candidates and external tool responses as untrusted inputs. Strict admission requires all supported obligations to pass the pinned Lean kernel under the approved axiom policy. Reject missing, malformed or stale certificates, checker failures and unsupported features. Identify the checked theorem, model, bound source or bytes, and trusted components for each claimed property. [VERIFICATION.md](VERIFICATION.md) describes the current coverage.

Artifact digests bind evidence to bytes. A mutable manifest with updated digests cannot authenticate its publisher. Verify through the profile's checker and replay path. Keep source-lowering correspondence, the Rust emitter and toolchain, and unmodeled native adapters or OS behavior in the assurance boundary. Review resource exhaustion, side channels and host faults separately.

## M2 ownership assurance boundary

The M2 formal model in [`proofs/Memory.lean`](../proofs/Memory.lean) establishes abstract resource-safety invariants axiom-free under the pinned Lean 4.19.0 kernel (zero `sorry`, `admit`, or custom axioms): single-owner uniqueness, move revocation, tombstone permanence across allocations, shared/exclusive borrow exclusivity, non-wrapping bounds and checked size/alignment acquisition, deterministic LIFO scope and early-exit cleanup, payload and per-class conservation accounting, acyclic nested ownership, and explicit rejection of use-after-move, use-after-release, aliased/conflicting borrows, escaping borrows, double cleanup, omitted cleanup, overflow, and cycles. See the [memory model](../MEMORY_MODEL.md).

Concrete `.nymem` traces rely on lowering in `niyam-ownership` and kernel replay in `niyam-proof` (`niyam-cli memory-check`) to check that a specific lowered command sequence executes cleanly within its declared live-byte budget. These abstract model proofs and trace replay checks do **not** verify parser/lowering correspondence, native heap allocators, OS syscall/page reclamation, Rust/LLVM or direct-ELF machine-code memory safety, or survival across abrupt host termination (crash, power loss, or host OOM). Keep those layers explicitly in the trusted base until corresponding lower-level proofs exist; see [ASSUMPTIONS.md](ASSUMPTIONS.md#m2-ownership-model-boundary).

## r7 and r9 assurance boundary (30 December 2026)

- **r7 direct ELF64 backend:** `crates/niyam-proof/src/elf64.rs` (`validate_direct_elf64`) independently rejects malformed ELF64 headers, bad `e_entry`, W^X segments, invalid `PT_GNU_STACK`, and budget overruns; `proofs/Native.lean` and `proofs/InputCompact.lean` prove both-branch decoded-byte lowering correspondence axiom-free (`matchLower_corresponds`, `lower_branch_both_paths`, `check_lowered_program`, `compact_plan_corresponds`, `compact_guard_both_paths`, `compact_guards_both_paths`, `compact_program_corresponds`). Remaining TCB: Linux kernel ELF loader, virtual memory and syscall ABI, CPU microarchitecture/ISA beyond modeled subsets, process `argv`/`envp` delivery, unmodeled wrapper setup/exit sequences (e.g., 43-byte constant-output adapter in `TINY_BACKEND.md`), and unproved Rust source lowering.
- **r9 execution and scalability:** `proofs/ExecutionGraph.lean` (pinned `propext`-only subset: 33 axiom-free + 20 `[propext]`-only), `proofs/CompilerDag.lean` (48 axiom-free), `proofs/NativeStream.lean` (50 axiom-free), and `proofs/OptimizationLaws.lean` (29 axiom-free) bound resources, reject cyclic/forged/quota-violating graphs, and prove worker-count-independent deterministic first-match semantics and ordered fault preservation. Remaining TCB: host Rust `std::thread` execution and bounded-channel schedulers, OS threads/affinity/NUMA/syscalls, real-socket E6 network fault/retry semantics, and any E4/E5 transformation not yet lowered to decoded machine bytes.
- **Workspace audit note:** All 6 crates under `crates/` enforce `[workspace.lints.rust] unsafe_code = "forbid"` with zero `unsafe` blocks, zero `#[allow]`/`#[expect]` suppressions, and zero external Cargo dependencies. `benchmarks/r9-scalability-p1.rs` and `benchmarks/r9_scalability_p1/` also enforce `#![forbid(unsafe_code)]` with zero `#[allow]` suppressions. Pre-existing standalone AI research scripts outside the Cargo workspace (`benchmarks/pack5-simd.rs`, `benchmarks/ternary-parallel.rs`, `benchmarks/ternary-sparse.rs`) contain `unsafe` AVX2/VNNI/VBMI intrinsics, and `pack5-simd.rs`, `ternary-sparse.rs`, and `ternary-transformer.rs` carry `#[allow(...)]` attributes.

## Build and interop

Use the reviewed dependency lock, pinned tools and CI checksum verification. Treat build scripts, procedural macros and native dependencies as separate authority decisions. Keep credentials out of artifacts, fixtures and logs. Default-deny foreign native linking and arbitrary shared pointers in verified mode. Classify future approved wrappers as proven, explicitly trusted, isolated or unsupported, and record their ABI, ownership, effects and resource bounds. Proposed isolation needs platform enforcement and review. See the [security model](../SECURITY_MODEL.md) and [Rust interop proposal](../RUST_INTEROP.md).

## Reporting

Record the revision, command, profile, model, checker version, evidence and open assumptions. Submit vulnerability details privately through a maintainer-approved channel. The public release disclosure channel remains to be established. Independent review and reproducible evidence are prerequisites for a production security designation. See the [root security model](../SECURITY_MODEL.md#reporting-and-review).
