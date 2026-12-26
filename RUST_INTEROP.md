# Rust interoperability — proposed

Niyam prioritizes reuse of the Rust ecosystem, not automatic rewriting or universal compatibility. No Rust imports in v0.1. Establish the core proof semantics first.

## Bootstrap and packaging

The initial compiler emits Rust source, allowing supported wrappers to be compiled with Rust dependencies via Cargo. Cargo/rustc run during build, not when launching the finished native application. Pin versions, features, exact target and toolchain; record Cargo.lock and hashes. A precompiled dependency is reusable only when ABI, target, version and linkage are compatible. Arbitrary Rust binaries and rlibs do not have a universal stable ABI. Cross-toolchain binary interfaces should use explicit stable C-compatible ABI adapters when needed; no requirement to support C as a source language.

Illustrative future syntax (not final):
```niyam
import rust::serde
```
Illustrative CLI: niyam add serde --version <version>; generates a locked dependency entry and proposes an interface, never claims verification automatically.

## Interface generation

Use trusted Cargo metadata and explicit manifests/descriptors or reviewed signature extraction. Start with pure functions on U64/Bool and fixed-layout records; extend to tagged Result, byte slices with scoped borrows, and opaque resource handles. Generics, trait objects, lifetimes, async, callbacks, macros, panics/unwinding, allocator ownership, dynamic linking, thread affinity and platform-specific APIs require separately defined adapters. Reject unsupported interfaces rather than guessing semantics. Safe Rust interfaces alone do not prove arbitrary behavioral contracts, termination, leak freedom or effect absence.

For each exported function record exact crate/version/features/target, signature, marshalling, ownership transfer, lifetimes, pre/postconditions, error behavior, effects, determinism, termination/resource expectations, panic policy and trust classification. A contract must be proved, explicitly trusted, or enforced at the boundary where possible. Merely asserting an external contract as an axiom is not proof.

## Trust classes

| Class | Execution | Assurance |
|---|---|---|
| Proven | Direct link when theorem/model/ABI correspondence is checked | Only named verified properties under stated assumptions |
| Explicitly trusted | Direct link only under an explicit policy decision | Included in trusted-computing-base manifest; not verified by default |
| Isolated/unverified | Restricted native worker or supported WASM | Boundary and resource policies, not internal correctness |
| Unsupported | Rejected | None |

Default deny direct linking until policy is established. An isolated call may be nondeterministic; model reply/event data explicitly. Validate messages and outputs before admitting values to verified core. No arbitrary shared pointers. Copy data initially; zero-copy only under a proven or explicitly trusted representation/lifetime protocol. Define cancellation, errors, crashes and worker cleanup.

## Build-time risk

Review dependency graph, license, build scripts, procedural macros, compiler plugins and features. Treat arbitrary build-time execution as separate authority even when runtime is isolated. Pin artifacts and run untrusted build steps only in suitably restricted environments. Packaging can cache verified adapters but must invalidate when dependencies, contracts, compiler, ABI, target or proof policy change.

## Acceptance milestone

Integrate one deterministic pure Rust crate function via an explicit wrapper and compare against its reference contract. Exercise valid/invalid inputs, overflow, errors, panic boundaries, version mismatch, dependency changes, denial of unapproved permissions and worker failure. Display proof coverage and assumptions for every adapter. Expand to serialization, resource-owning libraries and async only after relevant semantic extensions. No promise of compatibility with every crate.
