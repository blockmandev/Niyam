# Niyam security and verification model — proposed

Niyam is a research-oriented design, not a security-audited compiler. Never advertise 100% security, leak-free arbitrary Rust code, or end-to-end verified machine code without the corresponding proof and clearly stated assumptions.

## Threats

Untrusted source, erroneous AI-generated code/proofs, malformed certificates, compiler bugs, malicious packages/build scripts/proc macros, unsafe native dependencies, ambient OS authority, resource exhaustion, stale caches, dependency substitution, and compromised toolchains. Hardware/OS faults, side channels and denial-of-service cannot be assumed solved by memory safety.

## Verified and trusted computing base

| Layer | v0.1 status |
|---|---|
| Pure mathematical semantics and theorem statements | Proposed Lean model; verify properties against the model |
| Lean kernel, approved axioms and checker environment | Explicit trusted base; audit/pin |
| Parser, canonicalization, IR lowering and obligation plumbing | Initially trusted; test correspondence, later verify |
| Proof search, AI, external SMT solver | Untrusted; a valid independent proof is required |
| Rust emitter, rustc, linker and platform glue | Trusted, not verified |
| OS, processor, firmware, build environment | Trusted assumptions |
| Foreign libraries and their build-time code | Not supported in v0.1; later explicitly classified |

Prove claims at the exact modeled layer. Preserve a machine-readable manifest containing model, artifact and dependency identities, checked predicates, assumptions, proof coverage, trust classification and target. An independently checked certificate must not be mistaken for correctness of a source-to-IR transformation or binary until those links are verified.

## Fail closed

Strict mode: reject invalid, omitted, unsupported or stale proof obligations, missing/unapproved axioms, unapproved foreign dependencies and resource/capability violations. No `sorry`, admitted proposition, opaque unreviewed assumption or solver-only success. Review the theorem dependency axioms; publish the permitted policy and pin dependencies. Any future exploratory mode labels outputs as unverified and cannot produce strict certificates. No silent downgrade. Tests/fuzzing cannot substitute for proofs.

## Effects and capabilities (later)

Pure functions cannot access time, files, random sources, network or mutable global state. Effectful code exposes permissions and results. Environment/event trace and scheduling choices are explicit inputs for replay. Deny authority by default; capabilities must not be forgeable, escalated or inherited accidentally. Enforce boundaries in runtime/OS, not merely annotations.

Untrusted native code cannot safely share arbitrary pointers or process authority with the verified core. Use separate restricted process or an appropriate WASM sandbox, narrowly scoped messages, capabilities, memory/CPU/time quotas, no inherited secrets, validated inputs/outputs and termination/cleanup behavior. Select actual OS enforcement and test it per target. Sandbox and runtime are part of the trusted base; a sandbox is not a proof of library correctness.

## Build supply chain

Use lockfiles, pinned versions, hashes, offline/reproducible builds where possible, reviewed dependency allowlists, explicitly approved build scripts/proc macros, sanitized compiler environment, resource limits for parsing/solvers/builds, and no network/secret access for untrusted build code. Never execute a dependency simply to extract metadata without a trust decision. Verify cached artifacts and bind certificates to the specific source/IR/model and outputs. No secrets or access tokens in public files or logs.

## Reporting and review

Record known holes, unresolved assumptions, and scope of each theorem. Report vulnerabilities privately via maintainer-approved channel (to be defined before public release); do not publish sensitive exploit detail without coordination. A future production designation requires independent review, threat-model coverage, supply-chain controls and reproducible evidence. Security is a continuing process, not a one-time certificate.
