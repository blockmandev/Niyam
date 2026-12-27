# Niyam compiler architecture — proposed

## Goals and boundaries

Rust implementation, Linux x86-64 first, Cargo workspace, independent formal model in Lean 4. Initial output is Rust source compiled by a pinned rustc toolchain. No resident proof runtime or required language compiler in the final application. Native size and compile-time claims require measurement. No custom verified optimizer, standard library, async or foreign bridge is implemented yet.

## Implementation status

The current syntax/core/eval/proof/cli slice adds axiom-free interval proof generation for numeric helper functions with U64 parameters. Lean verifies every helper over all inputs satisfying its precondition and separately verifies a closed main, including reached call guards. Each helper theorem is included in the final conjunctive program_ok certificate. Calls in main lower to argument bindings and a checked guard; helper-to-helper calls are not yet supported. The Rust interpreter proposes only a concrete main result, never the universal proof. Source lowering, tool selection, OS and constant-result Rust emitter remain trusted. See UNIVERSAL_PROOFS.md. Canonical typed IR, formal lowering correspondence and general modular calls remain pending.

The separate experimental M2.1 memory-check command lowers closed .nymem resource traces via niyam-ownership and checks the embedded Lean memory model through niyam-proof. It cannot generate native code or change the M1 strict pipeline. See MEMORY_PROTOTYPE.md.

The experimental tiny profile uses a separate safe-Rust direct ELF encoder for the same proved closed main result, plus Lean exact byte-count proof and byte regeneration on inspection. No runtime code for general computation, linker or external libraries; see TINY_BACKEND.md.

The experimental runtime profile separately lowers the proved closed source into a structured stack IR, checks the concrete IR result against the source witness in Lean, encodes native arithmetic/control flow and rechecks the byte budget. Machine encoding, stack layout and syscall adapter remain trusted. See RUNTIME_BACKEND.md.

The experimental native-checked profile adds an independent Lean decoder of actual emitted calculation bytes, with concrete stack-result agreement, generic arithmetic lemmas and bounded forward control-flow validation. Both structural paths must have valid instruction targets and compatible stack depths; only the concrete taken path has a result proof. The calculation boundary, ELF loader and output adapter remain trusted. See NATIVE_VERIFICATION.md.

## Pipeline

1. CLI loads source, validated config and a versioned dependency lock (dependencies omitted in v0.1).
2. Lexer/parser produce span-annotated AST or diagnostics. No code executes during parsing.
3. Resolver/type checker builds a canonical typed core IR, statically resolves calls, rejects cycles and invalid syntax/types.
4. Reference model defines precise evaluation and well-formedness. Formalization serializes the actual canonical program for proof checking.
5. Obligation generator emits definedness, safety, callee preconditions, postconditions and termination obligations. Proof search uses Lean tactics and optionally Z3; neither an AI response nor a bare SMT verdict is a certificate.
6. Independent checker validates proof terms with a pinned Lean kernel and reviewed axiom policy. Reject unknown/timeout/unsupported cases. Return structured checked coverage and model hashes, not just a boolean.
7. Rust emitter generates semantics-preserving code using checked operations until check removal is explicitly justified. Compile via pinned rustc/Cargo using argument arrays, clean build directories, and controlled environment. A runner exposes value separately from OS exit status; do not truncate U64 results into process codes. Any output adapter is trusted platform glue.
8. Emit executable and separate build manifest/certificate bundle with hashes of source, IR, proof terms, model, compiler, flags, target and binary. Binary hashes record provenance only; they cannot authenticate a mutable bundle. The Rust-backed verify command independently rebuilds regenerated Rust in a private directory and requires exact executable bytes. Rust and the system linker remain trusted; this is not a machine-code correctness proof.

```mermaid
flowchart TD
 A[Source] --> B[Parser and typed IR]
 B --> C[Formal model and obligations]
 C --> D[Proof search]
 D --> E[Independent proof checker]
 E -->|accepted| F[Rust emitter and rustc]
 E -->|rejected| G[Diagnostics]
 F --> H[Native executable and certificate bundle]
```

## Target workspace (create incrementally)

| Module | Responsibility |
|---|---|
| niyam-cli | check, build, run, verify, diagnostics |
| niyam-syntax | lexer, parser, AST and source spans |
| niyam-core | typed IR, resolver, type checking, canonical encoding |
| niyam-eval | checked reference interpreter |
| niyam-proof | generate obligations and search for proofs |
| niyam-verify | independent checker orchestration, axiom policy, proof manifest |
| niyam-codegen | Rust target and toolchain adapter |
| niyam-ownership | experimental closed resource-trace parsing and canonical handle lowering |
| niyam-effects | later: capabilities and state transitions |
| niyam-interop | later: Rust metadata and adapters |
| niyam-pkg | later: locked package resolution and artifact cache |
| proofs/ | Lean semantics, theorems and proof integration |
| tests/ | acceptance, negative, differential and adversarial fixtures |
| benchmarks/ | reproducible harness, raw results and report |

Do not create empty crates solely to match this table. Keep dependencies one-directional: syntax → core → evaluation/proof/codegen (arrows denote data flow, not import direction). The checker trusts neither codegen output nor solver claims. Do not make proof search a dependency of the executable.

## CLI design

niyam check <file> checks syntax, types and proof obligations; niyam build <file> emits an executable only after required proofs pass; niyam run <file> executes a verified build; niyam verify <bundle> rechecks available certificates and artifact hashes. Define exit 0 success, nonzero failure with machine-readable diagnostic code and source span when available. Failed verification must not leave a stale artifact that appears current. Build output stays in a temporary staging location before atomic publication.

## Caching and optimization

Cache keys include actual normalized IR, model/checker version, proof policy, dependency hashes, target and relevant flags. Revalidate certificates on cache reuse; corrupt/stale artifacts fail closed. Start with no custom optimizer. Later introduce versioned proof-preserving transformations, independent validation and incremental invalidation. Profiles minimal and performance change optimization, never bypass checks.

## Long-term backend

Investigate a verified typed IR and machine-code lowering (inspired by Rattle/CompCert), with translation validation as an intermediate milestone. Explicitly model arithmetic, calling convention, allocator and platform assumptions; refine the source theorem down to emitted bytes only when each link is proved. Rust and LLVM are trusted tools in the bootstrap phase.
