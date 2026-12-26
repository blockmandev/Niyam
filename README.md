<img width="2172" height="724" alt="NIYAM_ Mathematics-first, proof-driven code" src="https://github.com/user-attachments/assets/1619fa72-6684-49ca-b9a1-70006087792e" />

# Niyam

**A language governed by mathematics.**

Niyam is a proposed native systems programming language for AI-assisted and human software development. Its design combines deterministic computations, mathematical contracts, explicit resource ownership, a small runtime, and access to existing Rust libraries.

**Status: M1 universal numeric-function prototype.** The strict path checks every supported numeric helper for all valid U64 parameter values, and a closed main including reached call contracts, with pinned Lean 4.19.0 before Rust 1.101.0 native emission. The first universal fragment supports interval-constrained +, -, * arithmetic. General functions, canonical typed IR, verified source lowering and machine code, and library interop remain pending. No released compiler, audit or performance claim.

**Experimental M2.1:** closed ownership traces can now be checked independently by Lean for valid resource transitions, bounded live payload bytes and final cleanup. See [memory prototype](MEMORY_PROTOTYPE.md). No native heap operations or changes to .nym syntax yet.

## Design principles

- **Defined behavior:** a pure computation has a unique specified result for every permitted input; total functions additionally prove termination. Effects are explicit.
- **Proof before execution:** strict builds reject unsupported constructs and undischarged proof obligations. An independent checker, not an AI model or solver's reported success, accepts proofs.
- **Resource accountability:** track allocation, borrows, transfers, and release; eventually prove cleanup for defined execution paths and resource bounds where required.
- **Rust ecosystem first:** use Cargo and audited interfaces, without rewriting the entire ecosystem or implicitly trusting arbitrary crates.
- **Native and small:** compile to native code via Rust initially; erase proof terms from runtime and avoid mandatory garbage collection.
- **Honest guarantees:** publish precisely what is verified, trusted, isolated, or unsupported. Determinism is not correctness, and no language can promise universal security.

## Universally checked function and native program

```niyam
fn add1(x: U64) -> U64
    requires x < 18446744073709551615
    ensures result == x + 1
{
    x + 1
}

fn main() -> U64 {
    add1(41)
}
```

The generated Lean theorem quantifies over all U64 inputs, not just the call at 41. Rejecting an unproved helper is mandatory even if main never calls it. Reached calls also check pre- and postconditions in the concrete source model.

Linux x86-64; install pinned Rust (rust-toolchain.toml), Lean 4.19.0 (proofs/lean-toolchain), GNU timeout and sha256sum. Set NIYAM_LEAN to the trusted Lean executable path if not on PATH.

```sh
cargo test --workspace --locked
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- check examples/universal_add.nym
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- run examples/universal_add.nym
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build examples/universal_add.nym
# Pass the printed bundle directory from build to verify:
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify target/niyam/build-...
```

The result is 42. Builds publish source, generated Lean theorem (including universal helper theorems), Rust constant-result emitter, native executable and SHA-256 provenance manifest. Verify replays the proof, regenerates expected text and checks hashes; it is not a native binary equivalence theorem or authenticated signature. The separate eval command is explicitly unverified. See [implementation status](IMPLEMENTATION.md), [proof model](proofs/README.md) and [universal subset specification](UNIVERSAL_PROOFS.md).

## First milestone

A minimal deterministic language of Boolean and bounded unsigned integer expressions, pure nonrecursive functions and contracts; a formal reference model; independently checked safety/correctness obligations; a first Rust backend; and reproducible positive and negative tests. Rust compilation is initially trusted, not formally verified.

## Project documents

- [Language specification](LANGUAGE_SPEC.md)
- [Compiler architecture](ARCHITECTURE.md)
- [Memory model](MEMORY_MODEL.md)
- [Experimental ownership checker](MEMORY_PROTOTYPE.md)
- [Security model](SECURITY_MODEL.md)
- [Rust interoperability](RUST_INTEROP.md)
- [Roadmap and gates](ROADMAP.md)
- [Agent and contributor rules](AGENTS.md)
- [Benchmark methodology](BENCHMARKS.md)

## Influences, not dependencies or endorsements

[Rattle](https://github.com/anthropics/rattle), [Lean 4](https://github.com/leanprover/lean4), [Verus](https://github.com/verus-lang/verus), [Z3](https://github.com/Z3Prover/z3), [Blood](https://github.com/anomalyco/blood), and Rust. Evaluate each project's licensing, maturity and compatibility before incorporating code.

## License

[Apache License 2.0](LICENSE).
