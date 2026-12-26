# Niyam

**A language governed by mathematics.**

Niyam is a proposed native systems programming language for AI-assisted and human software development. Its design combines deterministic computations, mathematical contracts, explicit resource ownership, a small runtime, and access to existing Rust libraries.

**Status: M1 reference-evaluator prototype.** The initial contract-free Rust subset evaluates pure U64/Bool programs with checked arithmetic and static name/type/call-cycle checks. A separate Lean closed-expression model is available; it is not yet linked to the Rust AST. No verified native build, released compiler, audited runtime, measured performance result or end-to-end security proof exists.

## Design principles

- **Defined behavior:** a pure computation has a unique specified result for every permitted input; total functions additionally prove termination. Effects are explicit.
- **Proof before execution:** strict builds reject unsupported constructs and undischarged proof obligations. An independent checker, not an AI model or solver's reported success, accepts proofs.
- **Resource accountability:** track allocation, borrows, transfers, and release; eventually prove cleanup for defined execution paths and resource bounds where required.
- **Rust ecosystem first:** use Cargo and audited interfaces, without rewriting the entire ecosystem or implicitly trusting arbitrary crates.
- **Native and small:** compile to native code via Rust initially; erase proof terms from runtime and avoid mandatory garbage collection.
- **Honest guarantees:** publish precisely what is verified, trusted, isolated, or unsupported. Determinism is not correctness, and no language can promise universal security.

## Illustrative v0.1 program

```niyam
fn square(x: U64) -> U64
    requires x <= 4294967295
    ensures result == x * x
{
    x * x
}

fn main() -> U64 {
    square(5)
}
```

The contract syntax above remains illustrative and is currently rejected. The intended result is 25. In strict mode the precondition and overflow obligations must be discharged; proof and specification arithmetic is mathematical, while executable U64 arithmetic is explicitly bounded. This example is not executable yet.

## Try the prototype

Install the pinned Rust toolchain (see rust-toolchain.toml), then run:

```sh
cargo test --workspace --locked
cargo run --locked -p niyam-cli -- eval examples/square.nym
```

The evaluator prints 25 and an UNVERIFIED notice. The strict check/build/run/verify commands fail closed until source-bound proof validation is implemented. See [implementation status](IMPLEMENTATION.md) and [the Lean model](proofs/README.md).

## First milestone

A minimal deterministic language of Boolean and bounded unsigned integer expressions, pure nonrecursive functions and contracts; a formal reference model; independently checked safety/correctness obligations; a first Rust backend; and reproducible positive and negative tests. Rust compilation is initially trusted, not formally verified.

## Project documents

- [Language specification](LANGUAGE_SPEC.md)
- [Compiler architecture](ARCHITECTURE.md)
- [Memory model](MEMORY_MODEL.md)
- [Security model](SECURITY_MODEL.md)
- [Rust interoperability](RUST_INTEROP.md)
- [Roadmap and gates](ROADMAP.md)
- [Agent and contributor rules](AGENTS.md)
- [Benchmark methodology](BENCHMARKS.md)

## Influences, not dependencies or endorsements

[Rattle](https://github.com/anthropics/rattle), [Lean 4](https://github.com/leanprover/lean4), [Verus](https://github.com/verus-lang/verus), [Z3](https://github.com/Z3Prover/z3), [Blood](https://github.com/anomalyco/blood), and Rust. Evaluate each project's licensing, maturity and compatibility before incorporating code.

## License

[Apache License 2.0](LICENSE).
