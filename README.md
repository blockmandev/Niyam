<img width="2172" height="724" alt="NIYAM_ Mathematics-first, proof-driven code" src="https://github.com/user-attachments/assets/1619fa72-6684-49ca-b9a1-70006087792e" />

# Niyam

**A language governed by mathematics.**

Niyam is a proposed native systems programming language for AI-assisted and human software development. Its design combines deterministic computations, mathematical contracts, explicit resource ownership, a small runtime, and access to existing Rust libraries.

**Status: M1 closed-program proof and native-build prototype.** The strict path checks the lowered model of a single zero-argument main in pinned Lean 4.19.0 before emitting a native program using Rust 1.101.0. The parser, lowering and native emitter are trusted; the resulting binary is not formally verified. Parameterized/helper functions, general-purpose contracts, and library verification remain pending. No released compiler, audit or performance claim.

## Design principles

- **Defined behavior:** a pure computation has a unique specified result for every permitted input; total functions additionally prove termination. Effects are explicit.
- **Proof before execution:** strict builds reject unsupported constructs and undischarged proof obligations. An independent checker, not an AI model or solver's reported success, accepts proofs.
- **Resource accountability:** track allocation, borrows, transfers, and release; eventually prove cleanup for defined execution paths and resource bounds where required.
- **Rust ecosystem first:** use Cargo and audited interfaces, without rewriting the entire ecosystem or implicitly trusting arbitrary crates.
- **Native and small:** compile to native code via Rust initially; erase proof terms from runtime and avoid mandatory garbage collection.
- **Honest guarantees:** publish precisely what is verified, trusted, isolated, or unsupported. Determinism is not correctness, and no language can promise universal security.

## First checked native program

```niyam
fn main() -> U64
    requires true
    ensures result == 42
{
    let x = 6;
    x * 7
}
```

Linux x86-64; install pinned Rust (rust-toolchain.toml), Lean 4.19.0 (proofs/lean-toolchain), GNU timeout and sha256sum. Set NIYAM_LEAN to the trusted Lean executable path if not on PATH.

```sh
cargo test --workspace --locked
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- check examples/verified_main.nym
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- run examples/verified_main.nym
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- build examples/verified_main.nym
# Pass the printed bundle directory from build to verify:
NIYAM_LEAN=/path/to/lean cargo run --locked -p niyam-cli -- verify target/niyam/build-...
```

The expected result is 42, with the checked-model scope printed separately. Builds publish a unique bundle containing source, generated Lean theorem, Rust emitter output, native executable and SHA-256 provenance manifest. Verify replays the proof, regenerates the expected proof/emitter text and checks recorded hashes; it is not a proof of native binary equivalence or an authenticated signature. The separate `eval` command supports contract-free helper functions as an explicitly UNVERIFIED interpreter only.

See [implementation status](IMPLEMENTATION.md) and [proof model](proofs/README.md).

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
