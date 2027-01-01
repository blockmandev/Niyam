# Existing stack

## Index

- Product and verification: current language and toolchain pins
- CI and benchmark tools: runner and comparison tools

## Product and verification

| Component | Pin and license evidence |
| --- | --- |
| Niyam | Rust edition 2024, six local workspace packages and no external Cargo packages per the [manifest](../Cargo.toml) and [lockfile](../Cargo.lock). [Apache-2.0](../LICENSE). |
| Rust, Cargo, rustfmt, Clippy | Rust 1.101.0, minimal profile with rustfmt and Clippy in the [toolchain file](../rust-toolchain.toml). Rust project licensing is generally MIT or Apache-2.0, with component exceptions in the [upstream policy](https://www.rust-lang.org/policies/licenses). |
| Lean | Lean 4.19.0 from the [proof pin](../proofs/lean-toolchain), Apache-2.0 per the [tagged upstream license](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE). CI checks the SHA-256 of its Linux distribution. |

## CI and benchmark tools

[CI](../.github/workflows/ci.yml) uses the Ubuntu 24.04 runner label and pins actions/checkout to `11bd71901bbe5b1630ceea73d27597364c9af683` ([MIT license at that revision](https://github.com/actions/checkout/blob/11bd71901bbe5b1630ceea73d27597364c9af683/LICENSE)). GNU timeout and sha256sum support the checked workflow. CI also uses shell, binutils and Python 3 without separate version pins. The [historical comparison recipe](../benchmarks/loop-comparison/README.md) specifies Python 3.9+, GCC/binutils and Zig 0.15.2 ([Zig upstream license](https://github.com/ziglang/zig/blob/0.15.2/LICENSE)). These are verification or comparison tools. This setup selects no new stack or visual design.
