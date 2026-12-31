//! Standalone portable P1 scalability benchmark and parity harness for Niyam track r9 (E1-E6).
//! Safe Rust only (`#![forbid(unsafe_code)]`), zero external crates, compiles cleanly with
//! `rustc --edition 2021 -O -D warnings benchmarks/r9-scalability-p1.rs` and `--test`.
#![forbid(unsafe_code)]

use std::env;

/// Shared r9 resource bounds, safe-Rust FIPS 180-4 SHA-256 helpers, and separated phase-timing types.
/// Callers: all sibling `r9_scalability_p1` submodules.
/// Related: `EXECUTION_GRAPH.md`, `NATIVE_STREAM.md`, `COMPILER_DAG.md`, `MATH_OPTIMIZATION.md`.
// Topic: r9 p1 bounds
#[path = "r9_scalability_p1/common.rs"]
mod common;

/// Workload A: bounded scalable first-match square-divisibility stream engine (E1/E3/E4).
/// Callers: `parity`, `runner`, `dist`, `tests`.
/// Related: `proofs/NativeStream.lean`, `proofs/ExecutionGraph.lean`.
// Topic: r9 stream engine
#[path = "r9_scalability_p1/stream.rs"]
mod stream;

/// Workload B1: source-bound typed scalar DAG audit and ordered-fault evaluation (E2/E4).
/// Callers: `parity`, `opt`, `tests`.
/// Related: `proofs/CompilerDag.lean`, `COMPILER_DAG.md`.
// Topic: r9 dag engine
#[path = "r9_scalability_p1/scalar_dag.rs"]
mod scalar_dag;

/// Workload B2: bounded Kahn execution DAG with persistent bounded-channel worker pool (E1/E4).
/// Callers: `parity`, `runner`, `tests`.
/// Related: `proofs/ExecutionGraph.lean`, `EXECUTION_GRAPH.md`.
// Topic: r9 dag engine
#[path = "r9_scalability_p1/dag.rs"]
mod dag;

/// Workload C: bounded E5 active optimization rewriter and parallel associative reduction.
/// Callers: `parity`, `runner`, `tests`.
/// Related: `proofs/OptimizationLaws.lean`.
// Topic: r9 opt engine
#[path = "r9_scalability_p1/opt.rs"]
mod opt;

/// Workload D: bounded E6 distributed partition-merge with SHA-256 receipts and backpressure.
/// Callers: `parity`, `runner`, `tests`.
/// Related: `proofs/ExecutionGraph.lean`, `EXECUTION_GRAPH.md`.
// Topic: r9 dist engine
#[path = "r9_scalability_p1/dist.rs"]
mod dist;

/// Mandatory pre-timing oracle-first parity checks and fail-closed negative rejection suite.
/// Callers: `runner::run_p1_suite`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 harness
#[path = "r9_scalability_p1/parity.rs"]
mod parity;

/// Portable host telemetry, unbiased P1 statistical estimators, and TSV/CSV/JSON report writers.
/// Callers: `runner`, `tests`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 telemetry
#[path = "r9_scalability_p1/report.rs"]
mod report;

/// CLI parser, deterministic interleaved warmup/sampling driver, and artifact orchestrator.
/// Callers: `main`, `tests`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 harness
#[path = "r9_scalability_p1/runner.rs"]
mod runner;

/// Unit and end-to-end parity tests compiled under `rustc --test`.
/// Callers: `rustc --edition 2021 -D warnings --test benchmarks/r9-scalability-p1.rs`.
/// Related: `common`, `stream`, `dag`, `opt`, `dist`, `parity`, `report`, `runner`.
// Topic: tests
#[cfg(test)]
#[path = "r9_scalability_p1/tests.rs"]
mod tests;

/// Program entrypoint parsing CLI arguments and executing the P1 parity and benchmark suite.
/// Reports invalid CLI input with exit code 2 and runtime/parity errors with exit code 1.
/// Callers: OS process entrypoint for `r9-scalability-p1`.
/// Related: `runner::parse_cli`, `runner::run_p1_suite`, `runner::usage_text`.
// Topic: r9 p1 harness
fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let cfg = match runner::parse_cli(&args) {
        Ok(Some(c)) => c,
        Ok(None) => {
            println!("{}", runner::usage_text());
            return;
        }
        Err(msg) => {
            eprintln!("E_CLI: {msg}\n{}", runner::usage_text());
            std::process::exit(2);
        }
    };
    if let Err(err) = runner::run_p1_suite(&cfg) {
        eprintln!("E_BENCH: {err}");
        std::process::exit(1);
    }
}
