#![forbid(unsafe_code)]

mod ai;
mod commands;
mod compact;
mod execution_graph;
mod input;
mod input_loop;
mod native;
mod native_checked;
mod runtime;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod test_native;
mod tiny;
use std::{env, process::ExitCode};

/// Dispatch CLI subcommands for evaluation, strict verification, native builds,
/// and experimental profiles; called by `main`.
///
/// Topic: CLI command dispatch
fn execute() -> commands::CliResult<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    commands::dispatch(&args)
}

/// Process entry point printing any diagnostic to stderr and returning explicit exit status.
///
/// Topic: CLI command dispatch
fn main() -> ExitCode {
    match execute() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
