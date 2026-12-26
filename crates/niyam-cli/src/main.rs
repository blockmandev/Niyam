mod native;
mod tiny;
use std::{env, path::Path, process::ExitCode};

fn execute() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-tiny" || cmd == "verify-tiny")
    {
        if args.len() != 3 {
            return Err(
                "E_USAGE: niyam build-tiny <file> <max-bytes> | verify-tiny <bundle> <max-bytes>"
                    .into(),
            );
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-tiny" {
            tiny::verify(path, budget)?;
            eprintln!(
                "PASS: source and byte-count proofs, exact regenerated ELF and recorded hashes; instruction semantics not formally verified"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_source(&source)?;
            let bundle = tiny::build(&proof, budget)?;
            eprintln!(
                "PASS: source and byte-count proofs (trusted direct ELF emitter): {} bytes",
                std::fs::metadata(bundle.join("program"))?.len()
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args.len() != 2 {
        return Err("E_USAGE: niyam eval <file> | check <file> | build <file> | run <file> | verify <bundle> | memory-check <file> | build-tiny <file> <max-bytes> | verify-tiny <bundle> <max-bytes>".into());
    }
    let path = Path::new(&args[1]);
    if args[0] == "verify" {
        native::verify(path)?;
        eprintln!(
            "PASS: source-model proof replay and recorded artifact hashes; native machine code not verified"
        );
        return Ok(());
    }
    let source = native::read_source(path, 65_536)?;
    match args[0].to_str() {
        Some("memory-check") => {
            niyam_proof::check_memory_source(&source)?;
            println!(
                "PASS: Lean checked abstract ownership trace, prefix budget and final cleanup (no axioms; no native execution)"
            );
        }
        Some("eval") => {
            let program = niyam_core::check(niyam_syntax::parse(&source)?, true)?;
            let result = niyam_eval::evaluate_main(&program)?;
            eprintln!("UNVERIFIED: reference evaluation only (no proof certificate)");
            println!("{result}");
        }
        Some("check" | "build" | "run") => {
            let proof = niyam_proof::check_source(&source)?;
            eprintln!("PASS: Lean checked main and all universal helper obligations (no axioms)");
            if args[0] == "check" {
                println!("{}", proof.value());
            } else {
                let bundle = native::build(&proof)?;
                eprintln!(
                    "Built via trusted Rust backend (machine code not formally verified): {}",
                    bundle.display()
                );
                if args[0] == "run" {
                    native::run(&bundle)?;
                } else {
                    println!("{}", bundle.display());
                }
            }
        }
        _ => return Err("E_USAGE: unknown command".into()),
    }
    Ok(())
}
fn main() -> ExitCode {
    match execute() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
