mod native;
use std::{env, path::Path, process::ExitCode};

fn execute() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() != 2 {
        return Err("E_USAGE: niyam eval <file> | check <file> | build <file> | run <file> | verify <bundle>".into());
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
        Some("eval") => {
            let program = niyam_core::check(niyam_syntax::parse(&source)?, true)?;
            let result = niyam_eval::evaluate_main(&program)?;
            eprintln!("UNVERIFIED: reference evaluation only (no proof certificate)");
            println!("{result}");
        }
        Some("check" | "build" | "run") => {
            let proof = niyam_proof::check_source(&source)?;
            eprintln!(
                "PASS: Lean checked the closed source-model result and contracts (no axioms)"
            );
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
