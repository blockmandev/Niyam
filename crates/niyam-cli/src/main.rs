use std::{env, fs, io::Read, process::ExitCode};

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() != 2 {
        eprintln!(
            "usage: niyam eval <file> | check <file> | build <file> | run <file> | verify <bundle>"
        );
        return ExitCode::FAILURE;
    }
    match args[0].to_str() {
        Some("check" | "build" | "run" | "verify") => {
            eprintln!(
                "E_PROOF_UNAVAILABLE: strict proof integration is not implemented; no verified output or executable produced"
            );
            return ExitCode::FAILURE;
        }
        Some("eval") => {}
        _ => {
            eprintln!("E_USAGE: unknown command");
            return ExitCode::FAILURE;
        }
    }
    // Host limit: avoid unbounded reads, even if the file changes while opened.
    let mut source = String::new();
    if let Err(e) =
        fs::File::open(&args[1]).and_then(|file| file.take(65_537).read_to_string(&mut source))
    {
        eprintln!("E_IO: {e}");
        return ExitCode::FAILURE;
    }
    let result = niyam_syntax::parse(&source)
        .and_then(|program| niyam_core::check(program, true))
        .and_then(|program| niyam_eval::evaluate_main(&program));
    match result {
        Ok(v) => {
            eprintln!("UNVERIFIED: reference evaluation only (no proof certificate)");
            println!("{v}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
