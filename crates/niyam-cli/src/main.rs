mod ai;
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
use std::{env, path::Path, process::ExitCode};

fn execute() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args
        .first()
        .is_some_and(|cmd| cmd == "ai-build" || cmd == "ai-verify" || cmd == "ai-reference")
    {
        if args[0] == "ai-reference" && args.len() == 2 {
            ai::run_reference(Path::new(&args[1]))?;
        } else if args.len() == 3 && args[0] != "ai-reference" {
            let budget = tiny::budget(&args[2])?;
            if args[0] == "ai-build" {
                println!("{}", ai::build(Path::new(&args[1]), budget)?.display());
            } else {
                ai::verify(Path::new(&args[1]), budget)?;
                eprintln!(
                    "CHECKED: AI1 abstract arithmetic and exact regenerated ELF; CPU/ABI trusted, standard Lean axioms"
                );
            }
        } else {
            return Err("E_USAGE: niyam ai-build <source> <max-bytes> | ai-verify <bundle> <max-bytes> | ai-reference <source>".into());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-stream-machine" || cmd == "verify-stream-machine")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam ai-build <source> <max-bytes> | ai-verify <bundle> <max-bytes> | ai-reference <source> | build-stream-machine <file> <max-bytes> | verify-stream-machine <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-stream-machine" {
            input_loop::verify_stream(path, budget)?;
            eprintln!(
                "PASS: decoded register-stream block model, first-match/termination and word bounds; exact regenerated ELF; decoded decimal I/O; CPU/source/region/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_native_stream(&source)?;
            let bundle = input_loop::build_stream(&proof, budget)?;
            eprintln!(
                "PASS: decoded register-stream block model, first-match/termination and word bounds; exact size; decoded decimal I/O; CPU/source/region/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "dag-check" || cmd == "dag-eval")
    {
        let checking = args[0] == "dag-check";
        if args.len() < 2 || (checking && args.len() != 2) {
            return Err(
                "E_USAGE: niyam dag-check <file.nym> | dag-eval <file.nym> [scalar args...]".into(),
            );
        }
        let source = native::read_source(Path::new(&args[1]), 65_536)?;
        if checking {
            let plan = niyam_proof::check_compiler_dag(&source)?;
            eprintln!(
                "PASS: exact stack-lowered typed DAG and independent Lean rank, type and fault-edge audit; source/stack lowering trusted"
            );
            print!("{plan}");
        } else {
            let inputs = args[2..]
                .iter()
                .map(|arg| {
                    arg.to_str()
                        .map(str::to_owned)
                        .ok_or("E_DAG_INPUT: invalid UTF-8")
                })
                .collect::<Result<Vec<_>, _>>()?;
            let result = niyam_proof::execute_compiler_dag(&source, &inputs)?;
            eprintln!(
                "PASS: exact typed DAG and concrete input/outcome replay against Lean stack and graph models; host execution/source lowering trusted"
            );
            println!("{result}");
        }
        return Ok(());
    }
    if args.first().is_some_and(|cmd| cmd == "dag-run") {
        if args.len() != 2 {
            return Err("E_USAGE: niyam dag-run <file.nydag>".into());
        }
        let source = native::read_source(Path::new(&args[1]), 8 * 1024 * 1024)?;
        let graph = execution_graph::Graph::parse(&source)?;
        let plan = graph.execute()?;
        eprintln!(
            "CHECKED: host DAG permutation and dependency replay; {} nodes, {} edges; not native proof-certified",
            plan.order.len(),
            graph.edge_count()
        );
        for id in plan.order {
            println!("{id}\t{}\t{}", plan.levels[id], plan.values[id]);
        }
        return Ok(());
    }
    if args.first().is_some_and(|cmd| cmd == "stream-square") {
        if args.len() != 5 {
            return Err(
                "E_USAGE: niyam stream-square <lo> <hi> <divisor> <workers|symbolic|auto>".into(),
            );
        }
        let number = |i: usize| -> Result<u64, Box<dyn std::error::Error>> {
            Ok(args[i].to_str().ok_or("E_STREAM: invalid UTF-8")?.parse()?)
        };
        let (lo, hi, divisor) = (number(1)?, number(2)?, number(3)?);
        let result = if args[4] == "symbolic" {
            if divisor != 9999 {
                return Err("E_STREAM: symbolic currently supports divisor 9999 only".into());
            }
            execution_graph::symbolic_square_9999(lo, hi)?
        } else if args[4] == "auto" {
            if divisor == 9999 {
                execution_graph::symbolic_square_9999(lo, hi)?
            } else {
                let workers = std::thread::available_parallelism()
                    .map_or(1, std::num::NonZeroUsize::get)
                    .min(64);
                execution_graph::stream_square(lo, hi, divisor, workers)?
            }
        } else {
            execution_graph::stream_square(lo, hi, divisor, usize::try_from(number(4)?)?)?
        };
        eprintln!(
            "HOST PROTOTYPE: workers={} tested={}; not native proof-certified",
            result.workers, result.tested
        );
        match result.root {
            Some(n) => println!("{}", n * n),
            None => println!("none"),
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-heap-machine" || cmd == "verify-heap-machine")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam build-heap-machine <file> <max-bytes> | verify-heap-machine <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-heap-machine" {
            input_loop::verify_heap_machine(path, budget)?;
            eprintln!(
                "PASS: decoded heap ABI-block ownership, access and release-outcome model; exact regenerated ELF; decoded decimal I/O; kernel/CPU, source/region and ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_heap(&source)?;
            let bundle = input_loop::build_heap_machine(&proof, budget)?;
            eprintln!(
                "PASS: decoded heap ABI-block ownership, access and release-outcome model; exact size; decoded decimal I/O; kernel/CPU, source/region and ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-frame-machine" || cmd == "verify-frame-machine")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam build-frame-machine <file> <max-bytes> | verify-frame-machine <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-frame-machine" {
            input_loop::verify_frame_machine(path, budget)?;
            eprintln!(
                "PASS: decoded frame-core model lease validation, access safety, result and frame cleanup; exact regenerated ELF; decoded decimal I/O; source/region and CPU/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_frame(&source)?;
            let bundle = input_loop::build_frame_machine(&proof, budget)?;
            eprintln!(
                "PASS: decoded frame-core model lease validation, access safety, result and frame cleanup; exact size; decoded decimal I/O; source/region and CPU/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-stack-machine" || cmd == "verify-stack-machine")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam build-stack-machine <file> <max-bytes> | verify-stack-machine <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-stack-machine" {
            input_loop::verify_stack_machine(path, budget)?;
            eprintln!(
                "PASS: decoded stack-core model access safety, result and frame cleanup; exact regenerated ELF; decoded decimal I/O; source/region and CPU/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_stack(&source)?;
            let bundle = input_loop::build_stack_machine(&proof, budget)?;
            eprintln!(
                "PASS: decoded stack-core model access safety, result and frame cleanup; exact size; decoded decimal I/O; source/region and CPU/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-while-machine" || cmd == "verify-while-machine")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam build-while-machine <file> <max-bytes> | verify-while-machine <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-while-machine" {
            input_loop::verify_while_machine(path, budget)?;
            eprintln!(
                "PASS: decoded instruction-model termination, result and RSP preservation; exact regenerated ELF; decoded decimal I/O; region/source bridge and CPU/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_while(&source)?;
            let bundle = input_loop::build_while_machine(&proof, budget)?;
            eprintln!(
                "PASS: decoded instruction-model termination, result and RSP preservation; exact size; decoded decimal I/O; region/source bridge and CPU/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-while" || cmd == "verify-while")
    {
        if args.len() != 3 {
            return Err(
                "E_USAGE: niyam build-while <file> <max-bytes> | verify-while <bundle> <max-bytes>"
                    .into(),
            );
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-while" {
            input_loop::verify_while(path, budget)?;
            eprintln!(
                "PASS: abstract termination and decoded loop core, exact regenerated ELF; decoded decimal I/O; native source bridge, core semantics and CPU/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_while(&source)?;
            let bundle = input_loop::build_while(&proof, budget)?;
            eprintln!(
                "PASS: abstract termination and decoded loop core, exact size; decoded decimal I/O; native source bridge, core semantics and CPU/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-pair-loop" || cmd == "verify-pair-loop")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam build-pair-loop <file> <max-bytes> | verify-pair-loop <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-pair-loop" {
            input_loop::verify_pair(path, budget)?;
            eprintln!(
                "PASS: pair conservation, abstract checked loop, exact count and regenerated ELF; decoded decimal I/O; native encoder and CPU/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_pair_loop(&source)?;
            let bundle = input_loop::build_pair(&proof, budget)?;
            eprintln!(
                "PASS: pair conservation, abstract checked loop and exact size; decoded decimal I/O; native encoder and CPU/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-custom-loop" || cmd == "verify-custom-loop")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam build-custom-loop <file> <max-bytes> | verify-custom-loop <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-custom-loop" {
            input_loop::verify_custom(path, budget)?;
            eprintln!(
                "PASS: custom invariant and abstract checked loop replay, exact count and regenerated ELF; decoded decimal I/O; native encoder and CPU/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_custom_loop(&source)?;
            let bundle = input_loop::build_custom(&proof, budget)?;
            eprintln!(
                "PASS: custom invariant, abstract checked loop and exact size; decoded decimal I/O; native encoder and CPU/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "build-input-loop" || cmd == "verify-input-loop")
    {
        if args.len() != 3 {
            return Err("E_USAGE: niyam build-input-loop <file> <max-bytes> | verify-input-loop <bundle> <max-bytes>".into());
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-input-loop" {
            input_loop::verify(path, budget)?;
            eprintln!(
                "PASS: universal abstract loop safety, exact count, source agreement, size and regenerated ELF; encoder and admission guards trusted; decoded decimal I/O, CPU/ABI trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_loop(&source)?;
            let bundle = input_loop::build(&proof, budget)?;
            eprintln!(
                "PASS: universal abstract loop safety, exact count, source agreement and size; encoder and admission guards trusted; decoded decimal I/O, CPU/ABI trusted"
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args.first().is_some_and(|cmd| {
        cmd == "build-input"
            || cmd == "verify-input"
            || cmd == "build-input-opt"
            || cmd == "verify-input-opt"
            || cmd == "build-input-rewrite"
            || cmd == "verify-input-rewrite"
            || cmd == "build-input-compact"
            || cmd == "verify-input-compact"
    }) {
        if args.len() != 3 {
            return Err(
                "E_USAGE: niyam build-input <file> <max-bytes> | verify-input <bundle> <max-bytes> | build-input-opt <file> <max-bytes> | verify-input-opt <bundle> <max-bytes> | build-input-rewrite <file> <max-bytes> | verify-input-rewrite <bundle> <max-bytes> | build-input-compact <file> <max-bytes> | verify-input-compact <bundle> <max-bytes>"
                    .into(),
            );
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-input-compact" {
            input::verify_compact(path, budget)?;
            eprintln!(
                "PASS: universal source, rewrite, selected abstract word plan and size proofs; exact regenerated compact ELF; encoder and admission guards trusted; decoded decimal I/O, CPU/ABI trusted"
            );
        } else if args[0] == "build-input-compact" {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_compact_input(&source)?;
            let bundle = input::build_compact(&proof, budget)?;
            eprintln!(
                "PASS: universal source, rewrite, selected abstract word plan and size proofs; encoder and admission guards trusted; decoded decimal I/O, CPU/ABI trusted: {} bytes",
                std::fs::metadata(bundle.join("program"))?.len()
            );
            println!("{}", bundle.display());
        } else if args[0] == "verify-input-rewrite" {
            input::verify_rewritten(path, budget)?;
            eprintln!(
                "PASS: universal source, arithmetic rewrite, stack-body, no-carry and size proofs; exact regenerated ELF; admission guards, adapters and encoder trusted"
            );
        } else if args[0] == "build-input-rewrite" {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_rewritten_input(&source)?;
            let bundle = input::build_rewritten(&proof, budget)?;
            eprintln!(
                "PASS: universal source, arithmetic rewrite, stack-body, no-carry and size proofs; admission guards, adapters and encoder trusted: {} bytes",
                std::fs::metadata(bundle.join("program"))?.len()
            );
            println!("{}", bundle.display());
        } else if args[0] == "verify-input-opt" {
            input::verify_opt(path, budget)?;
            eprintln!(
                "PASS: universal source, stack-body, no-carry and size proofs; exact regenerated ELF; admission guards, adapters and encoder trusted"
            );
        } else if args[0] == "build-input-opt" {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_optimized_input(&source)?;
            let bundle = input::build_opt(&proof, budget)?;
            eprintln!(
                "PASS: universal source, stack-body, no-carry and size proofs; admission guards, adapters and encoder trusted: {} bytes",
                std::fs::metadata(bundle.join("program"))?.len()
            );
            println!("{}", bundle.display());
        } else if args[0] == "verify-input" {
            input::verify(path, budget)?;
            eprintln!(
                "PASS: universal source, stack-body and size proofs, exact regenerated ELF; input adapter and native encoder trusted"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_input(&source)?;
            let bundle = input::build(&proof, budget)?;
            eprintln!(
                "PASS: universal source, stack-body and size proofs; input adapter and native encoder trusted: {} bytes",
                std::fs::metadata(bundle.join("program"))?.len()
            );
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args.first().is_some_and(|cmd| {
        cmd == "build-tiny"
            || cmd == "verify-tiny"
            || cmd == "build-runtime"
            || cmd == "verify-runtime"
            || cmd == "build-native-checked"
            || cmd == "verify-native-checked"
    }) {
        if args.len() != 3 {
            return Err(
                "E_USAGE: niyam build-tiny <file> <max-bytes> | verify-tiny <bundle> <max-bytes> | build-runtime <file> <max-bytes> | verify-runtime <bundle> <max-bytes> | build-native-checked <file> <max-bytes> | verify-native-checked <bundle> <max-bytes>"
                    .into(),
            );
        }
        let path = Path::new(&args[1]);
        let budget = tiny::budget(&args[2])?;
        if args[0] == "verify-native-checked" {
            native_checked::verify(path, budget)?;
            eprintln!(
                "PASS: source, stack, decoded native calculation and size proofs; output adapter trusted"
            );
        } else if args[0] == "verify-runtime" {
            runtime::verify(path, budget)?;
            eprintln!(
                "PASS: source, stack-result and size proofs; exact regenerated bytes (x86 encoder trusted)"
            );
        } else if args[0] == "verify-tiny" {
            tiny::verify(path, budget)?;
            eprintln!(
                "PASS: source and byte-count proofs, exact regenerated ELF and recorded hashes; instruction semantics not formally verified"
            );
        } else {
            let source = native::read_source(path, 65_536)?;
            let proof = niyam_proof::check_source(&source)?;
            let bundle = if args[0] == "build-native-checked" {
                native_checked::build(&proof, budget)?
            } else if args[0] == "build-runtime" {
                runtime::build(&proof, budget)?
            } else {
                tiny::build(&proof, budget)?
            };
            let size = std::fs::metadata(bundle.join("program"))?.len();
            if args[0] == "build-native-checked" {
                eprintln!(
                    "PASS: source, stack, decoded native calculation and size proofs; output adapter trusted: {size} bytes"
                );
            } else {
                eprintln!(
                    "PASS: required source and backend proofs (trusted direct ELF emitter): {size} bytes"
                );
            }
            println!("{}", bundle.display());
        }
        return Ok(());
    }
    if args.len() != 2 {
        return Err("E_USAGE: niyam ai-build <source> <max-bytes> | ai-verify <bundle> <max-bytes> | ai-reference <source> | build-stream-machine <file> <max-bytes> | verify-stream-machine <bundle> <max-bytes> | dag-check <file.nym> | dag-eval <file.nym> [scalar args...] | dag-run <file.nydag> | stream-square <lo> <hi> <divisor> <workers|symbolic|auto> | build-heap-machine <file> <max-bytes> | verify-heap-machine <bundle> <max-bytes> | build-frame-machine <file> <max-bytes> | verify-frame-machine <bundle> <max-bytes> | build-stack-machine <file> <max-bytes> | verify-stack-machine <bundle> <max-bytes> | build-while-machine <file> <max-bytes> | verify-while-machine <bundle> <max-bytes> | build-while <file> <max-bytes> | verify-while <bundle> <max-bytes> | build-pair-loop <file> <max-bytes> | verify-pair-loop <bundle> <max-bytes> | build-custom-loop <file> <max-bytes> | verify-custom-loop <bundle> <max-bytes> | build-input-loop <file> <max-bytes> | verify-input-loop <bundle> <max-bytes> | eval <file> | check <file> | build <file> | run <file> | verify <bundle> | memory-check <file> | build-input <file> <max-bytes> | verify-input <bundle> <max-bytes> | build-input-opt <file> <max-bytes> | verify-input-opt <bundle> <max-bytes> | build-input-rewrite <file> <max-bytes> | verify-input-rewrite <bundle> <max-bytes> | build-input-compact <file> <max-bytes> | verify-input-compact <bundle> <max-bytes> | build-tiny <file> <max-bytes> | verify-tiny <bundle> <max-bytes> | build-runtime <file> <max-bytes> | verify-runtime <bundle> <max-bytes> | build-native-checked <file> <max-bytes> | verify-native-checked <bundle> <max-bytes>".into());
    }
    let path = Path::new(&args[1]);
    if args[0] == "verify" {
        native::verify(path)?;
        eprintln!(
            "PASS: source-model proof replay, exact rebuilt executable and recorded hashes; Rust compiler/linker trusted"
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
