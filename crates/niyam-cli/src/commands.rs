use crate::{ai, execution_graph, input, input_loop, native, native_checked, runtime, tiny};
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
};

/// Result alias shared by CLI subcommand handlers.
///
/// Topic: CLI command dispatch
pub(crate) type CliResult<T> = Result<T, Box<dyn std::error::Error>>;

/// Maximum accepted source file size in bytes for standard CLI commands.
///
/// Topic: CLI command dispatch
const MAX_SOURCE_BYTES: u64 = 65_536;

/// Usage string shared by the `build-input*` / `verify-input*` subcommand family.
///
/// Topic: CLI command dispatch
const INPUT_USAGE: &str = "E_USAGE: niyam build-input <file> <max-bytes> | verify-input <bundle> <max-bytes> | build-input-opt <file> <max-bytes> | verify-input-opt <bundle> <max-bytes> | build-input-rewrite <file> <max-bytes> | verify-input-rewrite <bundle> <max-bytes> | build-input-compact <file> <max-bytes> | verify-input-compact <bundle> <max-bytes>";

/// Usage string shared by the `build-tiny`, `build-runtime`, and `build-native-checked` families.
///
/// Topic: CLI command dispatch
const TINY_USAGE: &str = "E_USAGE: niyam build-tiny <file> <max-bytes> | verify-tiny <bundle> <max-bytes> | build-runtime <file> <max-bytes> | verify-runtime <bundle> <max-bytes> | build-native-checked <file> <max-bytes> | verify-native-checked <bundle> <max-bytes>";

/// Top-level CLI usage banner returned when no subcommand matches with valid arity.
///
/// Topic: CLI command dispatch
const ALL_USAGE: &str = "E_USAGE: niyam ai-build <source> <max-bytes> | ai-verify <bundle> <max-bytes> | ai-reference <source> | build-stream-machine <file> <max-bytes> | verify-stream-machine <bundle> <max-bytes> | dag-check <file.nym> | dag-eval <file.nym> [scalar args...] | dag-run <file.nydag> [workers] | stream-square <lo> <hi> <divisor> <workers|symbolic|auto> | stream-partition <lo> <hi> <divisor> <partitions> | r9-certify <exec-graph|dag|stream|opt> | build-heap-machine <file> <max-bytes> | verify-heap-machine <bundle> <max-bytes> | build-frame-machine <file> <max-bytes> | verify-frame-machine <bundle> <max-bytes> | build-stack-machine <file> <max-bytes> | verify-stack-machine <bundle> <max-bytes> | build-while-machine <file> <max-bytes> | verify-while-machine <bundle> <max-bytes> | build-while <file> <max-bytes> | verify-while <bundle> <max-bytes> | build-pair-loop <file> <max-bytes> | verify-pair-loop <bundle> <max-bytes> | build-custom-loop <file> <max-bytes> | verify-custom-loop <bundle> <max-bytes> | build-input-loop <file> <max-bytes> | verify-input-loop <bundle> <max-bytes> | eval <file> | check <file> | build <file> | run <file> | verify <bundle> | memory-check <file> | build-input <file> <max-bytes> | verify-input <bundle> <max-bytes> | build-input-opt <file> <max-bytes> | verify-input-opt <bundle> <max-bytes> | build-input-rewrite <file> <max-bytes> | verify-input-rewrite <bundle> <max-bytes> | build-input-compact <file> <max-bytes> | verify-input-compact <bundle> <max-bytes> | build-tiny <file> <max-bytes> | verify-tiny <bundle> <max-bytes> | build-runtime <file> <max-bytes> | verify-runtime <bundle> <max-bytes> | build-native-checked <file> <max-bytes> | verify-native-checked <bundle> <max-bytes>";

/// Declarative descriptor for a paired `<build-*> / <verify-*> <path> <max-bytes>` command.
///
/// Consumed by `try_bundle_command` to keep CLI subcommand dispatch concise and uniform.
///
/// Topic: CLI command dispatch
struct BundleSpec {
    build_cmd: &'static str,
    verify_cmd: &'static str,
    usage: &'static str,
    build_msg: &'static str,
    verify_msg: &'static str,
    print_size: bool,
    build_fn: fn(&Path, u64) -> CliResult<PathBuf>,
    verify_fn: fn(&Path, u64) -> CliResult<()>,
}

/// Paired machine/loop/input/direct-ELF bundle subcommand registry.
///
/// Topic: CLI command dispatch
const BUNDLE_SPECS: &[BundleSpec] = &[
    BundleSpec {
        build_cmd: "build-stream-machine",
        verify_cmd: "verify-stream-machine",
        usage: "E_USAGE: niyam ai-build <source> <max-bytes> | ai-verify <bundle> <max-bytes> | ai-reference <source> | build-stream-machine <file> <max-bytes> | verify-stream-machine <bundle> <max-bytes>",
        build_msg: "PASS: decoded register-stream block model, first-match/termination and word bounds; exact size; decoded decimal I/O; CPU/source/region/ABI trusted",
        verify_msg: "PASS: decoded register-stream block model, first-match/termination and word bounds; exact regenerated ELF; decoded decimal I/O; CPU/source/region/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_native_stream(&source)?;
            input_loop::build_stream(&proof, budget)
        },
        verify_fn: input_loop::verify_stream,
    },
    BundleSpec {
        build_cmd: "build-heap-machine",
        verify_cmd: "verify-heap-machine",
        usage: "E_USAGE: niyam build-heap-machine <file> <max-bytes> | verify-heap-machine <bundle> <max-bytes>",
        build_msg: "PASS: decoded heap ABI-block ownership, access and release-outcome model; exact size; decoded decimal I/O; kernel/CPU, source/region and ABI trusted",
        verify_msg: "PASS: decoded heap ABI-block ownership, access and release-outcome model; exact regenerated ELF; decoded decimal I/O; kernel/CPU, source/region and ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_heap(&source)?;
            input_loop::build_heap_machine(&proof, budget)
        },
        verify_fn: input_loop::verify_heap_machine,
    },
    BundleSpec {
        build_cmd: "build-frame-machine",
        verify_cmd: "verify-frame-machine",
        usage: "E_USAGE: niyam build-frame-machine <file> <max-bytes> | verify-frame-machine <bundle> <max-bytes>",
        build_msg: "PASS: decoded frame-core model lease validation, access safety, result and frame cleanup; exact size; decoded decimal I/O; source/region and CPU/ABI trusted",
        verify_msg: "PASS: decoded frame-core model lease validation, access safety, result and frame cleanup; exact regenerated ELF; decoded decimal I/O; source/region and CPU/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_frame(&source)?;
            input_loop::build_frame_machine(&proof, budget)
        },
        verify_fn: input_loop::verify_frame_machine,
    },
    BundleSpec {
        build_cmd: "build-stack-machine",
        verify_cmd: "verify-stack-machine",
        usage: "E_USAGE: niyam build-stack-machine <file> <max-bytes> | verify-stack-machine <bundle> <max-bytes>",
        build_msg: "PASS: decoded stack-core model access safety, result and frame cleanup; exact size; decoded decimal I/O; source/region and CPU/ABI trusted",
        verify_msg: "PASS: decoded stack-core model access safety, result and frame cleanup; exact regenerated ELF; decoded decimal I/O; source/region and CPU/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_stack(&source)?;
            input_loop::build_stack_machine(&proof, budget)
        },
        verify_fn: input_loop::verify_stack_machine,
    },
    BundleSpec {
        build_cmd: "build-while-machine",
        verify_cmd: "verify-while-machine",
        usage: "E_USAGE: niyam build-while-machine <file> <max-bytes> | verify-while-machine <bundle> <max-bytes>",
        build_msg: "PASS: decoded instruction-model termination, result and RSP preservation; exact size; decoded decimal I/O; region/source bridge and CPU/ABI trusted",
        verify_msg: "PASS: decoded instruction-model termination, result and RSP preservation; exact regenerated ELF; decoded decimal I/O; region/source bridge and CPU/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_while(&source)?;
            input_loop::build_while_machine(&proof, budget)
        },
        verify_fn: input_loop::verify_while_machine,
    },
    BundleSpec {
        build_cmd: "build-while",
        verify_cmd: "verify-while",
        usage: "E_USAGE: niyam build-while <file> <max-bytes> | verify-while <bundle> <max-bytes>",
        build_msg: "PASS: abstract termination and decoded loop core, exact size; decoded decimal I/O; native source bridge, core semantics and CPU/ABI trusted",
        verify_msg: "PASS: abstract termination and decoded loop core, exact regenerated ELF; decoded decimal I/O; native source bridge, core semantics and CPU/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_while(&source)?;
            input_loop::build_while(&proof, budget)
        },
        verify_fn: input_loop::verify_while,
    },
    BundleSpec {
        build_cmd: "build-pair-loop",
        verify_cmd: "verify-pair-loop",
        usage: "E_USAGE: niyam build-pair-loop <file> <max-bytes> | verify-pair-loop <bundle> <max-bytes>",
        build_msg: "PASS: pair conservation, abstract checked loop and exact size; decoded decimal I/O; native encoder and CPU/ABI trusted",
        verify_msg: "PASS: pair conservation, abstract checked loop, exact count and regenerated ELF; decoded decimal I/O; native encoder and CPU/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_pair_loop(&source)?;
            input_loop::build_pair(&proof, budget)
        },
        verify_fn: input_loop::verify_pair,
    },
    BundleSpec {
        build_cmd: "build-custom-loop",
        verify_cmd: "verify-custom-loop",
        usage: "E_USAGE: niyam build-custom-loop <file> <max-bytes> | verify-custom-loop <bundle> <max-bytes>",
        build_msg: "PASS: custom invariant, abstract checked loop and exact size; decoded decimal I/O; native encoder and CPU/ABI trusted",
        verify_msg: "PASS: custom invariant and abstract checked loop replay, exact count and regenerated ELF; decoded decimal I/O; native encoder and CPU/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_custom_loop(&source)?;
            input_loop::build_custom(&proof, budget)
        },
        verify_fn: input_loop::verify_custom,
    },
    BundleSpec {
        build_cmd: "build-input-loop",
        verify_cmd: "verify-input-loop",
        usage: "E_USAGE: niyam build-input-loop <file> <max-bytes> | verify-input-loop <bundle> <max-bytes>",
        build_msg: "PASS: universal abstract loop safety, exact count, source agreement and size; encoder and admission guards trusted; decoded decimal I/O, CPU/ABI trusted",
        verify_msg: "PASS: universal abstract loop safety, exact count, source agreement, size and regenerated ELF; encoder and admission guards trusted; decoded decimal I/O, CPU/ABI trusted",
        print_size: false,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_loop(&source)?;
            input_loop::build(&proof, budget)
        },
        verify_fn: input_loop::verify,
    },
    BundleSpec {
        build_cmd: "build-input-compact",
        verify_cmd: "verify-input-compact",
        usage: INPUT_USAGE,
        build_msg: "PASS: universal source, rewrite, selected plan, decoded guards/body, decoded decimal I/O, ELF64 layout and size proofs; CPU/kernel ABI trusted",
        verify_msg: "PASS: universal source, rewrite, selected plan, decoded guards/body, decoded decimal I/O, ELF64 layout, size and exact regenerated compact ELF; CPU/kernel ABI trusted",
        print_size: true,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::prepare_compact_input(&source)?;
            input::build_compact(&proof, budget)
        },
        verify_fn: input::verify_compact,
    },
    BundleSpec {
        build_cmd: "build-input-rewrite",
        verify_cmd: "verify-input-rewrite",
        usage: INPUT_USAGE,
        build_msg: "PASS: universal source, arithmetic rewrite, stack-body, no-carry and size proofs; admission guards, adapters and encoder trusted",
        verify_msg: "PASS: universal source, arithmetic rewrite, stack-body, no-carry and size proofs; exact regenerated ELF; admission guards, adapters and encoder trusted",
        print_size: true,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_rewritten_input(&source)?;
            input::build_rewritten(&proof, budget)
        },
        verify_fn: input::verify_rewritten,
    },
    BundleSpec {
        build_cmd: "build-input-opt",
        verify_cmd: "verify-input-opt",
        usage: INPUT_USAGE,
        build_msg: "PASS: universal source, stack-body, no-carry and size proofs; admission guards, adapters and encoder trusted",
        verify_msg: "PASS: universal source, stack-body, no-carry and size proofs; exact regenerated ELF; admission guards, adapters and encoder trusted",
        print_size: true,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_optimized_input(&source)?;
            input::build_opt(&proof, budget)
        },
        verify_fn: input::verify_opt,
    },
    BundleSpec {
        build_cmd: "build-input",
        verify_cmd: "verify-input",
        usage: INPUT_USAGE,
        build_msg: "PASS: universal source, stack-body and size proofs; input adapter and native encoder trusted",
        verify_msg: "PASS: universal source, stack-body and size proofs, exact regenerated ELF; input adapter and native encoder trusted",
        print_size: true,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_input(&source)?;
            input::build(&proof, budget)
        },
        verify_fn: input::verify,
    },
    BundleSpec {
        build_cmd: "build-native-checked",
        verify_cmd: "verify-native-checked",
        usage: TINY_USAGE,
        build_msg: "PASS: source, stack, decoded native calculation and size proofs; output adapter trusted",
        verify_msg: "PASS: source, stack, decoded native calculation and size proofs; output adapter trusted",
        print_size: true,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_source(&source)?;
            native_checked::build(&proof, budget)
        },
        verify_fn: native_checked::verify,
    },
    BundleSpec {
        build_cmd: "build-runtime",
        verify_cmd: "verify-runtime",
        usage: TINY_USAGE,
        build_msg: "PASS: required source and backend proofs (trusted direct ELF emitter)",
        verify_msg: "PASS: source, stack-result and size proofs; exact regenerated bytes (x86 encoder trusted)",
        print_size: true,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_source(&source)?;
            runtime::build(&proof, budget)
        },
        verify_fn: runtime::verify,
    },
    BundleSpec {
        build_cmd: "build-tiny",
        verify_cmd: "verify-tiny",
        usage: TINY_USAGE,
        build_msg: "PASS: required source and backend proofs (trusted direct ELF emitter)",
        verify_msg: "PASS: source and byte-count proofs, exact regenerated ELF and recorded hashes; instruction semantics not formally verified",
        print_size: true,
        build_fn: |path, budget| {
            let source = native::read_source(path, MAX_SOURCE_BYTES)?;
            let proof = niyam_proof::check_source(&source)?;
            tiny::build(&proof, budget)
        },
        verify_fn: tiny::verify,
    },
];

/// Route parsed CLI arguments to the matching subcommand handler; called by `execute`.
///
/// Topic: CLI command dispatch
pub(crate) fn dispatch(args: &[OsString]) -> CliResult<()> {
    let Some(cmd) = args.first().and_then(|arg| arg.to_str()) else {
        return Err(ALL_USAGE.into());
    };
    if matches!(cmd, "ai-build" | "ai-verify" | "ai-reference") {
        return run_ai(cmd, args);
    }
    if matches!(cmd, "dag-check" | "dag-eval") {
        return run_dag(cmd, args);
    }
    if cmd == "dag-run" {
        return run_dag_run(args);
    }
    if cmd == "stream-square" {
        return run_stream_square(args);
    }
    if cmd == "stream-partition" {
        return run_stream_partition(args);
    }
    if cmd == "r9-certify" {
        return run_r9_certify(args);
    }
    if try_bundle_command(cmd, args)? {
        return Ok(());
    }
    run_single_file_command(cmd, args)
}

/// Execute `ai-build`, `ai-verify`, or `ai-reference`; called by `dispatch`.
///
/// Topic: CLI command dispatch
fn run_ai(cmd: &str, args: &[OsString]) -> CliResult<()> {
    if cmd == "ai-reference" && args.len() == 2 {
        return ai::run_reference(Path::new(&args[1]));
    }
    if args.len() != 3 || cmd == "ai-reference" {
        return Err("E_USAGE: niyam ai-build <source> <max-bytes> | ai-verify <bundle> <max-bytes> | ai-reference <source>".into());
    }
    let budget = tiny::budget(&args[2])?;
    if cmd == "ai-build" {
        println!("{}", ai::build(Path::new(&args[1]), budget)?.display());
    } else {
        ai::verify(Path::new(&args[1]), budget)?;
        eprintln!(
            "CHECKED: AI1 abstract arithmetic and exact regenerated ELF; CPU/ABI trusted, standard Lean axioms"
        );
    }
    Ok(())
}

/// Execute `dag-check` (with optional bounded E4 `<workers>`) or `dag-eval`;
/// called by `dispatch`.
///
/// Topic: CLI command dispatch
fn run_dag(cmd: &str, args: &[OsString]) -> CliResult<()> {
    let checking = cmd == "dag-check";
    if args.len() < 2 || (checking && !matches!(args.len(), 2 | 3)) {
        return Err(
            "E_USAGE: niyam dag-check <file.nym> [workers] | dag-eval <file.nym> [scalar args...]"
                .into(),
        );
    }
    let source = native::read_source(Path::new(&args[1]), MAX_SOURCE_BYTES)?;
    if checking {
        let plan = if args.len() == 3 {
            let workers = usize::try_from(parse_u64_arg(&args[2])?)?;
            niyam_proof::check_compiler_dag_parallel(
                &source,
                workers,
                niyam_proof::MAX_WORKER_QUEUE,
            )?
        } else {
            niyam_proof::check_compiler_dag(&source)?
        };
        eprintln!(
            "PASS: exact stack-lowered typed DAG and independent Lean rank, type and fault-edge audit; source/stack lowering trusted"
        );
        print!("{plan}");
        return Ok(());
    }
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
    Ok(())
}

/// Execute `dag-run` on a `.nydag` host execution graph sequentially or with
/// bounded E4 parallel levels when `<workers>` is supplied; called by `dispatch`.
///
/// Topic: CLI command dispatch
fn run_dag_run(args: &[OsString]) -> CliResult<()> {
    if !matches!(args.len(), 2 | 3) {
        return Err("E_USAGE: niyam dag-run <file.nydag> [workers]".into());
    }
    let source = native::read_source(Path::new(&args[1]), 8 * 1024 * 1024)?;
    let graph = execution_graph::Graph::parse(&source)?;
    let plan = if args.len() == 3 {
        let workers = usize::try_from(parse_u64_arg(&args[2])?)?;
        graph.execute_parallel(workers, niyam_proof::MAX_WORKER_QUEUE)?
    } else {
        graph.execute()?
    };
    eprintln!(
        "CHECKED: host DAG permutation and dependency replay; {} nodes, {} edges; not native proof-certified",
        plan.order.len(),
        graph.edge_count()
    );
    for id in plan.order {
        println!("{id}\t{}\t{}", plan.levels[id], plan.values[id]);
    }
    Ok(())
}

/// Execute the E6 `stream-partition` bounded backpressure receipt-merge prototype
/// verifying SHA-256 receipts and arrival-order independence; called by `dispatch`.
///
/// Topic: CLI command dispatch
fn run_stream_partition(args: &[OsString]) -> CliResult<()> {
    if args.len() != 5 {
        return Err("E_USAGE: niyam stream-partition <lo> <hi> <divisor> <partitions>".into());
    }
    let (lo, hi, divisor) = (
        parse_u64_arg(&args[1])?,
        parse_u64_arg(&args[2])?,
        parse_u64_arg(&args[3])?,
    );
    let partitions = usize::try_from(parse_u64_arg(&args[4])?)?;
    let chan_depth = partitions.clamp(1, niyam_proof::MAX_CHANNEL_DEPTH);
    let receipts =
        execution_graph::build_partition_receipts(lo, hi, divisor, partitions, chan_depth)?;
    let result = execution_graph::merge_partition_receipts(
        &receipts,
        lo,
        hi,
        divisor,
        partitions,
        chan_depth,
        niyam_proof::MAX_RETRIES,
    )?;
    eprintln!(
        "HOST PROTOTYPE: partitions={} tested={}; SHA-256 receipts verified; not native proof-certified",
        result.workers, result.tested
    );
    match result.root {
        Some(n) => println!("{}", n * n),
        None => println!("none"),
    }
    Ok(())
}

/// Replay bounded r9 Lean 4 certificates against `ExecutionGraph.lean`,
/// `CompilerDag.lean`, `NativeStream.lean`, or `OptimizationLaws.lean` under
/// checksum-pinned `NIYAM_LEAN`; called by `dispatch`.
///
/// Topic: CLI command dispatch
fn run_r9_certify(args: &[OsString]) -> CliResult<()> {
    if args.len() != 2 {
        return Err("E_USAGE: niyam r9-certify <exec-graph|dag|stream|opt>".into());
    }
    let target = args[1].to_str().ok_or("E_USAGE: invalid UTF-8")?;
    match target {
        "exec-graph" => {
            let cfg = niyam_proof::ExecBounds::for_distributed_stream(8, 1024, 16, 2);
            niyam_proof::verify_execution_graph_certificate(&cfg)?;
            println!("PASS: ExecutionGraph.lean restricted propext-only certificate verified");
        }
        "dag" => {
            niyam_proof::verify_scalable_dag_certificate(11, 3, 4)?;
            println!("PASS: CompilerDag.lean axiom-free NiyamScalableDag certificate verified");
        }
        "stream" => {
            niyam_proof::verify_scalable_stream_certificate(1_000_000_000, 9999, 8)?;
            println!("PASS: NativeStream.lean axiom-free NiyamScalableStream certificate verified");
        }
        "opt" => {
            niyam_proof::verify_optimization_certificate(16, 8, 8, 4)?;
            println!(
                "PASS: OptimizationLaws.lean axiom-free NiyamActiveOptimization certificate verified"
            );
        }
        _ => return Err("E_USAGE: niyam r9-certify <exec-graph|dag|stream|opt>".into()),
    }
    Ok(())
}

/// Parse one decimal `u64` CLI argument for `run_stream_square`.
///
/// Topic: CLI command dispatch
fn parse_u64_arg(arg: &OsString) -> CliResult<u64> {
    Ok(arg.to_str().ok_or("E_STREAM: invalid UTF-8")?.parse()?)
}

/// Execute the `stream-square` host prototype command; called by `dispatch`.
///
/// Topic: CLI command dispatch
fn run_stream_square(args: &[OsString]) -> CliResult<()> {
    if args.len() != 5 {
        return Err(
            "E_USAGE: niyam stream-square <lo> <hi> <divisor> <workers|symbolic|auto>".into(),
        );
    }
    let (lo, hi, divisor) = (
        parse_u64_arg(&args[1])?,
        parse_u64_arg(&args[2])?,
        parse_u64_arg(&args[3])?,
    );
    let result = match args[4].to_str() {
        Some("symbolic") => {
            if divisor != 9999 {
                return Err("E_STREAM: symbolic currently supports divisor 9999 only".into());
            }
            execution_graph::symbolic_square_9999(lo, hi)?
        }
        Some("auto") if divisor == 9999 => execution_graph::symbolic_square_9999(lo, hi)?,
        Some("auto") => {
            let workers = std::thread::available_parallelism()
                .map_or(1, std::num::NonZeroUsize::get)
                .min(64);
            execution_graph::stream_square(lo, hi, divisor, workers)?
        }
        _ => execution_graph::stream_square(
            lo,
            hi,
            divisor,
            usize::try_from(parse_u64_arg(&args[4])?)?,
        )?,
    };
    eprintln!(
        "HOST PROTOTYPE: workers={} tested={}; not native proof-certified",
        result.workers, result.tested
    );
    match result.root {
        Some(n) => println!("{}", n * n),
        None => println!("none"),
    }
    Ok(())
}

/// Match and run any 3-argument `<build-*> / <verify-*>` bundle command from `BUNDLE_SPECS`.
///
/// Returns `Ok(true)` when `cmd` matched a registry entry, `Ok(false)` otherwise; called by `dispatch`.
///
/// Topic: CLI command dispatch
fn try_bundle_command(cmd: &str, args: &[OsString]) -> CliResult<bool> {
    let Some(spec) = BUNDLE_SPECS
        .iter()
        .find(|s| s.build_cmd == cmd || s.verify_cmd == cmd)
    else {
        return Ok(false);
    };
    if args.len() != 3 {
        return Err(spec.usage.into());
    }
    let path = Path::new(&args[1]);
    let budget = tiny::budget(&args[2])?;
    if cmd == spec.verify_cmd {
        (spec.verify_fn)(path, budget)?;
        eprintln!("{}", spec.verify_msg);
        return Ok(true);
    }
    let bundle = (spec.build_fn)(path, budget)?;
    if spec.print_size {
        let size = std::fs::metadata(bundle.join("program"))?.len();
        eprintln!("{}: {size} bytes", spec.build_msg);
    } else {
        eprintln!("{}", spec.build_msg);
    }
    println!("{}", bundle.display());
    Ok(true)
}

/// Dispatch 2-argument core CLI subcommands (`verify`, `memory-check`, `eval`, `check`, `build`, `run`).
///
/// Called by `dispatch` after specialized multi-argument subcommands do not match.
///
/// Topic: CLI command dispatch
fn run_single_file_command(cmd: &str, args: &[OsString]) -> CliResult<()> {
    if args.len() != 2 {
        return Err(ALL_USAGE.into());
    }
    let path = Path::new(&args[1]);
    if cmd == "verify" {
        native::verify(path)?;
        eprintln!(
            "PASS: source-model proof replay, exact rebuilt executable and recorded hashes; Rust compiler/linker trusted"
        );
        return Ok(());
    }
    if !matches!(cmd, "memory-check" | "eval" | "check" | "build" | "run") {
        return Err("E_USAGE: unknown command".into());
    }
    let source = native::read_source(path, MAX_SOURCE_BYTES)?;
    match cmd {
        "memory-check" => {
            niyam_proof::check_memory_source(&source)?;
            println!(
                "PASS: Lean checked abstract ownership trace, prefix budget and final cleanup (no axioms; no native execution)"
            );
        }
        "eval" => run_eval(&source)?,
        "check" => run_check(&source)?,
        "build" => run_build_or_run(&source, false)?,
        "run" => run_build_or_run(&source, true)?,
        _ => unreachable!(),
    }
    Ok(())
}

/// Evaluate a source program through both AST and canonical IR reference evaluators; called by `run_single_file_command`.
///
/// Topic: CLI command dispatch
fn run_eval(source: &str) -> CliResult<()> {
    let program = niyam_core::check(niyam_syntax::parse(source)?, true)?;
    let ast_result = niyam_eval::evaluate_main(&program)?;
    let ir_result = niyam_eval::evaluate_ir_body(program.ir())?;
    if ast_result != ir_result {
        return Err("E_INTERNAL: AST and canonical typed IR reference evaluation disagreed".into());
    }
    eprintln!("UNVERIFIED: reference evaluation only (no proof certificate)");
    println!("{ir_result}");
    Ok(())
}

/// Run strict Lean verification in executable (`main`) or library mode; called by `run_single_file_command`.
///
/// Topic: CLI command dispatch
fn run_check(source: &str) -> CliResult<()> {
    let parsed = niyam_syntax::parse(source)?;
    let has_main = parsed.functions.iter().any(|f| f.name == "main");
    if has_main {
        let proof = niyam_proof::check_source(source)?;
        eprintln!(
            "PASS: Lean checked canonical IR, lowering correspondence, main and all modular contracts (no axioms)"
        );
        println!("{}", proof.value());
    } else {
        niyam_proof::check_library_source(source)?;
        eprintln!(
            "PASS: Lean checked canonical IR, lowering correspondence and all library modular contracts (no axioms)"
        );
        println!("OK");
    }
    Ok(())
}

/// Check, build, and optionally run a native bundle via the trusted Rust backend; called by `run_single_file_command`.
///
/// Topic: CLI command dispatch
fn run_build_or_run(source: &str, run_after: bool) -> CliResult<()> {
    let proof = niyam_proof::check_source(source)?;
    eprintln!(
        "PASS: Lean checked canonical IR, lowering correspondence, main and all modular contracts (no axioms)"
    );
    let bundle = native::build(&proof)?;
    eprintln!(
        "Built via trusted Rust backend (machine code not formally verified): {}",
        bundle.display()
    );
    if run_after {
        native::run(&bundle)?;
    } else {
        println!("{}", bundle.display());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper converting string slices into owned `OsString` CLI args.
    ///
    /// Topic: tests
    fn os_args(items: &[&str]) -> Vec<OsString> {
        items.iter().map(OsString::from).collect()
    }

    /// Verify `dispatch` rejects missing, unknown, and wrong-arity subcommands
    /// with usage diagnostics without touching the filesystem.
    ///
    /// Topic: tests
    #[test]
    fn dispatch_rejects_missing_unknown_and_bad_arity() {
        assert!(dispatch(&[]).unwrap_err().to_string().contains("E_USAGE"));
        for bad in [
            &["no-such-cmd"][..],
            &["no-such-cmd", "a.nym"][..],
            &["ai-reference"][..],
            &["ai-build", "src.nym"][..],
            &["dag-check"][..],
            &["dag-run"][..],
            &["stream-square", "1", "2"][..],
            &["build-heap-machine", "a.nym"][..],
        ] {
            let msg = dispatch(&os_args(bad)).unwrap_err().to_string();
            assert!(msg.contains("E_USAGE"), "bad={bad:?}, msg={msg}");
        }
    }

    /// Verify `parse_u64_arg` parses valid decimals and rejects invalid text.
    ///
    /// Topic: tests
    #[test]
    fn parse_u64_arg_validates_decimal_input() {
        assert_eq!(parse_u64_arg(&OsString::from("0")).unwrap(), 0);
        assert_eq!(parse_u64_arg(&OsString::from("9999")).unwrap(), 9999);
        assert!(parse_u64_arg(&OsString::from("-1")).is_err());
        assert!(parse_u64_arg(&OsString::from("abc")).is_err());
    }

    /// Verify `run_eval` succeeds on valid source and rejects invalid syntax/type.
    ///
    /// Topic: tests
    #[test]
    fn run_eval_checks_valid_and_invalid_programs() {
        assert!(run_eval("fn main() -> U64 { let x = 3; x * 7 }").is_ok());
        assert!(run_eval("fn main() -> U64 { 1 / 0 }").is_err());
        assert!(run_eval("fn main() -> Bool { 1 + true }").is_err());
    }

    /// Verify `run_stream_square` supports symbolic divisor 9999 and auto mode
    /// while rejecting unsupported symbolic divisors.
    ///
    /// Topic: tests
    #[test]
    fn run_stream_square_handles_modes_and_rejections() {
        assert!(
            run_stream_square(&os_args(&["stream-square", "1", "200", "9999", "symbolic"])).is_ok()
        );
        assert!(run_stream_square(&os_args(&["stream-square", "1", "50", "7", "auto"])).is_ok());
        assert!(run_stream_square(&os_args(&["stream-square", "1", "50", "7", "1"])).is_ok());
        let err = run_stream_square(&os_args(&["stream-square", "1", "200", "7", "symbolic"]))
            .unwrap_err()
            .to_string();
        assert!(err.contains("E_STREAM"), "unexpected err: {err}");
    }

    /// Verify `run_stream_partition` and `run_r9_certify` validate arguments
    /// and fail closed on invalid partition counts or targets.
    ///
    /// Topic: tests
    #[test]
    fn run_stream_partition_and_r9_certify_validate_inputs() {
        assert!(
            run_stream_partition(&os_args(&["stream-partition", "1", "50000", "9999", "8"]))
                .is_ok()
        );
        assert!(
            run_stream_partition(&os_args(&["stream-partition", "1", "50000", "9999", "0"]))
                .is_err()
        );
        assert!(
            run_stream_partition(&os_args(&["stream-partition", "1", "50000", "9999", "65"]))
                .is_err()
        );
        assert!(
            run_r9_certify(&os_args(&["r9-certify", "unknown"]))
                .unwrap_err()
                .to_string()
                .contains("E_USAGE")
        );
    }
}
