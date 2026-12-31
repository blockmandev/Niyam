//! CLI argument parsing, deterministic interleaved P1 benchmark execution, and artifact orchestration.

use crate::{
    common::{
        aux_stream_state_bytes, hex_digest, sha256, MAX_CHANNEL_DEPTH, MAX_NODES, MAX_P1_SAMPLES,
        MAX_ROOT, MAX_WARMUP_SAMPLES, MAX_WORKERS, MIN_P1_SAMPLES,
    },
    dag::{build_layered_benchmark_dag, eval_kahn_parallel, KahnGraph, KahnPlan},
    dist::run_distributed_partition_merge,
    opt::{reduce_sum_oracle, reduce_sum_parallel},
    parity::{run_oracle_parity_gate, ParityGateReport},
    report::{
        build_summary_row, collect_host_metadata, sample_rss_kib, write_json_report,
        write_samples_tsv, write_summary_csv, CliConfig, HostMetadata, RawSampleRow, SummaryRow,
    },
    stream::{stream_square_oracle, stream_square_parallel, StreamOutcome},
};
use std::{fs, path::PathBuf};

/// Returns CLI usage instructions for `r9-scalability-p1`.
/// Callers: `main`.
/// Related: `parse_cli`.
// Topic: r9 p1 harness
pub(crate) fn usage_text() -> &'static str {
    "Usage: r9-scalability-p1 [OPTIONS]
  --out-dir <DIR>            Output directory for TSV/CSV/JSON artifacts (default: benchmarks)
  --prefix <NAME>            Artifact filename prefix (default: r9-scalability-p1)
  --workers <CSV>            Comma-separated worker counts in 1..=64 including 1 (default: 1,2,4,8)
  --warmup <N>               Warmup rounds per cell, 0..=50 (default: 3)
  --samples <N>              Measured rounds per cell, 15..=500 (default: 15)
  --stream-items <N>         Full-scan root count 1..=4294967295 (default: 10000000)
  --dag-layers <N>           Layered Kahn DAG depth (default: 32)
  --dag-width <N>            Layered Kahn DAG width per level (default: 32)
  --dag-work-rounds <N>      Deterministic checked compute rounds per DAG node (default: 64)
  --opt-items <N>            Associative reduction slice length (default: 200000)
  --dist-items <N>           Distributed partition-merge root count (default: 10000000)
  --parity-only              Run oracle parity and negative rejection gates only
  --allow-short-samples      Permit --samples < 15 for smoke tests only (non-P1)
  --help                     Show this help message"
}

/// Constructs the default P1 benchmark CLI configuration before applying command-line overrides.
/// Callers: `parse_cli`.
/// Related: `CliConfig`.
// Topic: r9 p1 harness
fn default_cli_config() -> CliConfig {
    CliConfig {
        out_dir: PathBuf::from("benchmarks"),
        prefix: "r9-scalability-p1".to_owned(),
        workers: vec![1, 2, 4, 8],
        warmup: 3,
        samples: MIN_P1_SAMPLES,
        stream_items: 10_000_000,
        dag_layers: 32,
        dag_width: 32,
        dag_work_rounds: 64,
        opt_items: 200_000,
        dist_items: 10_000_000,
        parity_only: false,
        allow_short_samples: false,
    }
}

/// Consumes the required value token following `flag` from `args`, failing closed if missing.
/// Callers: `apply_cli_flag`.
/// Related: `parse_cli`.
// Topic: r9 p1 harness
fn next_flag_value(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx)
        .cloned()
        .ok_or_else(|| format!("missing value for {flag}"))
}

/// Parses and validates a sorted unique comma-separated worker list containing `1` within `1..=64`.
/// Callers: `apply_path_or_workers_flag`.
/// Related: `MAX_WORKERS`.
// Topic: r9 p1 harness
fn parse_workers_csv(raw: &str) -> Result<Vec<usize>, String> {
    let mut parsed = Vec::new();
    for part in raw.split(',') {
        let w = part
            .trim()
            .parse::<usize>()
            .map_err(|_| format!("invalid worker count: {part}"))?;
        if !(1..=MAX_WORKERS).contains(&w) {
            return Err(format!("worker count {w} outside 1..={MAX_WORKERS}"));
        }
        if !parsed.contains(&w) {
            parsed.push(w);
        }
    }
    if !parsed.contains(&1) {
        return Err("--workers must include 1 for P=1 speedup baseline".to_owned());
    }
    parsed.sort_unstable();
    Ok(parsed)
}

/// Parses a `usize` flag value and validates it lies within `[min, max]`.
/// Callers: `apply_count_flag`, `apply_dag_flag`.
/// Related: `parse_bounded_u64`.
// Topic: r9 p1 harness
fn parse_bounded_usize(raw: &str, flag: &str, min: usize, max: usize) -> Result<usize, String> {
    let v = raw
        .parse::<usize>()
        .map_err(|_| format!("invalid {flag} integer"))?;
    if v < min || v > max {
        return Err(format!("{flag} must be in {min}..={max}"));
    }
    Ok(v)
}

/// Parses a `u64` flag value and validates it lies within `[min, max]`.
/// Callers: `apply_range_flag`.
/// Related: `parse_bounded_usize`.
// Topic: r9 p1 harness
fn parse_bounded_u64(raw: &str, flag: &str, min: u64, max: u64) -> Result<u64, String> {
    let v = raw
        .parse::<u64>()
        .map_err(|_| format!("invalid {flag} integer"))?;
    if v < min || v > max {
        return Err(format!("{flag} must be in {min}..={max}"));
    }
    Ok(v)
}

/// Applies `--out-dir`, `--prefix`, or `--workers` when matched; returns `Ok(true)` if handled.
/// Callers: `apply_cli_flag`.
/// Related: `parse_workers_csv`.
// Topic: r9 p1 harness
fn apply_path_or_workers_flag(
    flag: &str,
    val: &str,
    cfg: &mut CliConfig,
) -> Result<bool, String> {
    match flag {
        "--out-dir" => cfg.out_dir = PathBuf::from(val),
        "--prefix" => {
            if val.is_empty() || val.contains('/') || val.contains('\\') || val.contains("..") {
                return Err("invalid --prefix: must be a simple filename stem".to_owned());
            }
            cfg.prefix = val.to_owned();
        }
        "--workers" => cfg.workers = parse_workers_csv(val)?,
        _ => return Ok(false),
    }
    Ok(true)
}

/// Applies `--warmup`, `--samples`, or `--opt-items` when matched; returns `Ok(true)` if handled.
/// Callers: `apply_cli_flag`.
/// Related: `parse_bounded_usize`.
// Topic: r9 p1 harness
fn apply_count_flag(flag: &str, val: &str, cfg: &mut CliConfig) -> Result<bool, String> {
    match flag {
        "--warmup" => cfg.warmup = parse_bounded_usize(val, flag, 0, MAX_WARMUP_SAMPLES)?,
        "--samples" => cfg.samples = parse_bounded_usize(val, flag, 1, MAX_P1_SAMPLES)?,
        "--opt-items" => cfg.opt_items = parse_bounded_usize(val, flag, 1, 10_000_000)?,
        _ => return Ok(false),
    }
    Ok(true)
}

/// Applies `--dag-layers`, `--dag-width`, or `--dag-work-rounds` when matched.
/// Callers: `apply_cli_flag`.
/// Related: `parse_bounded_usize`.
// Topic: r9 p1 harness
fn apply_dag_flag(flag: &str, val: &str, cfg: &mut CliConfig) -> Result<bool, String> {
    match flag {
        "--dag-layers" => cfg.dag_layers = parse_bounded_usize(val, flag, 1, MAX_NODES)?,
        "--dag-width" => cfg.dag_width = parse_bounded_usize(val, flag, 1, MAX_NODES)?,
        "--dag-work-rounds" => cfg.dag_work_rounds = parse_bounded_usize(val, flag, 0, 10_000)?,
        _ => return Ok(false),
    }
    Ok(true)
}

/// Applies `--stream-items` or `--dist-items` when matched.
/// Callers: `apply_cli_flag`.
/// Related: `parse_bounded_u64`.
// Topic: r9 p1 harness
fn apply_range_flag(flag: &str, val: &str, cfg: &mut CliConfig) -> Result<bool, String> {
    match flag {
        "--stream-items" => cfg.stream_items = parse_bounded_u64(val, flag, 1, MAX_ROOT)?,
        "--dist-items" => cfg.dist_items = parse_bounded_u64(val, flag, 1, MAX_ROOT)?,
        _ => return Ok(false),
    }
    Ok(true)
}

/// Dispatches one value-taking CLI option across modular flag-group handlers.
/// Callers: `parse_cli`.
/// Related: `apply_path_or_workers_flag`, `apply_count_flag`, `apply_dag_flag`, `apply_range_flag`.
// Topic: r9 p1 harness
fn apply_cli_flag(
    flag: &str,
    args: &[String],
    idx: &mut usize,
    cfg: &mut CliConfig,
) -> Result<(), String> {
    let val = next_flag_value(args, idx, flag)?;
    if apply_path_or_workers_flag(flag, &val, cfg)?
        || apply_count_flag(flag, &val, cfg)?
        || apply_dag_flag(flag, &val, cfg)?
        || apply_range_flag(flag, &val, cfg)?
    {
        return Ok(());
    }
    Err(format!("unknown argument: {flag}"))
}

/// Validates cross-field CLI constraints such as the P1 minimum sample floor and DAG node cap.
/// Callers: `parse_cli`.
/// Related: `MIN_P1_SAMPLES`, `MAX_NODES`.
// Topic: r9 p1 harness
fn validate_cli_config(cfg: &CliConfig) -> Result<(), String> {
    if !cfg.parity_only && !cfg.allow_short_samples && cfg.samples < MIN_P1_SAMPLES {
        return Err(format!(
            "P1 protocol requires --samples >= {MIN_P1_SAMPLES} (got {}); pass --allow-short-samples only for smoke tests",
            cfg.samples
        ));
    }
    let dag_nodes = cfg
        .dag_layers
        .checked_mul(cfg.dag_width)
        .ok_or_else(|| "DAG node count overflow".to_owned())?;
    if dag_nodes == 0 || dag_nodes > MAX_NODES {
        return Err(format!(
            "DAG nodes ({dag_nodes}) must be in 1..={MAX_NODES}"
        ));
    }
    Ok(())
}

/// Parses and validates CLI arguments strictly without panicking on untrusted input.
/// Returns `Ok(None)` when `--help` / `-h` is requested.
/// Callers: `main`, `tests::p1_statistics_and_cli_validation`.
/// Related: `apply_cli_flag`, `validate_cli_config`.
// Topic: r9 p1 harness
pub(crate) fn parse_cli(args: &[String]) -> Result<Option<CliConfig>, String> {
    let mut cfg = default_cli_config();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => return Ok(None),
            "--parity-only" => cfg.parity_only = true,
            "--allow-short-samples" => cfg.allow_short_samples = true,
            flag => apply_cli_flag(flag, args, &mut i, &mut cfg)?,
        }
        i += 1;
    }
    validate_cli_config(&cfg)?;
    Ok(Some(cfg))
}

/// Deterministic Fisher-Yates shuffle over `slice` using a fixed-seed LCG for P1 interleaving.
/// Callers: `measure_stream_samples`, `measure_kahn_samples`, `measure_opt_samples`, `measure_dist_samples`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 harness
fn deterministic_shuffle(slice: &mut [usize], seed: &mut u64) {
    let mut i = slice.len();
    while i > 1 {
        i -= 1;
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let j = ((*seed >> 32) as usize) % (i + 1);
        slice.swap(i, j);
    }
}

/// Precomputed deterministic inputs, reference oracle outputs, and SHA-256 digests for all 4 workloads.
/// Callers: `prepare_benchmark_fixtures`, `measure_*_samples`, `run_p1_suite`.
/// Related: `run_p1_suite`.
// Topic: r9 p1 harness
struct BenchmarkFixtures {
    stream_ref: StreamOutcome,
    stream_ref_digest: String,
    kahn_graph: KahnGraph,
    kahn_ref: KahnPlan,
    kahn_ref_digest: String,
    opt_values: Vec<u64>,
    opt_ref: u64,
    opt_ref_digest: String,
    dist_ref: Option<u64>,
    dist_ref_digest: String,
}

/// Materializes all four deterministic benchmark inputs and sequential oracle baselines once before timing.
/// Callers: `run_p1_suite`.
/// Related: `BenchmarkFixtures`.
// Topic: r9 p1 harness
fn prepare_benchmark_fixtures(cfg: &CliConfig) -> Result<BenchmarkFixtures, String> {
    let stream_ref = stream_square_oracle(1, cfg.stream_items, u64::MAX).map_err(str::to_owned)?;
    let stream_ref_digest = hex_digest(&sha256(
        format!(
            "{:?}:{:?}:{}",
            stream_ref.root, stream_ref.square, stream_ref.tested
        )
        .as_bytes(),
    ));
    let kahn_graph =
        build_layered_benchmark_dag(cfg.dag_layers, cfg.dag_width).map_err(str::to_owned)?;
    let (kahn_ref, _) =
        eval_kahn_parallel(&kahn_graph, 1, cfg.dag_work_rounds).map_err(str::to_owned)?;
    let mut kahn_bytes = Vec::with_capacity(kahn_ref.values.len() * 8);
    for &v in &kahn_ref.values {
        kahn_bytes.extend_from_slice(&v.to_le_bytes());
    }
    let kahn_ref_digest = hex_digest(&sha256(&kahn_bytes));
    let opt_values: Vec<u64> = (0..cfg.opt_items as u64)
        .map(|i| (i.wrapping_mul(31).wrapping_add(7)) % 10_000)
        .collect();
    let opt_ref = reduce_sum_oracle(&opt_values).map_err(|_| "opt oracle overflow".to_owned())?;
    let opt_ref_digest = hex_digest(&sha256(&opt_ref.to_le_bytes()));
    let dist_ref = stream_square_oracle(1, cfg.dist_items, u64::MAX)
        .map_err(str::to_owned)?
        .root;
    let dist_ref_digest = hex_digest(&sha256(format!("{dist_ref:?}").as_bytes()));
    Ok(BenchmarkFixtures {
        stream_ref,
        stream_ref_digest,
        kahn_graph,
        kahn_ref,
        kahn_ref_digest,
        opt_values,
        opt_ref,
        opt_ref_digest,
        dist_ref,
        dist_ref_digest,
    })
}

/// Runs interleaved warmup and measured rounds for Workload 1 (`stream_full_scan`).
/// Callers: `run_p1_suite`.
/// Related: `stream::stream_square_parallel`.
// Topic: r9 p1 harness
fn measure_stream_samples(
    cfg: &CliConfig,
    fx: &BenchmarkFixtures,
    seed: &mut u64,
    raw_rows: &mut Vec<RawSampleRow>,
) -> Result<(), String> {
    for round in 0..(cfg.warmup + cfg.samples) {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, seed);
        for w in order {
            let (out, timings) =
                stream_square_parallel(1, cfg.stream_items, u64::MAX, w).map_err(str::to_owned)?;
            let parity_ok = out.root == fx.stream_ref.root
                && out.square == fx.stream_ref.square
                && out.tested == cfg.stream_items;
            if !parity_ok {
                return Err(format!(
                    "stream_full_scan runtime parity mismatch at workers={w}"
                ));
            }
            if round >= cfg.warmup {
                raw_rows.push(RawSampleRow {
                    workload: "stream_full_scan",
                    items: cfg.stream_items,
                    workers: w,
                    sample_index: round - cfg.warmup + 1,
                    timings,
                    aux_state_bytes: aux_stream_state_bytes(w),
                    rss_kib: sample_rss_kib(),
                    parity_ok,
                    result_digest: fx.stream_ref_digest.clone(),
                });
            }
        }
    }
    Ok(())
}

/// Runs interleaved warmup and measured rounds for Workload 2 (`kahn_dag_parallel`).
/// Callers: `run_p1_suite`.
/// Related: `dag::eval_kahn_parallel`.
// Topic: r9 p1 harness
fn measure_kahn_samples(
    cfg: &CliConfig,
    fx: &BenchmarkFixtures,
    seed: &mut u64,
    raw_rows: &mut Vec<RawSampleRow>,
) -> Result<(), String> {
    let dag_items = (cfg.dag_layers * cfg.dag_width) as u64;
    let base_aux = fx.kahn_graph.weights.len() * 16 + fx.kahn_graph.edge_count * 16;
    for round in 0..(cfg.warmup + cfg.samples) {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, seed);
        for w in order {
            let (plan, timings) = eval_kahn_parallel(&fx.kahn_graph, w, cfg.dag_work_rounds)
                .map_err(str::to_owned)?;
            if plan != fx.kahn_ref {
                return Err(format!(
                    "kahn_dag_parallel runtime parity mismatch at workers={w}"
                ));
            }
            if round >= cfg.warmup {
                raw_rows.push(RawSampleRow {
                    workload: "kahn_dag_parallel",
                    items: dag_items,
                    workers: w,
                    sample_index: round - cfg.warmup + 1,
                    timings,
                    aux_state_bytes: base_aux + w * 64,
                    rss_kib: sample_rss_kib(),
                    parity_ok: true,
                    result_digest: fx.kahn_ref_digest.clone(),
                });
            }
        }
    }
    Ok(())
}

/// Runs interleaved warmup and measured rounds for Workload 3 (`opt_assoc_reduce`).
/// Callers: `run_p1_suite`.
/// Related: `opt::reduce_sum_parallel`.
// Topic: r9 p1 harness
fn measure_opt_samples(
    cfg: &CliConfig,
    fx: &BenchmarkFixtures,
    seed: &mut u64,
    raw_rows: &mut Vec<RawSampleRow>,
) -> Result<(), String> {
    for round in 0..(cfg.warmup + cfg.samples) {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, seed);
        for w in order {
            let (sum, timings) = reduce_sum_parallel(&fx.opt_values, w).map_err(str::to_owned)?;
            if sum != fx.opt_ref {
                return Err(format!(
                    "opt_assoc_reduce runtime parity mismatch at workers={w}"
                ));
            }
            if round >= cfg.warmup {
                raw_rows.push(RawSampleRow {
                    workload: "opt_assoc_reduce",
                    items: cfg.opt_items as u64,
                    workers: w,
                    sample_index: round - cfg.warmup + 1,
                    timings,
                    aux_state_bytes: aux_stream_state_bytes(w),
                    rss_kib: sample_rss_kib(),
                    parity_ok: true,
                    result_digest: fx.opt_ref_digest.clone(),
                });
            }
        }
    }
    Ok(())
}

/// Runs interleaved warmup and measured rounds for Workload 4 (`dist_partition_merge`).
/// Callers: `run_p1_suite`.
/// Related: `dist::run_distributed_partition_merge`.
// Topic: r9 p1 harness
fn measure_dist_samples(
    cfg: &CliConfig,
    fx: &BenchmarkFixtures,
    seed: &mut u64,
    raw_rows: &mut Vec<RawSampleRow>,
) -> Result<(), String> {
    for round in 0..(cfg.warmup + cfg.samples) {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, seed);
        for w in order {
            let (merged, receipts, timings) =
                run_distributed_partition_merge(1, cfg.dist_items, u64::MAX, w, MAX_CHANNEL_DEPTH)
                    .map_err(str::to_owned)?;
            if merged != fx.dist_ref || receipts.len() != w {
                return Err(format!(
                    "dist_partition_merge runtime parity mismatch at workers={w}"
                ));
            }
            if round >= cfg.warmup {
                raw_rows.push(RawSampleRow {
                    workload: "dist_partition_merge",
                    items: cfg.dist_items,
                    workers: w,
                    sample_index: round - cfg.warmup + 1,
                    timings,
                    aux_state_bytes: aux_stream_state_bytes(w) + receipts.len() * 64,
                    rss_kib: sample_rss_kib(),
                    parity_ok: true,
                    result_digest: fx.dist_ref_digest.clone(),
                });
            }
        }
    }
    Ok(())
}

/// Sorts raw samples canonically and aggregates per-`(workload, workers)` summary rows.
/// Callers: `run_p1_suite`.
/// Related: `report::build_summary_row`.
// Topic: r9 p1 harness
fn aggregate_p1_summaries(cfg: &CliConfig, raw_rows: &mut [RawSampleRow]) -> Vec<SummaryRow> {
    let dag_items = (cfg.dag_layers * cfg.dag_width) as u64;
    let workload_order = [
        ("stream_full_scan", cfg.stream_items),
        ("kahn_dag_parallel", dag_items),
        ("opt_assoc_reduce", cfg.opt_items as u64),
        ("dist_partition_merge", cfg.dist_items),
    ];
    let wl_rank = |name: &str| -> usize {
        workload_order
            .iter()
            .position(|&(n, _)| n == name)
            .unwrap_or(usize::MAX)
    };
    raw_rows.sort_by_key(|r| (wl_rank(r.workload), r.workers, r.sample_index));

    let mut summaries = Vec::new();
    for &(wl_name, wl_items) in &workload_order {
        let mut p1_median: Option<f64> = None;
        for &w in &cfg.workers {
            let cell: Vec<RawSampleRow> = raw_rows
                .iter()
                .filter(|r| r.workload == wl_name && r.workers == w)
                .cloned()
                .collect();
            let row = build_summary_row(wl_name, wl_items, w, cfg.warmup, &cell, p1_median);
            if w == 1 {
                p1_median = Some(row.e2e.median_ns);
            }
            summaries.push(row);
        }
    }
    summaries
}

/// Writes the TSV, CSV, and JSON benchmark artifacts and prints the concise console table.
/// Callers: `run_p1_suite`.
/// Related: `report::write_samples_tsv`, `report::write_summary_csv`, `report::write_json_report`.
// Topic: r9 p1 harness
fn write_and_print_p1_artifacts(
    cfg: &CliConfig,
    meta: &HostMetadata,
    parity: &ParityGateReport,
    raw_rows: &[RawSampleRow],
    summaries: &[SummaryRow],
) -> Result<(), String> {
    let tsv_name = format!("{}-samples.tsv", cfg.prefix);
    let csv_name = format!("{}-summary.csv", cfg.prefix);
    let json_name = format!("{}-report.json", cfg.prefix);
    let tsv_path = cfg.out_dir.join(&tsv_name);
    let csv_path = cfg.out_dir.join(&csv_name);
    let json_path = cfg.out_dir.join(&json_name);

    write_samples_tsv(&tsv_path, raw_rows).map_err(|e| format!("failed to write TSV: {e}"))?;
    write_summary_csv(&csv_path, summaries).map_err(|e| format!("failed to write CSV: {e}"))?;
    write_json_report(
        &json_path, meta, cfg, parity, summaries, &tsv_name, &csv_name,
    )
    .map_err(|e| format!("failed to write JSON: {e}"))?;

    println!(
        "HOST commit={} os={} arch={} cores={} rss_method=\"{}\"",
        meta.commit, meta.os, meta.arch, meta.logical_cores, meta.rss_method
    );
    println!("WORKLOAD\tP\tMEDIAN_MS\tP95_MS\tSPEEDUP\tEFF\tAUX_B\tPARITY");
    for s in summaries {
        println!(
            "{}\t{}\t{:.3}\t{:.3}\t{:.2}x\t{:.2}\t{}\t{}",
            s.workload,
            s.workers,
            s.e2e.median_ns / 1_000_000.0,
            (s.e2e.p95_ns as f64) / 1_000_000.0,
            s.speedup_vs_p1,
            s.efficiency,
            s.aux_state_bytes,
            s.parity_verified
        );
    }
    println!(
        "ARTIFACTS tsv={} csv={} json={}",
        tsv_path.display(),
        csv_path.display(),
        json_path.display()
    );
    Ok(())
}

/// Executes the full P1 suite: oracle parity gate -> interleaved warmup + >=15 samples -> TSV/CSV/JSON.
/// Callers: `main`, `tests::end_to_end_p1_artifact_generation`.
/// Related: `prepare_benchmark_fixtures`, `aggregate_p1_summaries`, `write_and_print_p1_artifacts`.
// Topic: r9 p1 harness
pub(crate) fn run_p1_suite(cfg: &CliConfig) -> Result<Vec<SummaryRow>, String> {
    let parity = run_oracle_parity_gate(&cfg.workers)?;
    println!(
        "PARITY_GATE_OK stream={} dag={} opt={} dist={} negative_rejected={}",
        parity.stream_cases_checked,
        parity.dag_cases_checked,
        parity.opt_cases_checked,
        parity.dist_cases_checked,
        parity.negative_cases_rejected
    );
    if cfg.parity_only {
        return Ok(Vec::new());
    }
    let meta = collect_host_metadata();
    fs::create_dir_all(&cfg.out_dir).map_err(|e| format!("failed to create out dir: {e}"))?;
    let fx = prepare_benchmark_fixtures(cfg)?;
    let mut raw_rows: Vec<RawSampleRow> = Vec::new();
    let mut seed: u64 = 0x4E49_5941_4D5F_5239;
    measure_stream_samples(cfg, &fx, &mut seed, &mut raw_rows)?;
    measure_kahn_samples(cfg, &fx, &mut seed, &mut raw_rows)?;
    measure_opt_samples(cfg, &fx, &mut seed, &mut raw_rows)?;
    measure_dist_samples(cfg, &fx, &mut seed, &mut raw_rows)?;
    let summaries = aggregate_p1_summaries(cfg, &mut raw_rows);
    write_and_print_p1_artifacts(cfg, &meta, &parity, &raw_rows, &summaries)?;
    Ok(summaries)
}
