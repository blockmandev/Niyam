//! Portable P1 host telemetry, RSS probing, statistics estimators, and TSV/CSV/JSON report writers.

use crate::{
    common::{
        PhaseTimings, AUX_SHARED_BYTES, AUX_SLOT_BYTES, MAX_CHANNEL_DEPTH, MAX_EDGES,
        MAX_EGRAPH_NODES, MAX_NODES, MAX_PARTITIONS, MAX_PARTITION_PAYLOAD_BYTES, MAX_RETRIES,
        MAX_REWRITE_STEPS, MAX_SCALAR_DAG_NODES, MAX_WORKERS, MAX_WORKER_QUEUE, MIN_P1_SAMPLES,
        WORKER_STACK_BYTES,
    },
    parity::ParityGateReport,
};
use std::{
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    thread,
};

/// Validated CLI configuration for the P1 benchmark run.
/// Callers: `runner::parse_cli`, `runner::run_p1_suite`, `write_json_report`, `tests`.
/// Related: `runner::usage_text`.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
pub(crate) struct CliConfig {
    pub(crate) out_dir: PathBuf,
    pub(crate) prefix: String,
    pub(crate) workers: Vec<usize>,
    pub(crate) warmup: usize,
    pub(crate) samples: usize,
    pub(crate) stream_items: u64,
    pub(crate) dag_layers: usize,
    pub(crate) dag_width: usize,
    pub(crate) dag_work_rounds: usize,
    pub(crate) opt_items: usize,
    pub(crate) dist_items: u64,
    pub(crate) parity_only: bool,
    pub(crate) allow_short_samples: bool,
}

/// One raw timed sample row emitted verbatim to the TSV artifact.
/// Callers: `runner`, `build_summary_row`, `write_samples_tsv`.
/// Related: `SummaryRow`, `PhaseTimings`.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
pub(crate) struct RawSampleRow {
    pub(crate) workload: &'static str,
    pub(crate) items: u64,
    pub(crate) workers: usize,
    pub(crate) sample_index: usize,
    pub(crate) timings: PhaseTimings,
    pub(crate) aux_state_bytes: usize,
    pub(crate) rss_kib: Option<u64>,
    pub(crate) parity_ok: bool,
    pub(crate) result_digest: String,
}

/// Captured host environment metadata for P1 benchmark provenance without external tools.
/// Callers: `collect_host_metadata`, `write_json_report`, `runner::print_p1_summary_table`.
/// Related: `detect_git_commit`, `sample_rss_kib`.
// Topic: r9 p1 telemetry
#[derive(Debug, Clone)]
pub(crate) struct HostMetadata {
    pub(crate) commit: String,
    pub(crate) os: String,
    pub(crate) arch: String,
    pub(crate) kernel: String,
    pub(crate) cpu_model: String,
    pub(crate) cpu_flags: String,
    pub(crate) logical_cores: usize,
    pub(crate) affinity: String,
    pub(crate) governor: String,
    pub(crate) rss_method: String,
}

/// Summary distribution statistics for repeated P1 timing samples (nanoseconds).
/// Uses unbiased sample standard deviation (`n - 1` denominator) and nearest-rank percentiles.
/// Callers: `compute_timing_stats`, `SummaryRow`, `tests::p1_statistics_and_cli_validation`.
/// Related: `sorted_median_f64`.
// Topic: r9 p1 telemetry
#[derive(Debug, Clone, Copy)]
pub(crate) struct TimingStats {
    pub(crate) median_ns: f64,
    pub(crate) iqr_ns: f64,
    pub(crate) mad_ns: f64,
    pub(crate) stddev_ns: f64,
    pub(crate) p95_ns: u64,
    pub(crate) p99_ns: u64,
    pub(crate) min_ns: u64,
    pub(crate) max_ns: u64,
}

/// Aggregated summary row for one `(workload, workers)` benchmark cell.
/// Callers: `build_summary_row`, `write_summary_csv`, `write_json_report`, `runner`.
/// Related: `RawSampleRow`, `TimingStats`.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
pub(crate) struct SummaryRow {
    pub(crate) workload: &'static str,
    pub(crate) items: u64,
    pub(crate) workers: usize,
    pub(crate) warmup: usize,
    pub(crate) samples: usize,
    pub(crate) e2e: TimingStats,
    pub(crate) setup_median_ns: f64,
    pub(crate) decode_median_ns: f64,
    pub(crate) compute_median_ns: f64,
    pub(crate) sync_median_ns: f64,
    pub(crate) speedup_vs_p1: f64,
    pub(crate) efficiency: f64,
    pub(crate) throughput_items_per_sec: f64,
    pub(crate) aux_state_bytes: usize,
    pub(crate) peak_rss_kib: Option<u64>,
    pub(crate) parity_verified: bool,
}

/// Resolves the `.git` directory path, handling both regular checkouts and linked worktrees.
/// Callers: `detect_git_commit`.
/// Related: `lookup_packed_ref`.
// Topic: r9 p1 telemetry
fn resolve_git_dir() -> Option<PathBuf> {
    let git_path = Path::new(".git");
    if git_path.is_dir() {
        return Some(git_path.to_path_buf());
    }
    let text = fs::read_to_string(git_path).ok()?;
    let rest = text.trim().strip_prefix("gitdir:")?;
    let p = PathBuf::from(rest.trim());
    Some(if p.is_absolute() {
        p
    } else {
        Path::new(".").join(p)
    })
}

/// Resolves a Git reference name from a loose ref file or `packed-refs` inside `common_dir`.
/// Callers: `detect_git_commit`.
/// Related: `resolve_git_dir`.
// Topic: r9 p1 telemetry
fn lookup_packed_ref(common_dir: &Path, ref_name: &str) -> Option<String> {
    if let Ok(sha) = fs::read_to_string(common_dir.join(ref_name)) {
        let trimmed = sha.trim();
        if !trimmed.is_empty() {
            return Some(trimmed.to_owned());
        }
    }
    let packed = fs::read_to_string(common_dir.join("packed-refs")).ok()?;
    for line in packed.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with('^') {
            continue;
        }
        let mut parts = line.split_whitespace();
        if let (Some(sha), Some(r)) = (parts.next(), parts.next()) {
            if r == ref_name {
                return Some(sha.to_owned());
            }
        }
    }
    None
}

/// Resolves the current Git HEAD commit SHA by reading `.git` files directly with `std::fs`.
/// Callers: `collect_host_metadata`.
/// Related: `resolve_git_dir`, `lookup_packed_ref`.
// Topic: r9 p1 telemetry
fn detect_git_commit() -> String {
    let Some(git_dir) = resolve_git_dir() else {
        return "unavailable".to_owned();
    };
    let Ok(head_raw) = fs::read_to_string(git_dir.join("HEAD")) else {
        return "unavailable".to_owned();
    };
    let head = head_raw.trim();
    let Some(ref_name) = head.strip_prefix("ref:") else {
        return if head.len() >= 7 {
            head.to_owned()
        } else {
            "unavailable".to_owned()
        };
    };
    let ref_name = ref_name.trim();
    if let Some(sha) = lookup_packed_ref(&git_dir, ref_name) {
        return sha;
    }
    let common_dir = fs::read_to_string(git_dir.join("commondir"))
        .ok()
        .map(|s| {
            let p = PathBuf::from(s.trim());
            if p.is_absolute() {
                p
            } else {
                git_dir.join(p)
            }
        })
        .unwrap_or(git_dir);
    lookup_packed_ref(&common_dir, ref_name).unwrap_or_else(|| "unavailable".to_owned())
}

/// Extracts a `Key: value` field from Linux `/proc` status or cpuinfo text.
/// Callers: `sample_rss_kib`, `collect_host_metadata`.
/// Related: `HostMetadata`.
// Topic: r9 p1 telemetry
fn parse_proc_field(content: &str, key: &str) -> Option<String> {
    for line in content.lines() {
        if let Some((lhs, rhs)) = line.split_once(':') {
            if lhs.trim() == key {
                let val = rhs.trim();
                if !val.is_empty() {
                    return Some(val.to_owned());
                }
            }
        }
    }
    None
}

/// Reads current/peak process resident memory in KiB from `/proc/self/status` on Linux.
/// Returns `None` cleanly on Windows/macOS where zero-unsafe stdlib has no `/proc` interface.
/// Callers: `runner` measurement helpers.
/// Related: `parse_proc_field`.
// Topic: r9 p1 telemetry
pub(crate) fn sample_rss_kib() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    let raw = parse_proc_field(&status, "VmHWM").or_else(|| parse_proc_field(&status, "VmRSS"))?;
    raw.split_whitespace().next()?.parse::<u64>().ok()
}

/// Detects x86/x86-64 SIMD feature flags via Rust stdlib when `/proc/cpuinfo` is absent.
/// Callers: `collect_host_metadata`.
/// Related: `HostMetadata`.
// Topic: r9 p1 telemetry
fn detect_fallback_cpu_flags() -> String {
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    {
        let mut flags = Vec::new();
        if std::arch::is_x86_feature_detected!("sse2") {
            flags.push("sse2");
        }
        if std::arch::is_x86_feature_detected!("sse4.2") {
            flags.push("sse4.2");
        }
        if std::arch::is_x86_feature_detected!("avx") {
            flags.push("avx");
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            flags.push("avx2");
        }
        if std::arch::is_x86_feature_detected!("avx512f") {
            flags.push("avx512f");
        }
        if flags.is_empty() {
            "unavailable".to_owned()
        } else {
            flags.join(" ")
        }
    }
    #[cfg(not(any(target_arch = "x86", target_arch = "x86_64")))]
    {
        "unavailable".to_owned()
    }
}

/// Collects portable host metadata gracefully across Linux, Windows, and macOS without external tools.
/// Never fabricates restricted hardware metrics; records `"unavailable"` explicitly.
/// Callers: `runner::run_p1_suite`.
/// Related: `detect_git_commit`, `detect_fallback_cpu_flags`, `parse_proc_field`.
// Topic: r9 p1 telemetry
pub(crate) fn collect_host_metadata() -> HostMetadata {
    let logical_cores = thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(1);
    let kernel = fs::read_to_string("/proc/version")
        .ok()
        .map(|s| s.trim().to_owned())
        .or_else(|| env::var("OS").ok())
        .unwrap_or_else(|| "unavailable".to_owned());
    let cpuinfo = fs::read_to_string("/proc/cpuinfo").ok();
    let cpu_model = cpuinfo
        .as_deref()
        .and_then(|s| parse_proc_field(s, "model name").or_else(|| parse_proc_field(s, "Model")))
        .or_else(|| env::var("PROCESSOR_IDENTIFIER").ok())
        .unwrap_or_else(|| "unavailable".to_owned());
    let cpu_flags = cpuinfo
        .as_deref()
        .and_then(|s| parse_proc_field(s, "flags").or_else(|| parse_proc_field(s, "Features")))
        .unwrap_or_else(detect_fallback_cpu_flags);
    let proc_status = fs::read_to_string("/proc/self/status").ok();
    let affinity = proc_status
        .as_deref()
        .and_then(|s| parse_proc_field(s, "Cpus_allowed_list"))
        .unwrap_or_else(|| "unavailable (host OS scheduler default; no affinity pin)".to_owned());
    let governor = fs::read_to_string("/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor")
        .ok()
        .map(|s| s.trim().to_owned())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unavailable".to_owned());
    let rss_method = if proc_status.is_some() {
        "/proc/self/status VmHWM/VmRSS (KiB)".to_owned()
    } else {
        "unavailable (portable zero-unsafe stdlib; no /proc on host OS)".to_owned()
    };
    HostMetadata {
        commit: detect_git_commit(),
        os: env::consts::OS.to_owned(),
        arch: env::consts::ARCH.to_owned(),
        kernel,
        cpu_model,
        cpu_flags,
        logical_cores,
        affinity,
        governor,
        rss_method,
    }
}

/// Computes exact median of a sorted non-empty slice of `f64` values.
/// Callers: `compute_timing_stats`.
/// Related: `TimingStats`.
// Topic: r9 p1 telemetry
fn sorted_median_f64(sorted: &[f64]) -> f64 {
    let n = sorted.len();
    if n == 0 {
        return 0.0;
    }
    if n % 2 == 1 {
        sorted[n / 2]
    } else {
        0.5 * (sorted[n / 2 - 1] + sorted[n / 2])
    }
}

/// Computes median, IQR, MAD, unbiased sample stddev, p95, p99, min, and max from raw ns samples.
/// Callers: `build_summary_row`, `tests::p1_statistics_and_cli_validation`.
/// Related: `sorted_median_f64`, `TimingStats`.
// Topic: r9 p1 telemetry
pub(crate) fn compute_timing_stats(samples: &[u64]) -> TimingStats {
    if samples.is_empty() {
        return TimingStats {
            median_ns: 0.0,
            iqr_ns: 0.0,
            mad_ns: 0.0,
            stddev_ns: 0.0,
            p95_ns: 0,
            p99_ns: 0,
            min_ns: 0,
            max_ns: 0,
        };
    }
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let n = sorted.len();
    let as_f64: Vec<f64> = sorted.iter().map(|&v| v as f64).collect();
    let median_ns = sorted_median_f64(&as_f64);
    let (lower, upper) = if n == 1 {
        (&as_f64[..], &as_f64[..])
    } else if n % 2 == 1 {
        (&as_f64[..n / 2], &as_f64[n / 2 + 1..])
    } else {
        (&as_f64[..n / 2], &as_f64[n / 2..])
    };
    let iqr_ns = (sorted_median_f64(upper) - sorted_median_f64(lower)).max(0.0);
    let mut abs_devs: Vec<f64> = as_f64.iter().map(|&x| (x - median_ns).abs()).collect();
    abs_devs.sort_by(|a, b| a.total_cmp(b));
    let mad_ns = sorted_median_f64(&abs_devs);
    let mean = as_f64.iter().sum::<f64>() / (n as f64);
    let stddev_ns = if n > 1 {
        let sum_sq: f64 = as_f64.iter().map(|&x| (x - mean) * (x - mean)).sum();
        (sum_sq / ((n - 1) as f64)).sqrt()
    } else {
        0.0
    };
    let rank_idx = |pct: usize| -> usize {
        let pos = (pct * n).div_ceil(100);
        pos.saturating_sub(1).min(n - 1)
    };
    TimingStats {
        median_ns,
        iqr_ns,
        mad_ns,
        stddev_ns,
        p95_ns: sorted[rank_idx(95)],
        p99_ns: sorted[rank_idx(99)],
        min_ns: sorted[0],
        max_ns: sorted[n - 1],
    }
}

/// Escapes a UTF-8 string into a valid RFC 8259 JSON string literal body.
/// Callers: `append_json_artifacts_and_env`, `append_json_caveats`.
/// Related: `write_json_report`.
// Topic: r9 p1 telemetry
fn json_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 4);
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let code = c as u32;
                out.push_str(&format!("\\u{code:04x}"));
            }
            c => out.push(c),
        }
    }
    out
}

/// Summarizes raw samples for one `(workload, workers)` cell and computes speedup vs `p1_median`.
/// Callers: `runner::aggregate_p1_summaries`.
/// Related: `compute_timing_stats`, `SummaryRow`.
// Topic: r9 p1 harness
pub(crate) fn build_summary_row(
    workload: &'static str,
    items: u64,
    workers: usize,
    warmup: usize,
    rows: &[RawSampleRow],
    p1_median_ns: Option<f64>,
) -> SummaryRow {
    let e2e_vec: Vec<u64> = rows.iter().map(|r| r.timings.end_to_end_ns).collect();
    let setup_vec: Vec<u64> = rows.iter().map(|r| r.timings.setup_ns).collect();
    let decode_vec: Vec<u64> = rows.iter().map(|r| r.timings.decode_ns).collect();
    let compute_vec: Vec<u64> = rows.iter().map(|r| r.timings.compute_ns).collect();
    let sync_vec: Vec<u64> = rows.iter().map(|r| r.timings.sync_ns).collect();
    let e2e = compute_timing_stats(&e2e_vec);
    let baseline = p1_median_ns.unwrap_or(e2e.median_ns);
    let speedup_vs_p1 = if e2e.median_ns > 0.0 {
        baseline / e2e.median_ns
    } else {
        1.0
    };
    let throughput_items_per_sec = if e2e.median_ns > 0.0 {
        (items as f64) * 1_000_000_000.0 / e2e.median_ns
    } else {
        0.0
    };
    SummaryRow {
        workload,
        items,
        workers,
        warmup,
        samples: rows.len(),
        e2e,
        setup_median_ns: compute_timing_stats(&setup_vec).median_ns,
        decode_median_ns: compute_timing_stats(&decode_vec).median_ns,
        compute_median_ns: compute_timing_stats(&compute_vec).median_ns,
        sync_median_ns: compute_timing_stats(&sync_vec).median_ns,
        speedup_vs_p1,
        efficiency: speedup_vs_p1 / (workers as f64),
        throughput_items_per_sec,
        aux_state_bytes: rows.first().map(|r| r.aux_state_bytes).unwrap_or(0),
        peak_rss_kib: rows.iter().filter_map(|r| r.rss_kib).max(),
        parity_verified: !rows.is_empty() && rows.iter().all(|r| r.parity_ok),
    }
}

/// Writes raw sample rows to a deterministic tab-separated values (`.tsv`) file.
/// Callers: `runner::write_p1_artifacts`.
/// Related: `RawSampleRow`, `write_summary_csv`.
// Topic: r9 p1 harness
pub(crate) fn write_samples_tsv(path: &Path, rows: &[RawSampleRow]) -> io::Result<()> {
    let mut file = fs::File::create(path)?;
    writeln!(
        file,
        "workload\titems\tworkers\tsample\tsetup_ns\tdecode_ns\tcompute_ns\tsync_ns\tend_to_end_ns\taux_state_bytes\trss_kib\tparity_ok\tresult_digest"
    )?;
    for r in rows {
        let rss = r
            .rss_kib
            .map(|k| k.to_string())
            .unwrap_or_else(|| "unavailable".to_owned());
        writeln!(
            file,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            r.workload,
            r.items,
            r.workers,
            r.sample_index,
            r.timings.setup_ns,
            r.timings.decode_ns,
            r.timings.compute_ns,
            r.timings.sync_ns,
            r.timings.end_to_end_ns,
            r.aux_state_bytes,
            rss,
            r.parity_ok,
            r.result_digest
        )?;
    }
    file.flush()
}

/// Writes summary statistics per `(workload, workers)` cell to a deterministic `.csv` file.
/// Callers: `runner::write_p1_artifacts`.
/// Related: `SummaryRow`, `write_samples_tsv`.
// Topic: r9 p1 harness
pub(crate) fn write_summary_csv(path: &Path, rows: &[SummaryRow]) -> io::Result<()> {
    let mut file = fs::File::create(path)?;
    writeln!(
        file,
        "workload,items,workers,warmup,samples,median_ns,iqr_ns,mad_ns,stddev_ns,p95_ns,p99_ns,min_ns,max_ns,setup_median_ns,decode_median_ns,compute_median_ns,sync_median_ns,speedup_vs_p1,efficiency,throughput_items_per_sec,aux_state_bytes,peak_rss_kib,parity_verified"
    )?;
    for r in rows {
        let rss = r
            .peak_rss_kib
            .map(|k| k.to_string())
            .unwrap_or_else(|| "unavailable".to_owned());
        writeln!(
            file,
            "{},{},{},{},{},{:.2},{:.2},{:.2},{:.2},{},{},{},{},{:.2},{:.2},{:.2},{:.2},{:.4},{:.4},{:.2},{},{},{}",
            r.workload,
            r.items,
            r.workers,
            r.warmup,
            r.samples,
            r.e2e.median_ns,
            r.e2e.iqr_ns,
            r.e2e.mad_ns,
            r.e2e.stddev_ns,
            r.e2e.p95_ns,
            r.e2e.p99_ns,
            r.e2e.min_ns,
            r.e2e.max_ns,
            r.setup_median_ns,
            r.decode_median_ns,
            r.compute_median_ns,
            r.sync_median_ns,
            r.speedup_vs_p1,
            r.efficiency,
            r.throughput_items_per_sec,
            r.aux_state_bytes,
            rss,
            r.parity_verified
        )?;
    }
    file.flush()
}

/// Builds the list of explicit TCB and host caveats embedded into the P1 JSON report.
/// Callers: `write_json_report`.
/// Related: `append_json_caveats`.
// Topic: r9 p1 harness
fn collect_report_caveats(meta: &HostMetadata, cfg: &CliConfig) -> Vec<String> {
    let mut caveats = vec![
        "Host Rust std::thread execution and OS scheduling/affinity/NUMA/syscalls are in the TCB and are not machine-code proved.".to_owned(),
        "Auxiliary state bytes report O(P) algorithm working state only, not total OS process RSS, thread stacks, or virtual reservations.".to_owned(),
        "Shared or desktop host timings vary with background load, SMT, and frequency scaling; final promotion requires pinned Linux x86-64 hardware.".to_owned(),
    ];
    if meta.os != "linux" {
        caveats.push(format!(
            "Measured on host OS '{}' (non-Linux): /proc RSS, CPU governor, affinity pin, and perf PMU counters are unavailable in portable zero-unsafe stdlib.",
            meta.os
        ));
    }
    if cfg.samples < MIN_P1_SAMPLES {
        caveats.push(format!(
            "Short sample run ({} < {}) invoked via --allow-short-samples; not a valid P1 evidence run.",
            cfg.samples, MIN_P1_SAMPLES
        ));
    }
    caveats
}

/// Appends the JSON header, artifact paths, and host environment metadata sections to `out`.
/// Callers: `write_json_report`.
/// Related: `json_escape`, `HostMetadata`.
// Topic: r9 p1 harness
fn append_json_artifacts_and_env(
    out: &mut String,
    meta: &HostMetadata,
    tsv_name: &str,
    csv_name: &str,
) {
    out.push_str("{\n  \"schema_version\": \"niyam-r9-p1-v1\",\n  \"protocol\": \"P1\",\n");
    out.push_str("  \"artifacts\": {\n");
    out.push_str(&format!(
        "    \"samples_tsv\": \"{}\",\n    \"summary_csv\": \"{}\"\n  }},\n",
        json_escape(tsv_name),
        json_escape(csv_name)
    ));
    out.push_str("  \"environment\": {\n");
    out.push_str(&format!(
        "    \"commit\": \"{}\",\n    \"os\": \"{}\",\n    \"arch\": \"{}\",\n",
        json_escape(&meta.commit),
        json_escape(&meta.os),
        json_escape(&meta.arch)
    ));
    out.push_str(&format!(
        "    \"kernel\": \"{}\",\n    \"cpu_model\": \"{}\",\n    \"cpu_flags\": \"{}\",\n",
        json_escape(&meta.kernel),
        json_escape(&meta.cpu_model),
        json_escape(&meta.cpu_flags)
    ));
    out.push_str(&format!(
        "    \"logical_cores\": {},\n    \"affinity\": \"{}\",\n    \"governor\": \"{}\",\n    \"rss_method\": \"{}\"\n  }},\n",
        meta.logical_cores,
        json_escape(&meta.affinity),
        json_escape(&meta.governor),
        json_escape(&meta.rss_method)
    ));
}

/// Appends declared resource bounds and parity gate counts as JSON objects to `out`.
/// Callers: `write_json_report`.
/// Related: `ParityGateReport`.
// Topic: r9 p1 harness
fn append_json_bounds_and_parity(out: &mut String, parity: &ParityGateReport) {
    out.push_str("  \"declared_bounds\": {\n");
    out.push_str(&format!(
        "    \"max_nodes\": {MAX_NODES},\n    \"max_edges\": {MAX_EDGES},\n    \"max_scalar_dag_nodes\": {MAX_SCALAR_DAG_NODES},\n"
    ));
    out.push_str(&format!(
        "    \"max_workers\": {MAX_WORKERS},\n    \"worker_stack_bytes\": {WORKER_STACK_BYTES},\n    \"max_worker_queue\": {MAX_WORKER_QUEUE},\n"
    ));
    out.push_str(&format!(
        "    \"max_channel_depth\": {MAX_CHANNEL_DEPTH},\n    \"max_partitions\": {MAX_PARTITIONS},\n    \"max_partition_payload_bytes\": {MAX_PARTITION_PAYLOAD_BYTES},\n"
    ));
    out.push_str(&format!(
        "    \"max_retries\": {MAX_RETRIES},\n    \"aux_slot_bytes\": {AUX_SLOT_BYTES},\n    \"aux_shared_bytes\": {AUX_SHARED_BYTES},\n"
    ));
    out.push_str(&format!(
        "    \"max_egraph_nodes\": {MAX_EGRAPH_NODES},\n    \"max_rewrite_steps\": {MAX_REWRITE_STEPS}\n  }},\n"
    ));
    out.push_str("  \"parity_gate\": {\n    \"passed\": true,\n");
    out.push_str(&format!(
        "    \"stream_cases_checked\": {},\n    \"dag_cases_checked\": {},\n    \"opt_cases_checked\": {},\n    \"dist_cases_checked\": {},\n    \"negative_cases_rejected\": {}\n  }},\n",
        parity.stream_cases_checked,
        parity.dag_cases_checked,
        parity.opt_cases_checked,
        parity.dist_cases_checked,
        parity.negative_cases_rejected
    ));
}

/// Appends the `summaries` JSON array entries formatted per `(workload, workers)` cell.
/// Callers: `write_json_report`.
/// Related: `SummaryRow`.
// Topic: r9 p1 harness
fn append_json_summaries(out: &mut String, summaries: &[SummaryRow]) {
    out.push_str("  \"summaries\": [\n");
    for (idx, r) in summaries.iter().enumerate() {
        let rss_json = r
            .peak_rss_kib
            .map(|k| k.to_string())
            .unwrap_or_else(|| "null".to_owned());
        let comma = if idx + 1 < summaries.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"workload\": \"{}\", \"items\": {}, \"workers\": {}, \"warmup\": {}, \"samples\": {}, \"median_ns\": {:.2}, \"iqr_ns\": {:.2}, \"mad_ns\": {:.2}, \"stddev_ns\": {:.2}, \"p95_ns\": {}, \"p99_ns\": {}, \"min_ns\": {}, \"max_ns\": {}, \"setup_median_ns\": {:.2}, \"decode_median_ns\": {:.2}, \"compute_median_ns\": {:.2}, \"sync_median_ns\": {:.2}, \"speedup_vs_p1\": {:.4}, \"efficiency\": {:.4}, \"throughput_items_per_sec\": {:.2}, \"aux_state_bytes\": {}, \"peak_rss_kib\": {}, \"parity_verified\": {}}}{}\n",
            r.workload, r.items, r.workers, r.warmup, r.samples,
            r.e2e.median_ns, r.e2e.iqr_ns, r.e2e.mad_ns, r.e2e.stddev_ns,
            r.e2e.p95_ns, r.e2e.p99_ns, r.e2e.min_ns, r.e2e.max_ns,
            r.setup_median_ns, r.decode_median_ns, r.compute_median_ns, r.sync_median_ns,
            r.speedup_vs_p1, r.efficiency, r.throughput_items_per_sec,
            r.aux_state_bytes, rss_json, r.parity_verified, comma
        ));
    }
    out.push_str("  ],\n");
}

/// Appends the `caveats` JSON array and closing root brace to `out`.
/// Callers: `write_json_report`.
/// Related: `collect_report_caveats`, `json_escape`.
// Topic: r9 p1 harness
fn append_json_caveats(out: &mut String, caveats: &[String]) {
    out.push_str("  \"caveats\": [\n");
    for (idx, c) in caveats.iter().enumerate() {
        let comma = if idx + 1 < caveats.len() { "," } else { "" };
        out.push_str(&format!("    \"{}\"{}\n", json_escape(c), comma));
    }
    out.push_str("  ]\n}\n");
}

/// Writes the full P1 JSON manifest with metadata, bounds, parity report, summaries, and caveats.
/// Callers: `runner::write_p1_artifacts`.
/// Related: `append_json_artifacts_and_env`, `append_json_bounds_and_parity`, `append_json_summaries`, `append_json_caveats`.
// Topic: r9 p1 harness
pub(crate) fn write_json_report(
    path: &Path,
    meta: &HostMetadata,
    cfg: &CliConfig,
    parity: &ParityGateReport,
    summaries: &[SummaryRow],
    tsv_name: &str,
    csv_name: &str,
) -> io::Result<()> {
    let caveats = collect_report_caveats(meta, cfg);
    let mut out = String::with_capacity(4096);
    append_json_artifacts_and_env(&mut out, meta, tsv_name, csv_name);
    append_json_bounds_and_parity(&mut out, parity);
    append_json_summaries(&mut out, summaries);
    append_json_caveats(&mut out, &caveats);
    let mut file = fs::File::create(path)?;
    file.write_all(out.as_bytes())?;
    file.flush()
}
