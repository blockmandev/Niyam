//! Workload A: Bounded scalable first-match square-divisibility stream engine (E1/E3/E4).

use crate::common::{duration_ns, PhaseTimings, MAX_ROOT, MAX_WORKERS, WORKER_STACK_BYTES};
use std::{
    hint::black_box,
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::Instant,
};

/// Deterministic first-match stream outcome pairing the least matching root with tested count.
/// Mirrors `execution_graph.rs::Search` and `NativeStream.lean::Search`.
/// Callers: `stream_square_oracle`, `symbolic_square_9999`, `stream_square_parallel`, `parity`, `runner`.
/// Related: `proofs/NativeStream.lean`, `proofs/ExecutionGraph.lean`.
// Topic: r9 stream engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StreamOutcome {
    pub(crate) root: Option<u64>,
    pub(crate) square: Option<u64>,
    pub(crate) tested: u64,
    pub(crate) effective_workers: usize,
}

/// Validates inclusive stream range `[lo, hi]`, nonzero divisor, and worker count `1..=64`.
/// Fails closed on out-of-contract parameters before allocating or spawning threads.
/// Callers: `stream_square_oracle`, `symbolic_square_9999`, `stream_square_parallel`, `dist::run_distributed_partition_merge`.
/// Related: `MAX_ROOT`, `MAX_WORKERS`.
// Topic: r9 stream engine
pub(crate) fn validate_stream_params(
    lo: u64,
    hi: u64,
    divisor: u64,
    workers: usize,
) -> Result<(), &'static str> {
    if lo > hi || hi > MAX_ROOT || divisor == 0 {
        return Err("E_STREAM: require lo <= hi <= 4294967295 and divisor > 0");
    }
    if !(1..=MAX_WORKERS).contains(&workers) {
        return Err("E_STREAM: workers must be in 1..=64");
    }
    Ok(())
}

/// Computes contiguous half-open partition `[start, end)` for worker `i` over `count` items.
/// Matches `NiyamExecutionGraph.boundary` and `NiyamScalableStream.chunkStart`.
/// Callers: `stream_square_parallel`, `dist::run_distributed_partition_merge`, `tests`.
/// Related: `proofs/ExecutionGraph.lean`, `proofs/NativeStream.lean`.
// Topic: r9 stream engine
pub(crate) fn partition_bounds(lo: u64, count: u64, workers: usize, i: usize) -> (u64, u64) {
    let w = workers as u64;
    (
        lo + count * (i as u64) / w,
        lo + count * ((i + 1) as u64) / w,
    )
}

/// Sequential reference oracle for deterministic first-match square divisibility.
/// Called before timing runs to verify worker-count-independent parity.
/// Callers: `parity::verify_stream_parity`, `parity::verify_dist_parity`, `runner::prepare_benchmark_fixtures`, `tests`.
/// Related: `stream_square_parallel`.
// Topic: r9 stream engine
pub(crate) fn stream_square_oracle(
    lo: u64,
    hi: u64,
    divisor: u64,
) -> Result<StreamOutcome, &'static str> {
    validate_stream_params(lo, hi, divisor, 1)?;
    let mut tested = 0u64;
    for root in lo..=hi {
        tested += 1;
        let sq = root * root;
        if sq % divisor == 0 {
            return Ok(StreamOutcome {
                root: Some(root),
                square: Some(sq),
                tested,
                effective_workers: 1,
            });
        }
    }
    Ok(StreamOutcome {
        root: None,
        square: None,
        tested,
        effective_workers: 1,
    })
}

/// Narrow exact symbolic shortcut for `9999 | n^2 <-> 3333 | n`, matching `EXECUTION_GRAPH.md`.
/// Independently verifies its candidate witness before returning.
/// Callers: `parity::verify_stream_parity`.
/// Related: `EXECUTION_GRAPH.md`, `stream_square_oracle`.
// Topic: r9 stream engine
pub(crate) fn symbolic_square_9999(lo: u64, hi: u64) -> Result<StreamOutcome, &'static str> {
    validate_stream_params(lo, hi, 9999, 1)?;
    let candidate = lo.div_ceil(3333) * 3333;
    if candidate <= hi {
        let sq = candidate * candidate;
        if sq % 9999 != 0 {
            return Err("E_STREAM: symbolic witness verification failed");
        }
        Ok(StreamOutcome {
            root: Some(candidate),
            square: Some(sq),
            tested: 1,
            effective_workers: 1,
        })
    } else {
        Ok(StreamOutcome {
            root: None,
            square: None,
            tested: 0,
            effective_workers: 1,
        })
    }
}

/// Runs the single-worker fast path over `[start, end)` and stores results into shared atomics.
/// Returns `(compute_ns, sync_ns)` so `stream_square_parallel` stays concise.
/// Callers: `stream_square_parallel`.
/// Related: `run_stream_workers`.
// Topic: r9 stream engine
fn scan_interval_single(
    start: u64,
    end: u64,
    divisor: u64,
    best: &AtomicU64,
    tested: &AtomicU64,
) -> (u64, u64) {
    let t_compute = Instant::now();
    let mut local_tested = 0u64;
    let mut found = u64::MAX;
    for root in start..end {
        local_tested += 1;
        let sq = black_box(root) * black_box(root);
        if sq % divisor == 0 {
            found = root;
            break;
        }
    }
    let compute_ns = duration_ns(t_compute.elapsed());
    let t_sync = Instant::now();
    if found != u64::MAX {
        best.store(found, Ordering::Relaxed);
    }
    tested.store(local_tested, Ordering::Relaxed);
    (compute_ns, duration_ns(t_sync.elapsed()))
}

/// Scans one worker partition `[start, end)` with relaxed atomic early cutoff on `best`.
/// Records worker compute duration into `max_ns` and increments `tested`.
/// Callers: `run_stream_workers`.
/// Related: `scan_interval_single`.
// Topic: r9 stream engine
fn scan_interval_worker(
    start: u64,
    end: u64,
    divisor: u64,
    best: &AtomicU64,
    tested: &AtomicU64,
    max_ns: &AtomicU64,
) {
    let tw = Instant::now();
    let mut local_tested = 0u64;
    for root in start..end {
        if root >= best.load(Ordering::Relaxed) {
            break;
        }
        local_tested += 1;
        let sq = black_box(root) * black_box(root);
        if sq % divisor == 0 {
            best.fetch_min(root, Ordering::Relaxed);
            break;
        }
    }
    max_ns.fetch_max(duration_ns(tw.elapsed()), Ordering::Relaxed);
    tested.fetch_add(local_tested, Ordering::Relaxed);
}

/// Executes `intervals` across fixed-stack scoped worker threads and joins every handle cleanly.
/// Returns `(compute_ns, sync_ns)` where `compute_ns` is the slowest worker duration.
/// Callers: `stream_square_parallel`.
/// Related: `scan_interval_worker`.
// Topic: r9 stream engine
fn run_stream_workers(
    intervals: &[(u64, u64)],
    divisor: u64,
    best: &AtomicU64,
    tested: &AtomicU64,
) -> Result<(u64, u64), &'static str> {
    let t_start = Instant::now();
    let worker_compute_max = AtomicU64::new(0);
    let scope_res: Result<(), &'static str> = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(intervals.len());
        for &(start, end) in intervals {
            let max_ref = &worker_compute_max;
            let handle = thread::Builder::new()
                .stack_size(WORKER_STACK_BYTES)
                .spawn_scoped(scope, move || {
                    scan_interval_worker(start, end, divisor, best, tested, max_ref);
                })
                .map_err(|_| "E_STREAM: scoped worker spawn failed")?;
            handles.push(handle);
        }
        let mut join_err = None;
        for handle in handles {
            if handle.join().is_err() && join_err.is_none() {
                join_err = Some("E_STREAM: scoped worker panicked");
            }
        }
        match join_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    });
    scope_res?;
    let full_exec_ns = duration_ns(t_start.elapsed());
    let max_worker_ns = worker_compute_max.into_inner().min(full_exec_ns);
    Ok((max_worker_ns, full_exec_ns.saturating_sub(max_worker_ns)))
}

/// Runs bounded P-worker first-match square search with separated setup/decode/compute/sync timing.
/// Uses fixed `WORKER_STACK_BYTES` scoped threads and O(P) auxiliary state.
/// Callers: `parity`, `runner::measure_stream_samples`, `tests`.
/// Related: `scan_interval_single`, `run_stream_workers`.
// Topic: r9 stream engine
pub(crate) fn stream_square_parallel(
    lo: u64,
    hi: u64,
    divisor: u64,
    workers: usize,
) -> Result<(StreamOutcome, PhaseTimings), &'static str> {
    let t_total = Instant::now();
    let t_setup = Instant::now();
    validate_stream_params(lo, hi, divisor, workers)?;
    let count = hi - lo + 1;
    let effective = (workers as u64).min(count) as usize;
    let best = AtomicU64::new(u64::MAX);
    let tested = AtomicU64::new(0);
    let setup_ns = duration_ns(t_setup.elapsed());

    let t_decode = Instant::now();
    let mut intervals = Vec::with_capacity(effective);
    for i in 0..effective {
        intervals.push(partition_bounds(lo, count, effective, i));
    }
    let decode_ns = duration_ns(t_decode.elapsed());

    let (compute_ns, sync_ns) = if effective == 1 {
        let (start, end) = intervals[0];
        scan_interval_single(start, end, divisor, &best, &tested)
    } else {
        run_stream_workers(&intervals, divisor, &best, &tested)?
    };

    let end_to_end_ns = duration_ns(t_total.elapsed());
    let root_raw = best.into_inner();
    let root = (root_raw != u64::MAX).then_some(root_raw);
    let square = root.map(|r| r * r);
    Ok((
        StreamOutcome {
            root,
            square,
            tested: tested.into_inner(),
            effective_workers: effective,
        },
        PhaseTimings {
            setup_ns,
            decode_ns,
            compute_ns,
            sync_ns,
            end_to_end_ns,
        },
    ))
}
