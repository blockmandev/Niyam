//! Workload D: Bounded E6 distributed partition-merge and backpressure receipt replay.

use crate::{
    common::{
        duration_ns, sha256, PhaseTimings, MAX_CHANNEL_DEPTH, MAX_PARTITIONS,
        MAX_PARTITION_PAYLOAD_BYTES, MAX_RETRIES, WORKER_STACK_BYTES,
    },
    stream::{partition_bounds, validate_stream_params},
};
use std::{
    hint::black_box,
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc::sync_channel,
    },
    thread::{self, ScopedJoinHandle},
    time::Instant,
};

/// Signed/authenticated partition receipt emitted by one E6 partition worker.
/// Mirrors `NiyamScalableExecution.PartitionReceipt` with cryptographic SHA-256 framing.
/// Callers: `verify_and_merge_receipts`, `run_distributed_partition_merge`, `parity`, `tests`.
/// Related: `compute_receipt_digest`, `proofs/ExecutionGraph.lean`.
// Topic: r9 dist engine
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PartitionReceipt {
    pub(crate) part_id: usize,
    pub(crate) lo: u64,
    pub(crate) hi: u64,
    pub(crate) result: Option<u64>,
    pub(crate) tested: u64,
    pub(crate) payload_bytes: usize,
    pub(crate) attempt: usize,
    pub(crate) digest: [u8; 32],
}

/// Computes the canonical SHA-256 frame digest over a partition receipt's immutable fields.
/// Callers: `validate_partition_receipt`, `scan_partition_receipt`, `parity`, `tests`.
/// Related: `common::sha256`, `PartitionReceipt`.
// Topic: r9 dist engine
pub(crate) fn compute_receipt_digest(
    part_id: usize,
    lo: u64,
    hi: u64,
    result: Option<u64>,
    payload_bytes: usize,
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(41);
    buf.extend_from_slice(&(part_id as u64).to_le_bytes());
    buf.extend_from_slice(&lo.to_le_bytes());
    buf.extend_from_slice(&hi.to_le_bytes());
    match result {
        Some(r) => {
            buf.push(1);
            buf.extend_from_slice(&r.to_le_bytes());
        }
        None => {
            buf.push(0);
            buf.extend_from_slice(&0u64.to_le_bytes());
        }
    }
    buf.extend_from_slice(&(payload_bytes as u64).to_le_bytes());
    sha256(&buf)
}

/// Validates one partition receipt's partition ID, payload quota, retry cap, and SHA-256 digest.
/// Callers: `verify_and_merge_receipts`.
/// Related: `compute_receipt_digest`, `MAX_PARTITION_PAYLOAD_BYTES`, `MAX_RETRIES`.
// Topic: r9 dist engine
fn validate_partition_receipt(
    r: &PartitionReceipt,
    expected_partitions: usize,
) -> Result<(), &'static str> {
    if r.part_id >= expected_partitions {
        return Err("E_DIST_PART: partition id out of bounds");
    }
    if r.payload_bytes > MAX_PARTITION_PAYLOAD_BYTES {
        return Err("E_DIST_QUOTA: single partition payload exceeds 1 MiB");
    }
    if r.attempt > MAX_RETRIES {
        return Err("E_DIST_RETRY: partition retry budget exceeded");
    }
    let expected = compute_receipt_digest(r.part_id, r.lo, r.hi, r.result, r.payload_bytes);
    if r.digest != expected {
        return Err("E_DIST_DIGEST: forged or corrupted partition digest");
    }
    Ok(())
}

/// Computes the deterministic associative least root between two optional partition outcomes.
/// Callers: `verify_and_merge_receipts`.
/// Related: `proofs/ExecutionGraph.lean`.
// Topic: r9 dist engine
fn min_optional_root(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (None, rhs) => rhs,
        (lhs, None) => lhs,
        (Some(x), Some(y)) => Some(x.min(y)),
    }
}

/// Verifies all partition receipts against quotas, digests, conflict checks, and completeness,
/// returning the deterministic least matching root independent of arrival permutation.
/// Callers: `run_distributed_partition_merge`, `parity`, `tests`.
/// Related: `validate_partition_receipt`, `min_optional_root`.
// Topic: r9 dist engine
pub(crate) fn verify_and_merge_receipts(
    receipts: &[PartitionReceipt],
    expected_partitions: usize,
) -> Result<Option<u64>, &'static str> {
    if !(1..=MAX_PARTITIONS).contains(&expected_partitions) {
        return Err("E_DIST_QUOTA: partition count out of bounds 1..=64");
    }
    let mut seen: Vec<Option<(Option<u64>, [u8; 32])>> = vec![None; expected_partitions];
    let mut total_payload = 0usize;
    let mut best: Option<u64> = None;

    for r in receipts {
        validate_partition_receipt(r, expected_partitions)?;
        if let Some((prev_res, prev_dig)) = seen[r.part_id] {
            if prev_res != r.result || prev_dig != r.digest {
                return Err("E_DIST_CONFLICT: conflicting duplicate partition receipt");
            }
            continue;
        }
        total_payload = total_payload
            .checked_add(r.payload_bytes)
            .ok_or("E_DIST_QUOTA: aggregate payload overflow")?;
        if total_payload > MAX_PARTITIONS * MAX_PARTITION_PAYLOAD_BYTES {
            return Err("E_DIST_QUOTA: aggregate payload exceeds 64 MiB");
        }
        seen[r.part_id] = Some((r.result, r.digest));
        best = min_optional_root(best, r.result);
    }

    if seen.iter().any(Option::is_none) {
        return Err("E_DIST_MISSING: incomplete partition set");
    }
    Ok(best)
}

/// Scans one contiguous partition `[start, end)` and constructs its authenticated `PartitionReceipt`.
/// Callers: `run_distributed_partition_merge`, `run_partition_workers`.
/// Related: `compute_receipt_digest`.
// Topic: r9 dist engine
fn scan_partition_receipt(
    part_id: usize,
    start: u64,
    end: u64,
    divisor: u64,
) -> PartitionReceipt {
    let mut found = None;
    let mut tested = 0u64;
    for root in start..end {
        tested += 1;
        let sq = black_box(root) * black_box(root);
        if sq % divisor == 0 {
            found = Some(root);
            break;
        }
    }
    let payload_bytes = 64usize;
    let digest = compute_receipt_digest(part_id, start, end, found, payload_bytes);
    PartitionReceipt {
        part_id,
        lo: start,
        hi: end,
        result: found,
        tested,
        payload_bytes,
        attempt: 0,
        digest,
    }
}

/// Joins all partition worker handles and surfaces the first worker error or panic cleanly.
/// Callers: `run_partition_workers`.
/// Related: `PartitionReceipt`.
// Topic: r9 dist engine
fn join_partition_handles(
    handles: Vec<ScopedJoinHandle<'_, Result<(), &'static str>>>,
) -> Result<(), &'static str> {
    let mut first_err = None;
    for handle in handles {
        match handle.join() {
            Ok(Ok(())) => {}
            Ok(Err(e)) => {
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
            Err(_) => {
                if first_err.is_none() {
                    first_err = Some("E_DIST: partition worker panicked");
                }
            }
        }
    }
    match first_err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Runs bounded partition workers over a capacity-bounded `sync_channel`, draining `rx` inside
/// `thread::scope` before joining handles so narrow channels (`channel_depth < eff`) cannot deadlock.
/// Returns `(receipts, compute_ns, sync_ns)`.
/// Callers: `run_distributed_partition_merge`.
/// Related: `scan_partition_receipt`, `join_partition_handles`.
// Topic: r9 dist engine
fn run_partition_workers(
    descriptors: &[(usize, u64, u64)],
    divisor: u64,
    channel_depth: usize,
) -> Result<(Vec<PartitionReceipt>, u64, u64), &'static str> {
    let eff = descriptors.len();
    let t_exec = Instant::now();
    let worker_max = AtomicU64::new(0);
    let mut received = Vec::with_capacity(eff);
    let scope_res: Result<(), &'static str> = thread::scope(|scope| {
        let (tx, rx) = sync_channel::<PartitionReceipt>(channel_depth.min(eff));
        let mut handles = Vec::with_capacity(eff);
        for &(part_id, start, end) in descriptors {
            let tx_i = tx.clone();
            let max_ref = &worker_max;
            let handle = thread::Builder::new()
                .stack_size(WORKER_STACK_BYTES)
                .spawn_scoped(scope, move || -> Result<(), &'static str> {
                    let tw = Instant::now();
                    let receipt = scan_partition_receipt(part_id, start, end, divisor);
                    max_ref.fetch_max(duration_ns(tw.elapsed()), Ordering::Relaxed);
                    tx_i.send(receipt)
                        .map_err(|_| "E_DIST_CHAN: receiver closed early")
                })
                .map_err(|_| "E_DIST: partition worker spawn failed")?;
            handles.push(handle);
        }
        drop(tx);
        for rec in rx {
            received.push(rec);
        }
        join_partition_handles(handles)
    });
    scope_res?;
    let full_ns = duration_ns(t_exec.elapsed());
    let max_w = worker_max.into_inner().min(full_ns);
    Ok((received, max_w, full_ns.saturating_sub(max_w)))
}

/// Executes a bounded E6 K-partition first-match job over bounded backpressure channels
/// (`sync_channel`), verifying SHA-256 receipts and deterministic order-independent merge.
/// Callers: `parity`, `runner::measure_dist_samples`, `tests`.
/// Related: `run_partition_workers`, `verify_and_merge_receipts`.
// Topic: r9 dist engine
pub(crate) fn run_distributed_partition_merge(
    lo: u64,
    hi: u64,
    divisor: u64,
    partitions: usize,
    channel_depth: usize,
) -> Result<(Option<u64>, Vec<PartitionReceipt>, PhaseTimings), &'static str> {
    let t_total = Instant::now();
    let t_setup = Instant::now();
    validate_stream_params(lo, hi, divisor, partitions)?;
    if !(1..=MAX_CHANNEL_DEPTH).contains(&channel_depth) {
        return Err("E_DIST_QUOTA: channel depth out of bounds 1..=64");
    }
    let count = hi - lo + 1;
    let eff = (partitions as u64).min(count) as usize;
    let setup_ns = duration_ns(t_setup.elapsed());

    let t_decode = Instant::now();
    let mut descriptors = Vec::with_capacity(eff);
    for i in 0..eff {
        let (start, end) = partition_bounds(lo, count, eff, i);
        descriptors.push((i, start, end));
    }
    let decode_ns = duration_ns(t_decode.elapsed());

    let (receipts, compute_ns, sync_ns) = if eff == 1 {
        let t_exec = Instant::now();
        let (part_id, start, end) = descriptors[0];
        let receipt = scan_partition_receipt(part_id, start, end, divisor);
        (vec![receipt], duration_ns(t_exec.elapsed()), 0u64)
    } else {
        run_partition_workers(&descriptors, divisor, channel_depth)?
    };

    let t_merge = Instant::now();
    let merged = verify_and_merge_receipts(&receipts, eff)?;
    let merge_ns = duration_ns(t_merge.elapsed());
    let end_to_end_ns = duration_ns(t_total.elapsed());
    Ok((
        merged,
        receipts,
        PhaseTimings {
            setup_ns,
            decode_ns,
            compute_ns,
            sync_ns: sync_ns.saturating_add(merge_ns),
            end_to_end_ns,
        },
    ))
}
