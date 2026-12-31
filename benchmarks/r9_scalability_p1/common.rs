//! Shared bounds constants, FIPS 180-4 SHA-256 digesting, and phase-timing types
//! for the standalone r9 P1 scalability benchmark and parity harness.

use std::time::Duration;

/// Maximum admitted nodes in bounded host/parallel Kahn execution graphs.
/// Mirrors `MAX_NODES = 100_000` in `EXECUTION_GRAPH.md` and `ExecutionGraph.lean`.
/// Callers: `dag::build_kahn_graph`, `runner::validate_cli_config`, `report::append_json_bounds_and_parity`.
/// Related: `EXECUTION_GRAPH.md`, `proofs/ExecutionGraph.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_NODES: usize = 100_000;

/// Maximum admitted directed edges in bounded Kahn execution graphs.
/// Mirrors `MAX_EDGES = 500_000` in `EXECUTION_GRAPH.md` and `ExecutionGraph.lean`.
/// Callers: `dag::build_kahn_graph`, `report::append_json_bounds_and_parity`.
/// Related: `EXECUTION_GRAPH.md`, `proofs/ExecutionGraph.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_EDGES: usize = 500_000;

/// Maximum admitted nodes in source-bound typed scalar DAGs (E2/E4).
/// Mirrors `maxDagNodes = 256` in `COMPILER_DAG.md` and `CompilerDag.lean`.
/// Callers: `dag::audit_scalar_dag`, `report::append_json_bounds_and_parity`.
/// Related: `COMPILER_DAG.md`, `proofs/CompilerDag.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_SCALAR_DAG_NODES: usize = 256;

/// Maximum concurrent workers P admitted for E1/E4/E6 parallel execution.
/// Mirrors `MAX_WORKERS = 64` in `EXECUTION_GRAPH.md`, `NativeStream.lean`, and `ternary-parallel.rs`.
/// Callers: `stream::validate_stream_params`, `dag`, `opt`, `runner::parse_workers_csv`.
/// Related: `benchmarks/ternary-parallel.rs`.
// Topic: r9 p1 bounds
pub(crate) const MAX_WORKERS: usize = 64;

/// Maximum admitted unsigned root for U64-safe squaring (`u32::MAX`).
/// Mirrors `maxRoot = 4_294_967_295` in `NativeStream.lean` and `ExecutionGraph.lean`.
/// Callers: `stream::validate_stream_params`, `runner::apply_range_flag`, `parity`.
/// Related: `proofs/NativeStream.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_ROOT: u64 = u32::MAX as u64;

/// Fixed per-worker thread stack budget in bytes (256 KiB), matching `ternary-parallel.rs`.
/// Callers: `stream`, `dag`, `opt`, `dist`, `report::append_json_bounds_and_parity`.
/// Related: `benchmarks/ternary-parallel.rs::STACK`.
// Topic: r9 p1 bounds
pub(crate) const WORKER_STACK_BYTES: usize = 256 * 1024;

/// Maximum per-worker ready-queue descriptors in bounded E4 DAG level scheduling.
/// Mirrors `maxWorkerQueue = 1024` in `ExecutionGraph.lean`.
/// Callers: `dag::dispatch_all_kahn_buckets`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/ExecutionGraph.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_WORKER_QUEUE: usize = 1024;

/// Maximum bounded backpressure channel depth per peer in E6 streaming/distributed replay.
/// Mirrors `maxChannelDepth = 64` in `ExecutionGraph.lean`.
/// Callers: `dist::run_distributed_partition_merge`, `parity`, `runner`.
/// Related: `proofs/ExecutionGraph.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_CHANNEL_DEPTH: usize = 64;

/// Maximum admitted distributed partitions K in E6 partition-merge batches.
/// Mirrors `maxPartitions = 64` in `ExecutionGraph.lean`.
/// Callers: `dist::verify_and_merge_receipts`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/ExecutionGraph.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_PARTITIONS: usize = 64;

/// Maximum payload bytes per distributed partition frame (1 MiB).
/// Mirrors `maxPartitionPayloadBytes = 1_048_576` in `ExecutionGraph.lean`.
/// Callers: `dist::validate_partition_receipt`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/ExecutionGraph.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_PARTITION_PAYLOAD_BYTES: usize = 1_048_576;

/// Maximum idempotent retry attempts per partition before failing closed.
/// Mirrors `maxRetries = 3` in `ExecutionGraph.lean`.
/// Callers: `dist::validate_partition_receipt`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/ExecutionGraph.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_RETRIES: usize = 3;

/// Fixed per-worker auxiliary streaming state budget in bytes (interval + cursor + counters).
/// Mirrors `auxSlotBytes = 64` in `ExecutionGraph.lean` and `NativeStream.lean`.
/// Callers: `aux_stream_state_bytes`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/NativeStream.lean`.
// Topic: r9 p1 bounds
pub(crate) const AUX_SLOT_BYTES: usize = 64;

/// Fixed shared coordination state budget in bytes (atomic best root + tested counter).
/// Mirrors `auxSharedBytes = 64` in `ExecutionGraph.lean` and `NativeStream.lean`.
/// Callers: `aux_stream_state_bytes`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/NativeStream.lean`.
// Topic: r9 p1 bounds
pub(crate) const AUX_SHARED_BYTES: usize = 64;

/// Maximum admitted e-graph/AST nodes for bounded E5 active rewriting.
/// Mirrors `maxEgraphNodes = 4096` in `OptimizationLaws.lean`.
/// Callers: `opt::rewrite_opt_bounded`, `parity`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/OptimizationLaws.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_EGRAPH_NODES: usize = 4096;

/// Maximum admitted rewrite iterations for bounded E5 active rewriting.
/// Mirrors `maxRewriteSteps = 256` in `OptimizationLaws.lean`.
/// Callers: `opt::rewrite_opt_bounded`, `parity`, `report::append_json_bounds_and_parity`.
/// Related: `proofs/OptimizationLaws.lean`.
// Topic: r9 p1 bounds
pub(crate) const MAX_REWRITE_STEPS: usize = 256;

/// Minimum timed samples per cell required by the P1 benchmark protocol.
/// Callers: `runner::default_cli_config`, `runner::validate_cli_config`, `report::collect_report_caveats`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 bounds
pub(crate) const MIN_P1_SAMPLES: usize = 15;

/// Maximum CLI samples allowed to prevent accidental unbounded runs.
/// Callers: `runner::apply_count_flag`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 bounds
pub(crate) const MAX_P1_SAMPLES: usize = 500;

/// Maximum warmup rounds allowed by the CLI.
/// Callers: `runner::apply_count_flag`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 bounds
pub(crate) const MAX_WARMUP_SAMPLES: usize = 50;

/// Computes modeled O(P) auxiliary streaming state bytes for `workers` workers.
/// Independent of range length N; excludes OS thread stacks and kernel RSS.
/// Callers: `runner`, `tests::stream_partition_coverage_and_worker_parity`.
/// Related: `AUX_SLOT_BYTES`, `AUX_SHARED_BYTES`.
// Topic: r9 p1 bounds
pub(crate) fn aux_stream_state_bytes(workers: usize) -> usize {
    workers * AUX_SLOT_BYTES + AUX_SHARED_BYTES
}

/// SHA-256 round constants from FIPS 180-4 section 4.2.2.
/// Callers: `sha256_compress_block`.
/// Related: `sha256`.
// Topic: r9 sha256 digest
const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Lowercase hexadecimal lookup alphabet for formatting SHA-256 digests.
/// Callers: `hex_digest`.
/// Related: `sha256`.
// Topic: r9 sha256 digest
const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";

/// Compresses one 64-byte FIPS 180-4 SHA-256 message block into state `h`.
/// Split from `sha256` to keep digest functions compact and readable.
/// Callers: `sha256`.
/// Related: `SHA256_K`.
// Topic: r9 sha256 digest
fn sha256_compress_block(h: &mut [u32; 8], block: &[u8]) {
    let mut w = [0u32; 64];
    for (i, chunk) in block.chunks_exact(4).enumerate() {
        w[i] = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = hh
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        hh = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    let delta = [a, b, c, d, e, f, g, hh];
    for (slot, add) in h.iter_mut().zip(delta) {
        *slot = slot.wrapping_add(add);
    }
}

/// Computes a deterministic FIPS 180-4 SHA-256 digest over `data` using safe Rust only.
/// Callers: `dist::compute_receipt_digest`, `runner::prepare_benchmark_fixtures`, `tests`.
/// Related: `sha256_compress_block`, `hex_digest`.
// Topic: r9 sha256 digest
pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for block in padded.chunks_exact(64) {
        sha256_compress_block(&mut h, block);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Formats a 32-byte SHA-256 digest as lowercase hexadecimal text.
/// Callers: `runner::prepare_benchmark_fixtures`, `tests::sha256_fips_vectors`.
/// Related: `sha256`, `HEX_DIGITS`.
// Topic: r9 sha256 digest
pub(crate) fn hex_digest(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for &b in bytes {
        s.push(HEX_DIGITS[(b >> 4) as usize] as char);
        s.push(HEX_DIGITS[(b & 0x0f) as usize] as char);
    }
    s
}

/// Separated wall-clock durations (in nanoseconds) for one timed workload execution.
/// Satisfies the P1 protocol requirement to report setup, decode, compute, sync, and end-to-end times.
/// Callers: `stream`, `dag`, `opt`, `dist`, `report`, `runner`.
/// Related: `duration_ns`.
// Topic: r9 p1 telemetry
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PhaseTimings {
    pub(crate) setup_ns: u64,
    pub(crate) decode_ns: u64,
    pub(crate) compute_ns: u64,
    pub(crate) sync_ns: u64,
    pub(crate) end_to_end_ns: u64,
}

/// Saturating conversion of `std::time::Duration` to `u64` nanoseconds.
/// Callers: every workload timing probe across `stream`, `dag`, `opt`, and `dist`.
/// Related: `PhaseTimings`.
// Topic: r9 p1 telemetry
pub(crate) fn duration_ns(d: Duration) -> u64 {
    u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
}
