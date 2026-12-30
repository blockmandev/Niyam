// Standalone portable P1 scalability benchmark and parity harness for Niyam track r9 (E1-E6).
// Safe Rust only (#![forbid(unsafe_code)]), zero external crates, compiles cleanly with
// `rustc --edition 2021 -O -D warnings benchmarks/r9-scalability-p1.rs` and `--test`.
#![forbid(unsafe_code)]

use std::{
    collections::VecDeque,
    env, fs,
    hint::black_box,
    io::{self, Write},
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc::sync_channel,
    },
    thread,
    time::Instant,
};

// Maximum admitted nodes in bounded host/parallel Kahn execution graphs.
// Mirrors `MAX_NODES = 100_000` in `EXECUTION_GRAPH.md` and `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_NODES: usize = 100_000;

// Maximum admitted directed edges in bounded Kahn execution graphs.
// Mirrors `MAX_EDGES = 500_000` in `EXECUTION_GRAPH.md` and `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_EDGES: usize = 500_000;

// Maximum admitted nodes in source-bound typed scalar DAGs (E2/E4).
// Mirrors `maxDagNodes = 256` in `COMPILER_DAG.md` and `CompilerDag.lean`.
// Topic: r9 p1 bounds
const MAX_SCALAR_DAG_NODES: usize = 256;

// Maximum concurrent workers P admitted for E1/E4/E6 parallel execution.
// Mirrors `MAX_WORKERS = 64` in `EXECUTION_GRAPH.md`, `NativeStream.lean`, and `ternary-parallel.rs`.
// Topic: r9 p1 bounds
const MAX_WORKERS: usize = 64;

// Maximum admitted unsigned root for U64-safe squaring (`u32::MAX`).
// Mirrors `maxRoot = 4_294_967_295` in `NativeStream.lean` and `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_ROOT: u64 = u32::MAX as u64;

// Fixed per-worker thread stack budget in bytes (256 KiB), matching `ternary-parallel.rs`.
// Topic: r9 p1 bounds
const WORKER_STACK_BYTES: usize = 256 * 1024;

// Maximum per-worker ready-queue descriptors in bounded E4 DAG level scheduling.
// Mirrors `maxWorkerQueue = 1024` in `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_WORKER_QUEUE: usize = 1024;

// Maximum bounded backpressure channel depth per peer in E6 streaming/distributed replay.
// Mirrors `maxChannelDepth = 64` in `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_CHANNEL_DEPTH: usize = 64;

// Maximum admitted distributed partitions K in E6 partition-merge batches.
// Mirrors `maxPartitions = 64` in `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_PARTITIONS: usize = 64;

// Maximum payload bytes per distributed partition frame (1 MiB).
// Mirrors `maxPartitionPayloadBytes = 1_048_576` in `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_PARTITION_PAYLOAD_BYTES: usize = 1_048_576;

// Maximum idempotent retry attempts per partition before failing closed.
// Mirrors `maxRetries = 3` in `ExecutionGraph.lean`.
// Topic: r9 p1 bounds
const MAX_RETRIES: usize = 3;

// Fixed per-worker auxiliary streaming state budget in bytes (interval + cursor + counters).
// Mirrors `auxSlotBytes = 64` in `ExecutionGraph.lean` and `NativeStream.lean`.
// Topic: r9 p1 bounds
const AUX_SLOT_BYTES: usize = 64;

// Fixed shared coordination state budget in bytes (atomic best root + tested counter).
// Mirrors `auxSharedBytes = 64` in `ExecutionGraph.lean` and `NativeStream.lean`.
// Topic: r9 p1 bounds
const AUX_SHARED_BYTES: usize = 64;

// Maximum admitted e-graph/AST nodes for bounded E5 active rewriting.
// Mirrors `maxEgraphNodes = 4096` in `OptimizationLaws.lean`.
// Topic: r9 p1 bounds
const MAX_EGRAPH_NODES: usize = 4096;

// Maximum admitted rewrite iterations for bounded E5 active rewriting.
// Mirrors `maxRewriteSteps = 256` in `OptimizationLaws.lean`.
// Topic: r9 p1 bounds
const MAX_REWRITE_STEPS: usize = 256;

// Minimum timed samples per cell required by the P1 benchmark protocol.
// Topic: r9 p1 bounds
const MIN_P1_SAMPLES: usize = 15;

// Maximum CLI samples allowed to prevent accidental unbounded runs.
// Topic: r9 p1 bounds
const MAX_P1_SAMPLES: usize = 500;

// Maximum warmup rounds allowed by the CLI.
// Topic: r9 p1 bounds
const MAX_WARMUP_SAMPLES: usize = 50;

// Computes modeled O(P) auxiliary streaming state bytes for `workers` workers.
// Independent of range length N; does not include OS stacks or kernel RSS.
// Called by benchmark recording and unit tests.
// Topic: r9 p1 bounds
fn aux_stream_state_bytes(workers: usize) -> usize {
    workers * AUX_SLOT_BYTES + AUX_SHARED_BYTES
}

// ---------------------------------------------------------------------------
// Pure safe-Rust FIPS 180-4 SHA-256 for deterministic partition/result digests
// ---------------------------------------------------------------------------

// SHA-256 round constants from FIPS 180-4 section 4.2.2.
// Used by `sha256` for partition receipt digests and benchmark output digests.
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

// Computes a deterministic FIPS 180-4 SHA-256 digest over `data` using safe Rust only.
// Called by E6 distributed receipt verification and P1 result digest recording.
// Topic: r9 sha256 digest
fn sha256(data: &[u8]) -> [u8; 32] {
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
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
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
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

// Formats a 32-byte SHA-256 digest as lowercase hexadecimal text.
// Called by TSV/JSON artifact writers and digest diagnostics.
// Topic: r9 sha256 digest
fn hex_digest(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

// ---------------------------------------------------------------------------
// Separated phase timing record shared across all four r9 workloads
// ---------------------------------------------------------------------------

// Separated wall-clock durations (in nanoseconds) for one timed workload execution.
// Satisfies the P1 requirement to report setup, decode, compute, sync, and end-to-end times.
// Topic: r9 p1 telemetry
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PhaseTimings {
    setup_ns: u64,
    decode_ns: u64,
    compute_ns: u64,
    sync_ns: u64,
    end_to_end_ns: u64,
}

// Saturating conversion of `std::time::Duration` to `u64` nanoseconds.
// Called by every workload timing probe.
// Topic: r9 p1 telemetry
fn duration_ns(d: std::time::Duration) -> u64 {
    u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
}

// ---------------------------------------------------------------------------
// Workload A: Bounded scalable first-match stream engine (E1/E3/E4)
// ---------------------------------------------------------------------------

// Deterministic first-match stream outcome pairing the least root with tested count.
// Mirrors `execution_graph.rs::Search` and `NativeStream.lean::Search`.
// Topic: r9 stream engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct StreamOutcome {
    root: Option<u64>,
    square: Option<u64>,
    tested: u64,
    effective_workers: usize,
}

// Validates inclusive stream range `[lo, hi]`, nonzero divisor, and worker count `1..=64`.
// Fails closed on out-of-contract parameters.
// Topic: r9 stream engine
fn validate_stream_params(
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

// Computes contiguous half-open partition `[start, end)` for worker `i` over `count` items.
// Matches `NiyamExecutionGraph.boundary` and `NiyamScalableStream.chunkStart`.
// Topic: r9 stream engine
fn partition_bounds(lo: u64, count: u64, workers: usize, i: usize) -> (u64, u64) {
    let w = workers as u64;
    (
        lo + count * (i as u64) / w,
        lo + count * ((i + 1) as u64) / w,
    )
}

// Sequential reference oracle for deterministic first-match square divisibility.
// Called before any timing run to verify worker-count-independent parity.
// Topic: r9 stream engine
fn stream_square_oracle(lo: u64, hi: u64, divisor: u64) -> Result<StreamOutcome, &'static str> {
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

// Narrow exact symbolic shortcut for `9999 | n^2 <-> 3333 | n`, matching `EXECUTION_GRAPH.md`.
// Independently verifies its candidate witness before returning.
// Topic: r9 stream engine
fn symbolic_square_9999(lo: u64, hi: u64) -> Result<StreamOutcome, &'static str> {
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

// Runs bounded P-worker first-match square search with separated setup/decode/compute/sync timing.
// Uses fixed `WORKER_STACK_BYTES` scoped threads and O(P) auxiliary state.
// Topic: r9 stream engine
fn stream_square_parallel(
    lo: u64,
    hi: u64,
    divisor: u64,
    workers: usize,
) -> Result<(StreamOutcome, PhaseTimings), &'static str> {
    let t_total = Instant::now();

    // Setup: parameter validation and shared atomic state initialization.
    let t_setup = Instant::now();
    validate_stream_params(lo, hi, divisor, workers)?;
    let count = hi - lo + 1;
    let effective = (workers as u64).min(count) as usize;
    let best = AtomicU64::new(u64::MAX);
    let tested = AtomicU64::new(0);
    let setup_ns = duration_ns(t_setup.elapsed());

    // Decode: materialize bounded O(P) half-open partition descriptors.
    let t_decode = Instant::now();
    let mut intervals = Vec::with_capacity(effective);
    for i in 0..effective {
        intervals.push(partition_bounds(lo, count, effective, i));
    }
    let decode_ns = duration_ns(t_decode.elapsed());

    // Compute + Sync: run disjoint interval scans and join workers cleanly.
    let t_compute_start = Instant::now();
    let sync_ns: u64;
    let compute_ns: u64;

    if effective == 1 {
        let (start, end) = intervals[0];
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
        compute_ns = duration_ns(t_compute_start.elapsed());
        let t_sync = Instant::now();
        if found != u64::MAX {
            best.store(found, Ordering::Relaxed);
        }
        tested.store(local_tested, Ordering::Relaxed);
        sync_ns = duration_ns(t_sync.elapsed());
    } else {
        let worker_compute_max = AtomicU64::new(0);
        let scope_res: Result<(), &'static str> = thread::scope(|scope| {
            let mut handles = Vec::with_capacity(effective);
            for &(start, end) in &intervals {
                let best_ref = &best;
                let tested_ref = &tested;
                let max_ns_ref = &worker_compute_max;
                let h = thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        let tw = Instant::now();
                        let mut local_tested = 0u64;
                        for root in start..end {
                            if root >= best_ref.load(Ordering::Relaxed) {
                                break;
                            }
                            local_tested += 1;
                            let sq = black_box(root) * black_box(root);
                            if sq % divisor == 0 {
                                best_ref.fetch_min(root, Ordering::Relaxed);
                                break;
                            }
                        }
                        let elapsed = duration_ns(tw.elapsed());
                        max_ns_ref.fetch_max(elapsed, Ordering::Relaxed);
                        tested_ref.fetch_add(local_tested, Ordering::Relaxed);
                    })
                    .map_err(|_| "E_STREAM: scoped worker spawn failed")?;
                handles.push(h);
            }
            let mut join_err = None;
            for h in handles {
                if h.join().is_err() && join_err.is_none() {
                    join_err = Some("E_STREAM: scoped worker panicked");
                }
            }
            match join_err {
                Some(e) => Err(e),
                None => Ok(()),
            }
        });
        scope_res?;
        let full_exec_ns = duration_ns(t_compute_start.elapsed());
        let max_worker_ns = worker_compute_max.into_inner().min(full_exec_ns);
        compute_ns = max_worker_ns;
        sync_ns = full_exec_ns.saturating_sub(max_worker_ns);
    }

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

// ---------------------------------------------------------------------------
// Workload B: Bounded Kahn DAG & typed scalar DAG with ordered fault chain
// ---------------------------------------------------------------------------

// Explicit checked arithmetic and typing fault categories matching `Core.lean`.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DagFault {
    Overflow,
    Underflow,
    DivZero,
    TypeError,
}

// Scalar value domain for typed E2/E4 DAG nodes.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DagVal {
    U64(u64),
    Bool(bool),
}

// Scalar DAG value type tag for independent forward auditing.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DagTy {
    U64,
    Bool,
}

// Supported eager scalar DAG operations (short-circuit `&&`/`||` excluded by design).
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DagOp {
    ConstU64(u64),
    ConstBool(bool),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Div(usize, usize),
    Rem(usize, usize),
    EqU64(usize, usize),
    LtU64(usize, usize),
    NotBool(usize),
}

// One immutable SSA scalar DAG node carrying explicit data operands and optional fault predecessor.
// Mirrors `NiyamCompilerDag.Node` in `proofs/CompilerDag.lean`.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ScalarDagNode {
    op: DagOp,
    ty: DagTy,
    fault_pred: Option<usize>,
}

// Bounded source-derived typed scalar DAG with designated output node index.
// Topic: r9 dag engine
#[derive(Debug, Clone)]
struct ScalarDag {
    nodes: Vec<ScalarDagNode>,
    output: usize,
}

// Returns whether a scalar DAG operation can raise a checked arithmetic fault.
// Mirrors `NiyamCompilerDag.isFault`.
// Topic: r9 dag engine
fn dag_op_is_fallible(op: DagOp) -> bool {
    matches!(
        op,
        DagOp::Add(_, _)
            | DagOp::Sub(_, _)
            | DagOp::Mul(_, _)
            | DagOp::Div(_, _)
            | DagOp::Rem(_, _)
    )
}

// Returns the data operand indices referenced by `op`.
// Mirrors `NiyamCompilerDag.refs`.
// Topic: r9 dag engine
fn dag_op_refs(op: DagOp) -> Vec<usize> {
    match op {
        DagOp::ConstU64(_) | DagOp::ConstBool(_) => Vec::new(),
        DagOp::NotBool(a) => vec![a],
        DagOp::Add(a, b)
        | DagOp::Sub(a, b)
        | DagOp::Mul(a, b)
        | DagOp::Div(a, b)
        | DagOp::Rem(a, b)
        | DagOp::EqU64(a, b)
        | DagOp::LtU64(a, b) => vec![a, b],
    }
}

// Independent forward audit mirroring `NiyamCompilerDag.audit`: rejects empty/oversized graphs,
// self-edges, forward/cyclic edges, type mismatches, and missing or forged ordered fault edges.
// Topic: r9 dag engine
fn audit_scalar_dag(dag: &ScalarDag) -> Result<(), &'static str> {
    if dag.nodes.is_empty() || dag.nodes.len() > MAX_SCALAR_DAG_NODES {
        return Err("E_DAG_AUDIT: node count out of bounds 1..=256");
    }
    if dag.output >= dag.nodes.len() {
        return Err("E_DAG_AUDIT: output index out of bounds");
    }
    let mut last_fault: Option<usize> = None;
    for (rank, node) in dag.nodes.iter().enumerate() {
        for dep in dag_op_refs(node.op) {
            if dep >= rank {
                return Err("E_DAG_AUDIT: data edge is not strictly earlier");
            }
        }
        if let Some(fp) = node.fault_pred {
            if fp >= rank {
                return Err("E_DAG_AUDIT: fault edge is not strictly earlier");
            }
        }
        let expected_ty = match node.op {
            DagOp::ConstU64(_) => DagTy::U64,
            DagOp::ConstBool(_) => DagTy::Bool,
            DagOp::NotBool(a) => {
                if dag.nodes[a].ty != DagTy::Bool {
                    return Err("E_DAG_AUDIT: not expects Bool");
                }
                DagTy::Bool
            }
            DagOp::Add(a, b)
            | DagOp::Sub(a, b)
            | DagOp::Mul(a, b)
            | DagOp::Div(a, b)
            | DagOp::Rem(a, b) => {
                if dag.nodes[a].ty != DagTy::U64 || dag.nodes[b].ty != DagTy::U64 {
                    return Err("E_DAG_AUDIT: arithmetic expects U64 operands");
                }
                DagTy::U64
            }
            DagOp::EqU64(a, b) | DagOp::LtU64(a, b) => {
                if dag.nodes[a].ty != DagTy::U64 || dag.nodes[b].ty != DagTy::U64 {
                    return Err("E_DAG_AUDIT: comparison expects U64 operands");
                }
                DagTy::Bool
            }
        };
        if node.ty != expected_ty {
            return Err("E_DAG_AUDIT: declared node type mismatch");
        }
        let fallible = dag_op_is_fallible(node.op);
        let expected_fault = if fallible { last_fault } else { None };
        if node.fault_pred != expected_fault {
            return Err("E_DAG_AUDIT: ordered fault chain mismatch");
        }
        if fallible {
            last_fault = Some(rank);
        }
    }
    Ok(())
}

// Evaluates a single scalar DAG node against previously computed immutable slots.
// Called by both sequential oracle and parallel level evaluator.
// Topic: r9 dag engine
fn eval_scalar_node(op: DagOp, values: &[Option<DagVal>]) -> Result<DagVal, DagFault> {
    let get_u64 = |idx: usize| -> Result<u64, DagFault> {
        match values.get(idx).copied().flatten() {
            Some(DagVal::U64(v)) => Ok(v),
            _ => Err(DagFault::TypeError),
        }
    };
    let get_bool = |idx: usize| -> Result<bool, DagFault> {
        match values.get(idx).copied().flatten() {
            Some(DagVal::Bool(b)) => Ok(b),
            _ => Err(DagFault::TypeError),
        }
    };
    match op {
        DagOp::ConstU64(v) => Ok(DagVal::U64(v)),
        DagOp::ConstBool(b) => Ok(DagVal::Bool(b)),
        DagOp::NotBool(a) => Ok(DagVal::Bool(!get_bool(a)?)),
        DagOp::Add(a, b) => get_u64(a)?
            .checked_add(get_u64(b)?)
            .map(DagVal::U64)
            .ok_or(DagFault::Overflow),
        DagOp::Sub(a, b) => get_u64(a)?
            .checked_sub(get_u64(b)?)
            .map(DagVal::U64)
            .ok_or(DagFault::Underflow),
        DagOp::Mul(a, b) => get_u64(a)?
            .checked_mul(get_u64(b)?)
            .map(DagVal::U64)
            .ok_or(DagFault::Overflow),
        DagOp::Div(a, b) => {
            let lhs = get_u64(a)?;
            let rhs = get_u64(b)?;
            if rhs == 0 {
                Err(DagFault::DivZero)
            } else {
                Ok(DagVal::U64(lhs / rhs))
            }
        }
        DagOp::Rem(a, b) => {
            let lhs = get_u64(a)?;
            let rhs = get_u64(b)?;
            if rhs == 0 {
                Err(DagFault::DivZero)
            } else {
                Ok(DagVal::U64(lhs % rhs))
            }
        }
        DagOp::EqU64(a, b) => Ok(DagVal::Bool(get_u64(a)? == get_u64(b)?)),
        DagOp::LtU64(a, b) => Ok(DagVal::Bool(get_u64(a)? < get_u64(b)?)),
    }
}

// Sequential reference oracle for an audited typed scalar DAG.
// Evaluates nodes in strict source rank order, stopping at the exact first fault.
// Topic: r9 dag engine
fn eval_scalar_dag_oracle(dag: &ScalarDag) -> Result<Result<DagVal, DagFault>, &'static str> {
    audit_scalar_dag(dag)?;
    let mut values = vec![None; dag.nodes.len()];
    for (id, node) in dag.nodes.iter().enumerate() {
        match eval_scalar_node(node.op, &values) {
            Ok(v) => values[id] = Some(v),
            Err(f) => return Ok(Err(f)),
        }
    }
    match values[dag.output] {
        Some(v) => Ok(Ok(v)),
        None => Ok(Err(DagFault::TypeError)),
    }
}

// Level-parallel evaluator for an audited scalar DAG preserving exact values and first fault.
// When `reverse_within_level` is true, ready nodes within a level are scheduled in reversed order
// to test schedule-order independence against the sequential oracle.
// Topic: r9 dag engine
fn eval_scalar_dag_parallel(
    dag: &ScalarDag,
    workers: usize,
    reverse_within_level: bool,
) -> Result<Result<DagVal, DagFault>, &'static str> {
    if !(1..=MAX_WORKERS).contains(&workers) {
        return Err("E_DAG: workers must be in 1..=64");
    }
    audit_scalar_dag(dag)?;
    let n = dag.nodes.len();
    let mut levels = vec![0usize; n];
    let mut max_level = 0usize;
    for (id, node) in dag.nodes.iter().enumerate() {
        let mut lvl = 0usize;
        for dep in dag_op_refs(node.op) {
            lvl = lvl.max(levels[dep] + 1);
        }
        if let Some(fp) = node.fault_pred {
            lvl = lvl.max(levels[fp] + 1);
        }
        levels[id] = lvl;
        max_level = max_level.max(lvl);
    }
    let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); max_level + 1];
    for (id, &lvl) in levels.iter().enumerate() {
        buckets[lvl].push(id);
    }
    let mut values: Vec<Option<DagVal>> = vec![None; n];
    for bucket in &mut buckets {
        if bucket.is_empty() {
            continue;
        }
        if reverse_within_level {
            bucket.reverse();
        }
        let eff = workers.min(bucket.len());
        let mut level_outcomes: Vec<(usize, Result<DagVal, DagFault>)> =
            Vec::with_capacity(bucket.len());
        if eff == 1 {
            for &id in bucket.iter() {
                level_outcomes.push((id, eval_scalar_node(dag.nodes[id].op, &values)));
            }
        } else {
            let chunk_results: Result<Vec<Vec<(usize, Result<DagVal, DagFault>)>>, &'static str> =
                thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(eff);
                    let len = bucket.len();
                    for w in 0..eff {
                        let start = len * w / eff;
                        let end = len * (w + 1) / eff;
                        let slice = &bucket[start..end];
                        let nodes_ref = &dag.nodes;
                        let values_ref = &values;
                        let h = thread::Builder::new()
                            .stack_size(WORKER_STACK_BYTES)
                            .spawn_scoped(scope, move || {
                                let mut local = Vec::with_capacity(slice.len());
                                for &id in slice {
                                    local
                                        .push((id, eval_scalar_node(nodes_ref[id].op, values_ref)));
                                }
                                local
                            })
                            .map_err(|_| "E_DAG: worker spawn failed")?;
                        handles.push(h);
                    }
                    let mut out = Vec::with_capacity(eff);
                    for h in handles {
                        out.push(h.join().map_err(|_| "E_DAG: worker panicked")?);
                    }
                    Ok(out)
                });
            for part in chunk_results? {
                level_outcomes.extend(part);
            }
        }
        // Merge in canonical ascending node ID order so the earliest fault (if any) wins deterministically.
        level_outcomes.sort_by_key(|&(id, _)| id);
        for (id, outcome) in level_outcomes {
            match outcome {
                Ok(v) => values[id] = Some(v),
                Err(f) => return Ok(Err(f)),
            }
        }
    }
    match values[dag.output] {
        Some(v) => Ok(Ok(v)),
        None => Ok(Err(DagFault::TypeError)),
    }
}

// Bounded weighted Kahn execution graph mirroring `.nydag` in `EXECUTION_GRAPH.md`.
// Topic: r9 dag engine
#[derive(Debug, Clone)]
struct KahnGraph {
    weights: Vec<u64>,
    predecessors: Vec<Vec<usize>>,
    successors: Vec<Vec<usize>>,
    edge_count: usize,
}

// Verified Kahn plan containing topological order, dependency levels, and computed node values.
// Topic: r9 dag engine
#[derive(Debug, Clone, PartialEq, Eq)]
struct KahnPlan {
    order: Vec<usize>,
    levels: Vec<usize>,
    values: Vec<u64>,
}

// Builds a bounded weighted Kahn graph validating node/edge caps and endpoint bounds.
// Fails closed if quotas or node IDs are out of bounds.
// Topic: r9 dag engine
fn build_kahn_graph(
    weights: Vec<u64>,
    edges: &[(usize, usize)],
) -> Result<KahnGraph, &'static str> {
    let n = weights.len();
    if n == 0 || n > MAX_NODES {
        return Err("E_DAG: node count out of bounds 1..=100000");
    }
    if edges.len() > MAX_EDGES {
        return Err("E_DAG: edge count exceeds 500000");
    }
    let mut predecessors = vec![Vec::new(); n];
    let mut successors = vec![Vec::new(); n];
    for &(from, to) in edges {
        if from >= n || to >= n {
            return Err("E_DAG: edge endpoint out of bounds");
        }
        successors[from].push(to);
        predecessors[to].push(from);
    }
    Ok(KahnGraph {
        weights,
        predecessors,
        successors,
        edge_count: edges.len(),
    })
}

// Independent linear rank/permutation certificate checker for a proposed topological order.
// Rejects incomplete orders, duplicate/out-of-range nodes, and dependency-violating ranks.
// Topic: r9 dag engine
fn validate_kahn_order(graph: &KahnGraph, order: &[usize]) -> Result<(), &'static str> {
    let n = graph.weights.len();
    if order.len() != n {
        return Err("E_DAG_CERT: incomplete topological order");
    }
    let mut rank = vec![usize::MAX; n];
    for (pos, &node) in order.iter().enumerate() {
        if node >= n || rank[node] != usize::MAX {
            return Err("E_DAG_CERT: invalid node permutation");
        }
        rank[node] = pos;
    }
    for (from, list) in graph.successors.iter().enumerate() {
        for &to in list {
            if rank[from] >= rank[to] {
                return Err("E_DAG_CERT: dependency violates strict rank");
            }
        }
    }
    Ok(())
}

// Computes Kahn topological order and dependency levels, rejecting cycles fail-closed.
// Topic: r9 dag engine
fn plan_kahn_levels(
    graph: &KahnGraph,
) -> Result<(Vec<usize>, Vec<usize>, Vec<Vec<usize>>), &'static str> {
    let n = graph.weights.len();
    let mut remaining: Vec<usize> = graph.predecessors.iter().map(Vec::len).collect();
    let mut ready: VecDeque<usize> = (0..n).filter(|&i| remaining[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    let mut levels = vec![0usize; n];
    let mut max_level = 0usize;
    while let Some(node) = ready.pop_front() {
        order.push(node);
        for &to in &graph.successors[node] {
            let candidate = levels[node] + 1;
            if candidate > levels[to] {
                levels[to] = candidate;
                max_level = max_level.max(candidate);
            }
            remaining[to] -= 1;
            if remaining[to] == 0 {
                ready.push_back(to);
            }
        }
    }
    if order.len() != n {
        return Err("E_DAG_CYCLE: dependency cycle detected");
    }
    validate_kahn_order(graph, &order)?;
    let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); max_level + 1];
    for &node in &order {
        buckets[levels[node]].push(node);
    }
    Ok((order, levels, buckets))
}

// Sequential reference oracle for bounded weighted Kahn graph evaluation.
// Topic: r9 dag engine
fn eval_kahn_oracle(graph: &KahnGraph) -> Result<KahnPlan, &'static str> {
    let (order, levels, _buckets) = plan_kahn_levels(graph)?;
    let mut values = graph.weights.clone();
    for &node in &order {
        let mut acc = graph.weights[node];
        for &pred in &graph.predecessors[node] {
            acc = acc
                .checked_add(values[pred])
                .ok_or("E_DAG_OVERFLOW: node sum exceeds U64")?;
        }
        values[node] = acc;
    }
    Ok(KahnPlan {
        order,
        levels,
        values,
    })
}

// Evaluates a single weighted Kahn node with controlled synthetic compute mixing (`work_rounds`)
// matching a deterministic checked U64 reduction of predecessors.
// When `work_rounds == 0`, computes exact E1 `.nydag` checked sum.
// Topic: r9 dag engine
fn eval_kahn_node_value(
    graph: &KahnGraph,
    values: &[u64],
    node: usize,
    work_rounds: usize,
) -> Result<u64, &'static str> {
    let mut acc = graph.weights[node];
    for &pred in &graph.predecessors[node] {
        acc = acc
            .checked_add(values[pred])
            .ok_or("E_DAG_OVERFLOW: node sum exceeds U64")?;
    }
    // Pure deterministic checked mix when benchmarking compute-heavy DAG nodes.
    let mut mix = acc;
    for r in 0..work_rounds {
        mix = black_box(mix)
            .wrapping_mul(6364136223846793005)
            .wrapping_add((r as u64).wrapping_mul(1442695040888963407) ^ 1);
    }
    if work_rounds == 0 {
        Ok(acc)
    } else {
        Ok(acc ^ (mix & 0xFFFF))
    }
}

// Level-parallel Kahn DAG evaluator across `workers` scoped threads with bounded queue chunks.
// Returns verified plan and separated setup/decode/compute/sync phase timings.
// Topic: r9 dag engine
fn eval_kahn_parallel(
    graph: &KahnGraph,
    workers: usize,
    work_rounds: usize,
) -> Result<(KahnPlan, PhaseTimings), &'static str> {
    let t_total = Instant::now();

    let t_setup = Instant::now();
    if !(1..=MAX_WORKERS).contains(&workers) {
        return Err("E_DAG: workers must be in 1..=64");
    }
    let mut values = graph.weights.clone();
    let setup_ns = duration_ns(t_setup.elapsed());

    let t_decode = Instant::now();
    let (order, levels, buckets) = plan_kahn_levels(graph)?;
    let decode_ns = duration_ns(t_decode.elapsed());

    let mut compute_ns = 0u64;
    let mut sync_ns = 0u64;

    for bucket in &buckets {
        if bucket.is_empty() {
            continue;
        }
        // Enforce bounded per-worker ready-queue capacity by slicing oversized levels.
        let batch_limit = workers.saturating_mul(MAX_WORKER_QUEUE).max(1);
        for batch in bucket.chunks(batch_limit) {
            let eff = workers.min(batch.len());
            if eff == 1 {
                let tc = Instant::now();
                let mut updates = Vec::with_capacity(batch.len());
                for &node in batch {
                    updates.push((
                        node,
                        eval_kahn_node_value(graph, &values, node, work_rounds)?,
                    ));
                }
                compute_ns = compute_ns.saturating_add(duration_ns(tc.elapsed()));
                let ts = Instant::now();
                for (node, val) in updates {
                    values[node] = val;
                }
                sync_ns = sync_ns.saturating_add(duration_ns(ts.elapsed()));
            } else {
                let t_lvl = Instant::now();
                let worker_max = AtomicU64::new(0);
                let updates: Result<Vec<Vec<(usize, u64)>>, &'static str> =
                    thread::scope(|scope| {
                        let mut handles = Vec::with_capacity(eff);
                        let len = batch.len();
                        for w in 0..eff {
                            let start = len * w / eff;
                            let end = len * (w + 1) / eff;
                            let slice = &batch[start..end];
                            let values_ref = &values;
                            let max_ref = &worker_max;
                            let h = thread::Builder::new()
                                .stack_size(WORKER_STACK_BYTES)
                                .spawn_scoped(
                                    scope,
                                    move || -> Result<Vec<(usize, u64)>, &'static str> {
                                        let tw = Instant::now();
                                        let mut local = Vec::with_capacity(slice.len());
                                        for &node in slice {
                                            let v = eval_kahn_node_value(
                                                graph,
                                                values_ref,
                                                node,
                                                work_rounds,
                                            )?;
                                            local.push((node, v));
                                        }
                                        max_ref.fetch_max(
                                            duration_ns(tw.elapsed()),
                                            Ordering::Relaxed,
                                        );
                                        Ok(local)
                                    },
                                )
                                .map_err(|_| "E_DAG: worker spawn failed")?;
                            handles.push(h);
                        }
                        let mut collected = Vec::with_capacity(eff);
                        let mut first_err = None;
                        for h in handles {
                            match h.join() {
                                Ok(Ok(part)) => collected.push(part),
                                Ok(Err(e)) => {
                                    if first_err.is_none() {
                                        first_err = Some(e);
                                    }
                                }
                                Err(_) => {
                                    if first_err.is_none() {
                                        first_err = Some("E_DAG: worker panicked");
                                    }
                                }
                            }
                        }
                        match first_err {
                            Some(e) => Err(e),
                            None => Ok(collected),
                        }
                    });
                let updates = updates?;
                let ts_merge = Instant::now();
                for part in updates {
                    for (node, val) in part {
                        values[node] = val;
                    }
                }
                let merge_ns = duration_ns(ts_merge.elapsed());
                let full_lvl_ns = duration_ns(t_lvl.elapsed());
                let max_w_ns = worker_max.into_inner().min(full_lvl_ns);
                compute_ns = compute_ns.saturating_add(max_w_ns);
                sync_ns =
                    sync_ns.saturating_add(full_lvl_ns.saturating_sub(max_w_ns).max(merge_ns));
            }
        }
    }

    let end_to_end_ns = duration_ns(t_total.elapsed());
    Ok((
        KahnPlan {
            order,
            levels,
            values,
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

// Constructs a deterministic layered diamond DAG (`layers * width` nodes) with bounded edges.
// Used for P1 Kahn parallel level-scheduler parity and scaling benchmarks.
// Topic: r9 dag engine
fn build_layered_benchmark_dag(layers: usize, width: usize) -> Result<KahnGraph, &'static str> {
    if layers == 0 || width == 0 {
        return Err("E_DAG: layers and width must be positive");
    }
    let total = layers
        .checked_mul(width)
        .ok_or("E_DAG: node count overflow")?;
    let mut weights = Vec::with_capacity(total);
    for i in 0..total {
        weights.push(((i as u64) % 17) + 1);
    }
    let mut edges = Vec::new();
    for layer in 1..layers {
        let prev_base = (layer - 1) * width;
        let curr_base = layer * width;
        for col in 0..width {
            edges.push((prev_base + col, curr_base + col));
            if width > 1 {
                edges.push((prev_base + ((col + 1) % width), curr_base + col));
            }
        }
    }
    build_kahn_graph(weights, &edges)
}

// ---------------------------------------------------------------------------
// Workload C: Bounded E5 active optimization rewrite & associative reduction
// ---------------------------------------------------------------------------

// Eager checked-arithmetic AST mirroring `NiyamActiveOptimization.OptExpr`.
// Topic: r9 opt engine
#[derive(Debug, Clone, PartialEq, Eq)]
enum OptExpr {
    Lit(u64),
    Var(usize),
    Add(Box<OptExpr>, Box<OptExpr>),
    Sub(Box<OptExpr>, Box<OptExpr>),
    Mul(Box<OptExpr>, Box<OptExpr>),
    Div(Box<OptExpr>, Box<OptExpr>),
    Rem(Box<OptExpr>, Box<OptExpr>),
}

// Counts total AST nodes in `expr` to enforce `MAX_EGRAPH_NODES`.
// Topic: r9 opt engine
fn opt_node_count(expr: &OptExpr) -> usize {
    match expr {
        OptExpr::Lit(_) | OptExpr::Var(_) => 1,
        OptExpr::Add(a, b)
        | OptExpr::Sub(a, b)
        | OptExpr::Mul(a, b)
        | OptExpr::Div(a, b)
        | OptExpr::Rem(a, b) => 1 + opt_node_count(a) + opt_node_count(b),
    }
}

// Reference left-to-right checked evaluator mirroring `NiyamActiveOptimization.evalOpt`.
// Preserves exact arithmetic values and first ordered fault.
// Topic: r9 opt engine
fn eval_opt_oracle(expr: &OptExpr, env: &[u64]) -> Result<u64, DagFault> {
    match expr {
        OptExpr::Lit(v) => Ok(*v),
        OptExpr::Var(i) => env.get(*i).copied().ok_or(DagFault::TypeError),
        OptExpr::Add(a, b) => eval_opt_oracle(a, env)?
            .checked_add(eval_opt_oracle(b, env)?)
            .ok_or(DagFault::Overflow),
        OptExpr::Sub(a, b) => eval_opt_oracle(a, env)?
            .checked_sub(eval_opt_oracle(b, env)?)
            .ok_or(DagFault::Underflow),
        OptExpr::Mul(a, b) => eval_opt_oracle(a, env)?
            .checked_mul(eval_opt_oracle(b, env)?)
            .ok_or(DagFault::Overflow),
        OptExpr::Div(a, b) => {
            let lhs = eval_opt_oracle(a, env)?;
            let rhs = eval_opt_oracle(b, env)?;
            if rhs == 0 {
                Err(DagFault::DivZero)
            } else {
                Ok(lhs / rhs)
            }
        }
        OptExpr::Rem(a, b) => {
            let lhs = eval_opt_oracle(a, env)?;
            let rhs = eval_opt_oracle(b, env)?;
            if rhs == 0 {
                Err(DagFault::DivZero)
            } else {
                Ok(lhs % rhs)
            }
        }
    }
}

// Single bottom-up pass applying only Lean-proved fault-preserving rules (`OptimizationLaws.lean`).
// Explicitly refuses `0 * e -> 0` so fallible right operands keep their exact fault.
// Topic: r9 opt engine
fn rewrite_opt_once(expr: &OptExpr) -> (OptExpr, usize) {
    match expr {
        OptExpr::Lit(v) => (OptExpr::Lit(*v), 0),
        OptExpr::Var(i) => (OptExpr::Var(*i), 0),
        OptExpr::Add(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            let count = ca + cb;
            match (ra, rb) {
                (x, OptExpr::Lit(0)) => (x, count + 1),
                (OptExpr::Lit(0), y) => (y, count + 1),
                (OptExpr::Lit(x), OptExpr::Lit(y)) => match x.checked_add(y) {
                    Some(sum) => (OptExpr::Lit(sum), count + 1),
                    None => (
                        OptExpr::Add(Box::new(OptExpr::Lit(x)), Box::new(OptExpr::Lit(y))),
                        count,
                    ),
                },
                (x, y) => (OptExpr::Add(Box::new(x), Box::new(y)), count),
            }
        }
        OptExpr::Sub(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            let count = ca + cb;
            match (ra, rb) {
                (x, OptExpr::Lit(0)) => (x, count + 1),
                (x, y) => (OptExpr::Sub(Box::new(x), Box::new(y)), count),
            }
        }
        OptExpr::Mul(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            let count = ca + cb;
            match (ra, rb) {
                (x, OptExpr::Lit(1)) => (x, count + 1),
                (OptExpr::Lit(1), y) => (y, count + 1),
                (OptExpr::Lit(x), OptExpr::Lit(y)) => match x.checked_mul(y) {
                    Some(prod) => (OptExpr::Lit(prod), count + 1),
                    None => (
                        OptExpr::Mul(Box::new(OptExpr::Lit(x)), Box::new(OptExpr::Lit(y))),
                        count,
                    ),
                },
                (x, y) => (OptExpr::Mul(Box::new(x), Box::new(y)), count),
            }
        }
        OptExpr::Div(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            let count = ca + cb;
            match (ra, rb) {
                (x, OptExpr::Lit(1)) => (x, count + 1),
                (x, y) => (OptExpr::Div(Box::new(x), Box::new(y)), count),
            }
        }
        OptExpr::Rem(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            (OptExpr::Rem(Box::new(ra), Box::new(rb)), ca + cb)
        }
    }
}

// Bounded iterated E5 active rewrite pass enforcing node and step caps fail-closed.
// Topic: r9 opt engine
fn rewrite_opt_bounded(
    expr: &OptExpr,
    max_nodes: usize,
    max_steps: usize,
) -> Result<(OptExpr, usize), &'static str> {
    if max_nodes > MAX_EGRAPH_NODES || max_steps > MAX_REWRITE_STEPS {
        return Err("E_OPT_BUDGET: requested rewrite budget exceeds hard E5 limits");
    }
    if opt_node_count(expr) > max_nodes {
        return Err("E_OPT_BUDGET: expression exceeds e-graph node limit");
    }
    let mut current = expr.clone();
    let mut total_rewrites = 0usize;
    for _ in 0..max_steps {
        let (next, applied) = rewrite_opt_once(&current);
        current = next;
        total_rewrites += applied;
        if applied == 0 {
            return Ok((current, total_rewrites));
        }
    }
    // Check if further rewrites remain after exhausting `max_steps`.
    let (_probe, remaining) = rewrite_opt_once(&current);
    if remaining > 0 {
        return Err("E_OPT_BUDGET: rewrite step budget exhausted before fixpoint");
    }
    Ok((current, total_rewrites))
}

// Sequential checked-sum oracle over a bounded slice (E5.1 associative monoid under proved range).
// Topic: r9 opt engine
fn reduce_sum_oracle(values: &[u64]) -> Result<u64, DagFault> {
    let mut acc = 0u64;
    for &v in values {
        acc = acc.checked_add(v).ok_or(DagFault::Overflow)?;
    }
    Ok(acc)
}

// Parallel balanced associative reduction across `workers` contiguous partitions with phase timings.
// Mirrors `NiyamActiveOptimization.reduceTree_eq_seq`.
// Topic: r9 opt engine
fn reduce_sum_parallel(
    values: &[u64],
    workers: usize,
) -> Result<(u64, PhaseTimings), &'static str> {
    let t_total = Instant::now();

    let t_setup = Instant::now();
    if !(1..=MAX_WORKERS).contains(&workers) {
        return Err("E_OPT: workers must be in 1..=64");
    }
    let len = values.len();
    let eff = if len == 0 { 1 } else { workers.min(len) };
    let setup_ns = duration_ns(t_setup.elapsed());

    let t_decode = Instant::now();
    let mut ranges = Vec::with_capacity(eff);
    for w in 0..eff {
        let start = len * w / eff;
        let end = len * (w + 1) / eff;
        ranges.push((start, end));
    }
    let decode_ns = duration_ns(t_decode.elapsed());

    let t_exec = Instant::now();
    let (total_sum, compute_ns, sync_ns) = if eff == 1 {
        let mut acc = 0u64;
        for &v in values {
            acc = acc
                .checked_add(black_box(v))
                .ok_or("E_OPT_OVERFLOW: reduction sum exceeds U64")?;
        }
        let c_ns = duration_ns(t_exec.elapsed());
        (acc, c_ns, 0u64)
    } else {
        let worker_max = AtomicU64::new(0);
        let partials: Result<Vec<u64>, &'static str> = thread::scope(|scope| {
            let mut handles = Vec::with_capacity(eff);
            for &(start, end) in &ranges {
                let slice = &values[start..end];
                let max_ref = &worker_max;
                let h = thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || -> Result<u64, &'static str> {
                        let tw = Instant::now();
                        let mut acc = 0u64;
                        for &v in slice {
                            acc = acc
                                .checked_add(black_box(v))
                                .ok_or("E_OPT_OVERFLOW: reduction sum exceeds U64")?;
                        }
                        max_ref.fetch_max(duration_ns(tw.elapsed()), Ordering::Relaxed);
                        Ok(acc)
                    })
                    .map_err(|_| "E_OPT: worker spawn failed")?;
                handles.push(h);
            }
            let mut out = Vec::with_capacity(eff);
            let mut first_err = None;
            for h in handles {
                match h.join() {
                    Ok(Ok(v)) => out.push(v),
                    Ok(Err(e)) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    }
                    Err(_) => {
                        if first_err.is_none() {
                            first_err = Some("E_OPT: worker panicked");
                        }
                    }
                }
            }
            match first_err {
                Some(e) => Err(e),
                None => Ok(out),
            }
        });
        let partials = partials?;
        let mut total = 0u64;
        for p in partials {
            total = total
                .checked_add(p)
                .ok_or("E_OPT_OVERFLOW: merged sum exceeds U64")?;
        }
        let full_ns = duration_ns(t_exec.elapsed());
        let max_w = worker_max.into_inner().min(full_ns);
        (total, max_w, full_ns.saturating_sub(max_w))
    };

    let end_to_end_ns = duration_ns(t_total.elapsed());
    Ok((
        total_sum,
        PhaseTimings {
            setup_ns,
            decode_ns,
            compute_ns,
            sync_ns,
            end_to_end_ns,
        },
    ))
}

// ---------------------------------------------------------------------------
// Workload D: Bounded E6 distributed partition-merge & backpressure replay
// ---------------------------------------------------------------------------

// Signed/authenticated partition receipt emitted by one E6 partition worker.
// Mirrors `NiyamScalableExecution.PartitionReceipt` with cryptographic SHA-256 framing.
// Topic: r9 dist engine
#[derive(Debug, Clone, PartialEq, Eq)]
struct PartitionReceipt {
    part_id: usize,
    lo: u64,
    hi: u64,
    result: Option<u64>,
    tested: u64,
    payload_bytes: usize,
    attempt: usize,
    digest: [u8; 32],
}

// Computes the canonical SHA-256 frame digest over a partition receipt's immutable fields.
// Called on receipt emission and independent coordinator verification.
// Topic: r9 dist engine
fn compute_receipt_digest(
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

// Verifies all partition receipts against quotas, digests, conflict checks, and completeness,
// returning the deterministic least matching root independent of arrival permutation.
// Topic: r9 dist engine
fn verify_and_merge_receipts(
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
        if r.part_id >= expected_partitions {
            return Err("E_DIST_PART: partition id out of bounds");
        }
        if r.payload_bytes > MAX_PARTITION_PAYLOAD_BYTES {
            return Err("E_DIST_QUOTA: single partition payload exceeds 1 MiB");
        }
        if r.attempt > MAX_RETRIES {
            return Err("E_DIST_RETRY: partition retry budget exceeded");
        }
        let expected_digest =
            compute_receipt_digest(r.part_id, r.lo, r.hi, r.result, r.payload_bytes);
        if r.digest != expected_digest {
            return Err("E_DIST_DIGEST: forged or corrupted partition digest");
        }
        if let Some((prev_res, prev_dig)) = seen[r.part_id] {
            if prev_res != r.result || prev_dig != r.digest {
                return Err("E_DIST_CONFLICT: conflicting duplicate partition receipt");
            }
            // Idempotent duplicate replay: preserves merged outcome without double-counting quota.
            continue;
        }
        total_payload = total_payload
            .checked_add(r.payload_bytes)
            .ok_or("E_DIST_QUOTA: aggregate payload overflow")?;
        if total_payload > MAX_PARTITIONS * MAX_PARTITION_PAYLOAD_BYTES {
            return Err("E_DIST_QUOTA: aggregate payload exceeds 64 MiB");
        }
        seen[r.part_id] = Some((r.result, r.digest));
        best = match (best, r.result) {
            (None, b) => b,
            (a, None) => a,
            (Some(x), Some(y)) => Some(x.min(y)),
        };
    }

    if seen.iter().any(Option::is_none) {
        return Err("E_DIST_MISSING: incomplete partition set");
    }
    Ok(best)
}

// Executes a bounded E6 K-partition first-match job over bounded backpressure channels
// (`sync_channel`), verifying SHA-256 receipts and deterministic order-independent merge.
// Topic: r9 dist engine
fn run_distributed_partition_merge(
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

    let t_exec = Instant::now();
    let (receipts, compute_ns, sync_ns) = if eff == 1 {
        let (part_id, start, end) = descriptors[0];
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
        let c_ns = duration_ns(t_exec.elapsed());
        let t_sync = Instant::now();
        let payload_bytes = 64usize;
        let digest = compute_receipt_digest(part_id, start, end, found, payload_bytes);
        let list = vec![PartitionReceipt {
            part_id,
            lo: start,
            hi: end,
            result: found,
            tested,
            payload_bytes,
            attempt: 0,
            digest,
        }];
        (list, c_ns, duration_ns(t_sync.elapsed()))
    } else {
        let worker_max = AtomicU64::new(0);
        let (tx, rx) = sync_channel::<PartitionReceipt>(channel_depth.min(eff));
        let send_res: Result<(), &'static str> = thread::scope(|scope| {
            let mut handles = Vec::with_capacity(eff);
            for &(part_id, start, end) in &descriptors {
                let tx_i = tx.clone();
                let max_ref = &worker_max;
                let h = thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || -> Result<(), &'static str> {
                        let tw = Instant::now();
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
                        let digest =
                            compute_receipt_digest(part_id, start, end, found, payload_bytes);
                        max_ref.fetch_max(duration_ns(tw.elapsed()), Ordering::Relaxed);
                        tx_i.send(PartitionReceipt {
                            part_id,
                            lo: start,
                            hi: end,
                            result: found,
                            tested,
                            payload_bytes,
                            attempt: 0,
                            digest,
                        })
                        .map_err(|_| "E_DIST_CHAN: receiver closed early")
                    })
                    .map_err(|_| "E_DIST: partition worker spawn failed")?;
                handles.push(h);
            }
            drop(tx);
            let mut first_err = None;
            for h in handles {
                match h.join() {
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
        });
        send_res?;
        let mut received = Vec::with_capacity(eff);
        for rec in rx {
            received.push(rec);
        }
        let full_ns = duration_ns(t_exec.elapsed());
        let max_w = worker_max.into_inner().min(full_ns);
        (received, max_w, full_ns.saturating_sub(max_w))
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

// ---------------------------------------------------------------------------
// Portable P1 environment telemetry, RSS sampling, and statistical summaries
// ---------------------------------------------------------------------------

// Captured host environment metadata for P1 benchmark provenance without external tools.
// Topic: r9 p1 telemetry
#[derive(Debug, Clone)]
struct HostMetadata {
    commit: String,
    os: String,
    arch: String,
    kernel: String,
    cpu_model: String,
    cpu_flags: String,
    logical_cores: usize,
    affinity: String,
    governor: String,
    rss_method: String,
}

// Resolves the current Git HEAD commit SHA by reading `.git` files directly with `std::fs`.
// Supports both regular repositories and linked worktrees (`gitdir:` files) without invoking `git`.
// Topic: r9 p1 telemetry
fn detect_git_commit() -> String {
    let git_path = Path::new(".git");
    let git_dir = if git_path.is_dir() {
        git_path.to_path_buf()
    } else if let Ok(text) = fs::read_to_string(git_path) {
        if let Some(rest) = text.trim().strip_prefix("gitdir:") {
            let p = PathBuf::from(rest.trim());
            if p.is_absolute() {
                p
            } else {
                Path::new(".").join(p)
            }
        } else {
            return "unavailable".to_owned();
        }
    } else {
        return "unavailable".to_owned();
    };

    let head = match fs::read_to_string(git_dir.join("HEAD")) {
        Ok(s) => s.trim().to_owned(),
        Err(_) => return "unavailable".to_owned(),
    };
    let Some(ref_name) = head.strip_prefix("ref:") else {
        return if head.len() >= 7 {
            head
        } else {
            "unavailable".to_owned()
        };
    };
    let ref_name = ref_name.trim();

    if let Ok(sha) = fs::read_to_string(git_dir.join(ref_name)) {
        let trimmed = sha.trim();
        if !trimmed.is_empty() {
            return trimmed.to_owned();
        }
    }
    // Check shared `commondir` for worktrees and `packed-refs`.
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
        .unwrap_or_else(|| git_dir.clone());
    if let Ok(sha) = fs::read_to_string(common_dir.join(ref_name)) {
        let trimmed = sha.trim();
        if !trimmed.is_empty() {
            return trimmed.to_owned();
        }
    }
    if let Ok(packed) = fs::read_to_string(common_dir.join("packed-refs")) {
        for line in packed.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') || line.starts_with('^') {
                continue;
            }
            let mut parts = line.split_whitespace();
            if let (Some(sha), Some(r)) = (parts.next(), parts.next()) {
                if r == ref_name {
                    return sha.to_owned();
                }
            }
        }
    }
    "unavailable".to_owned()
}

// Extracts a `Key: value` field from Linux `/proc` status or cpuinfo text.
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

// Reads current/peak process resident memory in KiB from `/proc/self/status` on Linux.
// Returns `None` cleanly on Windows/macOS where zero-unsafe stdlib has no `/proc` interface.
// Topic: r9 p1 telemetry
fn sample_rss_kib() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    let raw = parse_proc_field(&status, "VmHWM").or_else(|| parse_proc_field(&status, "VmRSS"))?;
    raw.split_whitespace().next()?.parse::<u64>().ok()
}

// Collects portable host metadata gracefully across Linux, Windows, and macOS without external tools.
// Never fabricates restricted hardware metrics; records `"unavailable"` explicitly.
// Topic: r9 p1 telemetry
fn collect_host_metadata() -> HostMetadata {
    let os = env::consts::OS.to_owned();
    let arch = env::consts::ARCH.to_owned();
    let logical_cores = thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(1);
    let commit = detect_git_commit();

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
        .unwrap_or_else(|| {
            #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
            {
                let mut f = Vec::new();
                if std::arch::is_x86_feature_detected!("sse2") {
                    f.push("sse2");
                }
                if std::arch::is_x86_feature_detected!("sse4.2") {
                    f.push("sse4.2");
                }
                if std::arch::is_x86_feature_detected!("avx") {
                    f.push("avx");
                }
                if std::arch::is_x86_feature_detected!("avx2") {
                    f.push("avx2");
                }
                if std::arch::is_x86_feature_detected!("avx512f") {
                    f.push("avx512f");
                }
                if f.is_empty() {
                    "unavailable".to_owned()
                } else {
                    f.join(" ")
                }
            }
            #[cfg(not(any(target_arch = "x86", target_arch = "x86_64")))]
            {
                "unavailable".to_owned()
            }
        });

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
        commit,
        os,
        arch,
        kernel,
        cpu_model,
        cpu_flags,
        logical_cores,
        affinity,
        governor,
        rss_method,
    }
}

// Summary distribution statistics for repeated P1 timing samples (nanoseconds).
// Uses unbiased sample standard deviation (`n - 1` denominator) and nearest-rank percentiles.
// Topic: r9 p1 telemetry
#[derive(Debug, Clone, Copy)]
struct TimingStats {
    median_ns: f64,
    iqr_ns: f64,
    mad_ns: f64,
    stddev_ns: f64,
    p95_ns: u64,
    p99_ns: u64,
    min_ns: u64,
    max_ns: u64,
}

// Computes exact median of a sorted non-empty slice of `f64` values.
// Called by `compute_timing_stats` for median, quartiles, and MAD.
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

// Computes median, IQR, MAD, unbiased sample stddev, p95, p99, min, and max from raw ns samples.
// Topic: r9 p1 telemetry
fn compute_timing_stats(samples: &[u64]) -> TimingStats {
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

    // Split halves for Tukey quartiles (exclusive of middle element when n is odd).
    let (lower, upper) = if n == 1 {
        (&as_f64[..], &as_f64[..])
    } else if n % 2 == 1 {
        (&as_f64[..n / 2], &as_f64[n / 2 + 1..])
    } else {
        (&as_f64[..n / 2], &as_f64[n / 2..])
    };
    let q1 = sorted_median_f64(lower);
    let q3 = sorted_median_f64(upper);
    let iqr_ns = (q3 - q1).max(0.0);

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

    // Nearest-rank percentiles: ceil(p * n) - 1 clamped to [0, n - 1].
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

// Escapes a UTF-8 string into a valid RFC 8259 JSON string literal body.
// Called by `write_json_report`.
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

// ---------------------------------------------------------------------------
// Oracle-first parity & negative rejection gate (runs before any timing)
// ---------------------------------------------------------------------------

// Summary record of pre-timing oracle parity and negative rejection checks.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
struct ParityGateReport {
    stream_cases_checked: usize,
    dag_cases_checked: usize,
    opt_cases_checked: usize,
    dist_cases_checked: usize,
    negative_cases_rejected: usize,
}

// Executes the mandatory oracle-first parity and fail-closed negative rejection suite across
// all configured worker counts P BEFORE warmup or timed benchmark sampling starts.
// Topic: r9 p1 harness
fn run_oracle_parity_gate(workers_list: &[usize]) -> Result<ParityGateReport, String> {
    let mut stream_cases = 0usize;
    let mut dag_cases = 0usize;
    let mut opt_cases = 0usize;
    let mut dist_cases = 0usize;
    let mut neg_cases = 0usize;

    // 1. Stream oracle parity across worker counts and boundary cases (including symbolic 9999).
    let stream_fixtures: [(u64, u64, u64); 5] = [
        (1, 50_000, 9999),
        (1, 10_000, u64::MAX),
        (0, 0, 1),
        (3334, 6666, 9999),
        (MAX_ROOT - 200, MAX_ROOT, 17),
    ];
    for &(lo, hi, divisor) in &stream_fixtures {
        let expected = stream_square_oracle(lo, hi, divisor).map_err(str::to_owned)?;
        if divisor == 9999 {
            let sym = symbolic_square_9999(lo, hi).map_err(str::to_owned)?;
            if sym.root != expected.root || sym.square != expected.square {
                return Err(format!("symbolic_square_9999 mismatch on {lo}..={hi}"));
            }
            stream_cases += 1;
        }
        for &w in workers_list {
            let (actual, _) = stream_square_parallel(lo, hi, divisor, w).map_err(str::to_owned)?;
            if actual.root != expected.root || actual.square != expected.square {
                return Err(format!(
                    "stream parity failure on {lo}..={hi} div={divisor} workers={w}: expected {:?}, got {:?}",
                    expected.root, actual.root
                ));
            }
            if actual.tested > hi - lo + 1 {
                return Err("stream tested count exceeded interval size".to_owned());
            }
            stream_cases += 1;
        }
    }

    // 2. Typed scalar DAG value parity and ordered arithmetic fault parity across worker counts
    //    and both forward and reversed within-level scheduling orders.
    let dag_ok = ScalarDag {
        nodes: vec![
            ScalarDagNode {
                op: DagOp::ConstU64(19),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(23),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(2),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstBool(true),
                ty: DagTy::Bool,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Add(0, 1),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Mul(4, 2),
                ty: DagTy::U64,
                fault_pred: Some(4),
            },
            ScalarDagNode {
                op: DagOp::Rem(5, 0),
                ty: DagTy::U64,
                fault_pred: Some(5),
            },
            ScalarDagNode {
                op: DagOp::LtU64(0, 1),
                ty: DagTy::Bool,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::EqU64(6, 2),
                ty: DagTy::Bool,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::NotBool(3),
                ty: DagTy::Bool,
                fault_pred: None,
            },
        ],
        output: 6,
    };
    let dag_div_first = ScalarDag {
        nodes: vec![
            ScalarDagNode {
                op: DagOp::ConstU64(1),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(0),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(u64::MAX),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Div(0, 1),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Add(2, 0),
                ty: DagTy::U64,
                fault_pred: Some(3),
            },
        ],
        output: 4,
    };
    let dag_overflow_first = ScalarDag {
        nodes: vec![
            ScalarDagNode {
                op: DagOp::ConstU64(1),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(0),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(u64::MAX),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Add(2, 0),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Div(0, 1),
                ty: DagTy::U64,
                fault_pred: Some(3),
            },
        ],
        output: 4,
    };
    let dag_underflow = ScalarDag {
        nodes: vec![
            ScalarDagNode {
                op: DagOp::ConstU64(3),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(9),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Sub(0, 1),
                ty: DagTy::U64,
                fault_pred: None,
            },
        ],
        output: 2,
    };
    for dag in [&dag_ok, &dag_div_first, &dag_overflow_first, &dag_underflow] {
        let expected = eval_scalar_dag_oracle(dag).map_err(str::to_owned)?;
        for &w in workers_list {
            for rev in [false, true] {
                let actual = eval_scalar_dag_parallel(dag, w, rev).map_err(str::to_owned)?;
                if actual != expected {
                    return Err(format!(
                        "scalar DAG parity failure (workers={w}, rev={rev}): expected {expected:?}, got {actual:?}"
                    ));
                }
                dag_cases += 1;
            }
        }
    }
    if eval_scalar_dag_oracle(&dag_div_first) != Ok(Err(DagFault::DivZero))
        || eval_scalar_dag_oracle(&dag_overflow_first) != Ok(Err(DagFault::Overflow))
    {
        return Err("ordered fault distinction check failed".to_owned());
    }

    // Kahn layered DAG parallel parity against sequential oracle.
    let small_layered = build_layered_benchmark_dag(8, 16).map_err(str::to_owned)?;
    let kahn_expected = eval_kahn_oracle(&small_layered).map_err(str::to_owned)?;
    for &w in workers_list {
        let (actual, _) = eval_kahn_parallel(&small_layered, w, 0).map_err(str::to_owned)?;
        if actual != kahn_expected {
            return Err(format!("Kahn DAG parallel parity failure at workers={w}"));
        }
        dag_cases += 1;
    }

    // 3. E5 bounded active rewrite parity (both ok values and fault preservation) + associative reduction.
    let env_vals = [42u64, 7u64, 0u64, u64::MAX];
    let expr_ok = OptExpr::Div(
        Box::new(OptExpr::Mul(
            Box::new(OptExpr::Add(
                Box::new(OptExpr::Sub(
                    Box::new(OptExpr::Var(0)),
                    Box::new(OptExpr::Lit(0)),
                )),
                Box::new(OptExpr::Add(
                    Box::new(OptExpr::Lit(10)),
                    Box::new(OptExpr::Lit(20)),
                )),
            )),
            Box::new(OptExpr::Lit(1)),
        )),
        Box::new(OptExpr::Lit(1)),
    );
    let expr_fault = OptExpr::Mul(
        Box::new(OptExpr::Lit(0)),
        Box::new(OptExpr::Div(
            Box::new(OptExpr::Lit(1)),
            Box::new(OptExpr::Var(2)),
        )),
    );
    let expr_overflow = OptExpr::Add(
        Box::new(OptExpr::Add(
            Box::new(OptExpr::Var(3)),
            Box::new(OptExpr::Lit(0)),
        )),
        Box::new(OptExpr::Lit(1)),
    );
    let expr_rem = OptExpr::Rem(
        Box::new(OptExpr::Add(
            Box::new(OptExpr::Var(0)),
            Box::new(OptExpr::Lit(0)),
        )),
        Box::new(OptExpr::Mul(
            Box::new(OptExpr::Lit(1)),
            Box::new(OptExpr::Var(1)),
        )),
    );
    for expr in [&expr_ok, &expr_fault, &expr_overflow, &expr_rem] {
        let before = eval_opt_oracle(expr, &env_vals);
        let (rewritten, _) = rewrite_opt_bounded(expr, MAX_EGRAPH_NODES, MAX_REWRITE_STEPS)
            .map_err(str::to_owned)?;
        let after = eval_opt_oracle(&rewritten, &env_vals);
        if before != after {
            return Err(format!(
                "E5 rewrite parity mismatch: before={before:?}, after={after:?}"
            ));
        }
        opt_cases += 1;
    }
    let red_inputs: Vec<u64> = (1..=4096u64).map(|i| (i * 13) % 97).collect();
    let red_expected =
        reduce_sum_oracle(&red_inputs).map_err(|_| "unexpected sum overflow".to_owned())?;
    for &w in workers_list {
        let (actual, _) = reduce_sum_parallel(&red_inputs, w).map_err(str::to_owned)?;
        if actual != red_expected {
            return Err(format!("E5 reduction parity failure at workers={w}"));
        }
        opt_cases += 1;
    }

    // 4. E6 distributed partition-merge parity across arrival permutations and duplicate replay.
    let dist_expected = stream_square_oracle(1, 50_000, 9999)
        .map_err(str::to_owned)?
        .root;
    for &w in workers_list {
        let (merged, receipts, _) =
            run_distributed_partition_merge(1, 50_000, 9999, w, MAX_CHANNEL_DEPTH)
                .map_err(str::to_owned)?;
        if merged != dist_expected {
            return Err(format!("E6 distributed merge mismatch at partitions={w}"));
        }
        // Reverse arrival permutation + idempotent duplicate replay must produce exact same result.
        let mut permuted: Vec<PartitionReceipt> = receipts.iter().rev().cloned().collect();
        if let Some(first) = receipts.first() {
            let mut dup = first.clone();
            dup.attempt = 1;
            permuted.push(dup);
        }
        let replayed =
            verify_and_merge_receipts(&permuted, receipts.len()).map_err(str::to_owned)?;
        if replayed != dist_expected {
            return Err(format!(
                "E6 reversed/duplicate replay mismatch at partitions={w}"
            ));
        }
        dist_cases += 2;
    }

    // 5. Mandatory fail-closed negative rejections.
    // 5a. Cyclic Kahn graph rejected.
    let cyclic = build_kahn_graph(vec![1, 2], &[(0, 1), (1, 0)]).map_err(str::to_owned)?;
    if eval_kahn_oracle(&cyclic).is_ok() {
        return Err("negative gate failed: cyclic Kahn graph was not rejected".to_owned());
    }
    neg_cases += 1;

    // 5b. Forged topological rank rejected.
    let chain = build_kahn_graph(vec![1, 2], &[(0, 1)]).map_err(str::to_owned)?;
    if validate_kahn_order(&chain, &[1, 0]).is_ok() {
        return Err("negative gate failed: forged topological rank was not rejected".to_owned());
    }
    neg_cases += 1;

    // 5c. Missing ordered fault edge rejected by scalar DAG audit.
    let missing_fault_edge = ScalarDag {
        nodes: vec![
            ScalarDagNode {
                op: DagOp::ConstU64(1),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::ConstU64(0),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Add(0, 0),
                ty: DagTy::U64,
                fault_pred: None,
            },
            ScalarDagNode {
                op: DagOp::Div(0, 1),
                ty: DagTy::U64,
                fault_pred: None,
            },
        ],
        output: 3,
    };
    if audit_scalar_dag(&missing_fault_edge).is_ok() {
        return Err("negative gate failed: missing fault edge was not rejected".to_owned());
    }
    neg_cases += 1;

    // 5d. Quota exhaustion rejected (workers > 64, divisor == 0, root > u32::MAX, E5 budget).
    if stream_square_parallel(1, 10, 7, MAX_WORKERS + 1).is_ok()
        || stream_square_parallel(1, 10, 0, 1).is_ok()
        || stream_square_parallel(1, MAX_ROOT + 1, 7, 1).is_ok()
        || rewrite_opt_bounded(&expr_ok, MAX_EGRAPH_NODES + 1, 1).is_ok()
    {
        return Err("negative gate failed: quota exceedance was not rejected".to_owned());
    }
    neg_cases += 4;

    // 5e. Forged E6 receipt digest and conflicting duplicate rejected.
    let (_, base_receipts, _) =
        run_distributed_partition_merge(1, 1000, 9999, 2, 4).map_err(str::to_owned)?;
    let mut forged = base_receipts.clone();
    forged[0].digest[0] ^= 0xFF;
    if verify_and_merge_receipts(&forged, 2).is_ok() {
        return Err("negative gate failed: forged partition digest was not rejected".to_owned());
    }
    let mut conflicting = base_receipts.clone();
    let alt_res = Some(999);
    let alt_dig = compute_receipt_digest(
        conflicting[0].part_id,
        conflicting[0].lo,
        conflicting[0].hi,
        alt_res,
        conflicting[0].payload_bytes,
    );
    conflicting.push(PartitionReceipt {
        part_id: conflicting[0].part_id,
        lo: conflicting[0].lo,
        hi: conflicting[0].hi,
        result: alt_res,
        tested: 1,
        payload_bytes: conflicting[0].payload_bytes,
        attempt: 1,
        digest: alt_dig,
    });
    if verify_and_merge_receipts(&conflicting, 2).is_ok() {
        return Err(
            "negative gate failed: conflicting duplicate receipt was not rejected".to_owned(),
        );
    }
    neg_cases += 2;

    Ok(ParityGateReport {
        stream_cases_checked: stream_cases,
        dag_cases_checked: dag_cases,
        opt_cases_checked: opt_cases,
        dist_cases_checked: dist_cases,
        negative_cases_rejected: neg_cases,
    })
}

// ---------------------------------------------------------------------------
// Benchmark runner, CLI parsing, and deterministic TSV / CSV / JSON writers
// ---------------------------------------------------------------------------

// Validated CLI configuration for the P1 benchmark run.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
struct CliConfig {
    out_dir: PathBuf,
    prefix: String,
    workers: Vec<usize>,
    warmup: usize,
    samples: usize,
    stream_items: u64,
    dag_layers: usize,
    dag_width: usize,
    dag_work_rounds: usize,
    opt_items: usize,
    dist_items: u64,
    parity_only: bool,
    allow_short_samples: bool,
}

// One raw timed sample row emitted verbatim to the TSV artifact.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
struct RawSampleRow {
    workload: &'static str,
    items: u64,
    workers: usize,
    sample_index: usize,
    timings: PhaseTimings,
    aux_state_bytes: usize,
    rss_kib: Option<u64>,
    parity_ok: bool,
    result_digest: String,
}

// Aggregated summary row for one `(workload, workers)` benchmark cell.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
struct SummaryRow {
    workload: &'static str,
    items: u64,
    workers: usize,
    warmup: usize,
    samples: usize,
    e2e: TimingStats,
    setup_median_ns: f64,
    decode_median_ns: f64,
    compute_median_ns: f64,
    sync_median_ns: f64,
    speedup_vs_p1: f64,
    efficiency: f64,
    throughput_items_per_sec: f64,
    aux_state_bytes: usize,
    peak_rss_kib: Option<u64>,
    parity_verified: bool,
}

// Prints CLI usage instructions for `r9-scalability-p1`.
// Topic: r9 p1 harness
fn usage_text() -> &'static str {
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

// Parses and validates CLI arguments strictly without panicking on untrusted input.
// Topic: r9 p1 harness
fn parse_cli(args: &[String]) -> Result<Option<CliConfig>, String> {
    let mut cfg = CliConfig {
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
    };

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        let next_val = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx)
                .cloned()
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match arg {
            "--help" | "-h" => return Ok(None),
            "--parity-only" => cfg.parity_only = true,
            "--allow-short-samples" => cfg.allow_short_samples = true,
            "--out-dir" => cfg.out_dir = PathBuf::from(next_val(&mut i, "--out-dir")?),
            "--prefix" => {
                let v = next_val(&mut i, "--prefix")?;
                if v.is_empty() || v.contains('/') || v.contains('\\') || v.contains("..") {
                    return Err("invalid --prefix: must be a simple filename stem".to_owned());
                }
                cfg.prefix = v;
            }
            "--workers" => {
                let raw = next_val(&mut i, "--workers")?;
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
                cfg.workers = parsed;
            }
            "--warmup" => {
                cfg.warmup = next_val(&mut i, "--warmup")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --warmup integer".to_owned())?;
                if cfg.warmup > MAX_WARMUP_SAMPLES {
                    return Err(format!("--warmup exceeds cap {MAX_WARMUP_SAMPLES}"));
                }
            }
            "--samples" => {
                cfg.samples = next_val(&mut i, "--samples")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --samples integer".to_owned())?;
                if cfg.samples == 0 || cfg.samples > MAX_P1_SAMPLES {
                    return Err(format!("--samples must be in 1..={MAX_P1_SAMPLES}"));
                }
            }
            "--stream-items" => {
                cfg.stream_items = next_val(&mut i, "--stream-items")?
                    .parse::<u64>()
                    .map_err(|_| "invalid --stream-items integer".to_owned())?;
                if cfg.stream_items == 0 || cfg.stream_items > MAX_ROOT {
                    return Err(format!("--stream-items must be in 1..={MAX_ROOT}"));
                }
            }
            "--dag-layers" => {
                cfg.dag_layers = next_val(&mut i, "--dag-layers")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --dag-layers integer".to_owned())?;
            }
            "--dag-width" => {
                cfg.dag_width = next_val(&mut i, "--dag-width")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --dag-width integer".to_owned())?;
            }
            "--dag-work-rounds" => {
                cfg.dag_work_rounds = next_val(&mut i, "--dag-work-rounds")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --dag-work-rounds integer".to_owned())?;
                if cfg.dag_work_rounds > 10_000 {
                    return Err("--dag-work-rounds exceeds cap 10000".to_owned());
                }
            }
            "--opt-items" => {
                cfg.opt_items = next_val(&mut i, "--opt-items")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --opt-items integer".to_owned())?;
                if cfg.opt_items == 0 || cfg.opt_items > 10_000_000 {
                    return Err("--opt-items must be in 1..=10000000".to_owned());
                }
            }
            "--dist-items" => {
                cfg.dist_items = next_val(&mut i, "--dist-items")?
                    .parse::<u64>()
                    .map_err(|_| "invalid --dist-items integer".to_owned())?;
                if cfg.dist_items == 0 || cfg.dist_items > MAX_ROOT {
                    return Err(format!("--dist-items must be in 1..={MAX_ROOT}"));
                }
            }
            other => return Err(format!("unknown argument: {other}")),
        }
        i += 1;
    }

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
    Ok(Some(cfg))
}

// Deterministic Fisher-Yates shuffle over `slice` using a fixed-seed LCG for P1 interleaving.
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

// Summarizes raw samples for one `(workload, workers)` cell and computes speedup vs `p1_median`.
// Topic: r9 p1 harness
fn build_summary_row(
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
    let setup_median_ns = compute_timing_stats(&setup_vec).median_ns;
    let decode_median_ns = compute_timing_stats(&decode_vec).median_ns;
    let compute_median_ns = compute_timing_stats(&compute_vec).median_ns;
    let sync_median_ns = compute_timing_stats(&sync_vec).median_ns;

    let baseline = p1_median_ns.unwrap_or(e2e.median_ns);
    let speedup_vs_p1 = if e2e.median_ns > 0.0 {
        baseline / e2e.median_ns
    } else {
        1.0
    };
    let efficiency = speedup_vs_p1 / (workers as f64);
    let throughput_items_per_sec = if e2e.median_ns > 0.0 {
        (items as f64) * 1_000_000_000.0 / e2e.median_ns
    } else {
        0.0
    };
    let peak_rss_kib = rows.iter().filter_map(|r| r.rss_kib).max();
    let aux_state_bytes = rows.first().map(|r| r.aux_state_bytes).unwrap_or(0);
    let parity_verified = !rows.is_empty() && rows.iter().all(|r| r.parity_ok);

    SummaryRow {
        workload,
        items,
        workers,
        warmup,
        samples: rows.len(),
        e2e,
        setup_median_ns,
        decode_median_ns,
        compute_median_ns,
        sync_median_ns,
        speedup_vs_p1,
        efficiency,
        throughput_items_per_sec,
        aux_state_bytes,
        peak_rss_kib,
        parity_verified,
    }
}

// Writes raw sample rows to a deterministic tab-separated values (`.tsv`) file.
// Topic: r9 p1 harness
fn write_samples_tsv(path: &Path, rows: &[RawSampleRow]) -> io::Result<()> {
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

// Writes summary statistics per `(workload, workers)` cell to a deterministic `.csv` file.
// Topic: r9 p1 harness
fn write_summary_csv(path: &Path, rows: &[SummaryRow]) -> io::Result<()> {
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

// Writes the full P1 JSON manifest with metadata, bounds, parity report, summaries, and caveats.
// Topic: r9 p1 harness
fn write_json_report(
    path: &Path,
    meta: &HostMetadata,
    cfg: &CliConfig,
    parity: &ParityGateReport,
    summaries: &[SummaryRow],
    tsv_name: &str,
    csv_name: &str,
) -> io::Result<()> {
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

    let mut out = String::with_capacity(4096);
    out.push_str("{\n");
    out.push_str("  \"schema_version\": \"niyam-r9-p1-v1\",\n");
    out.push_str("  \"protocol\": \"P1\",\n");
    out.push_str("  \"artifacts\": {\n");
    out.push_str(&format!(
        "    \"samples_tsv\": \"{}\",\n",
        json_escape(tsv_name)
    ));
    out.push_str(&format!(
        "    \"summary_csv\": \"{}\"\n",
        json_escape(csv_name)
    ));
    out.push_str("  },\n");
    out.push_str("  \"environment\": {\n");
    out.push_str(&format!(
        "    \"commit\": \"{}\",\n",
        json_escape(&meta.commit)
    ));
    out.push_str(&format!("    \"os\": \"{}\",\n", json_escape(&meta.os)));
    out.push_str(&format!("    \"arch\": \"{}\",\n", json_escape(&meta.arch)));
    out.push_str(&format!(
        "    \"kernel\": \"{}\",\n",
        json_escape(&meta.kernel)
    ));
    out.push_str(&format!(
        "    \"cpu_model\": \"{}\",\n",
        json_escape(&meta.cpu_model)
    ));
    out.push_str(&format!(
        "    \"cpu_flags\": \"{}\",\n",
        json_escape(&meta.cpu_flags)
    ));
    out.push_str(&format!("    \"logical_cores\": {},\n", meta.logical_cores));
    out.push_str(&format!(
        "    \"affinity\": \"{}\",\n",
        json_escape(&meta.affinity)
    ));
    out.push_str(&format!(
        "    \"governor\": \"{}\",\n",
        json_escape(&meta.governor)
    ));
    out.push_str(&format!(
        "    \"rss_method\": \"{}\"\n",
        json_escape(&meta.rss_method)
    ));
    out.push_str("  },\n");
    out.push_str("  \"declared_bounds\": {\n");
    out.push_str(&format!("    \"max_nodes\": {MAX_NODES},\n"));
    out.push_str(&format!("    \"max_edges\": {MAX_EDGES},\n"));
    out.push_str(&format!(
        "    \"max_scalar_dag_nodes\": {MAX_SCALAR_DAG_NODES},\n"
    ));
    out.push_str(&format!("    \"max_workers\": {MAX_WORKERS},\n"));
    out.push_str(&format!(
        "    \"worker_stack_bytes\": {WORKER_STACK_BYTES},\n"
    ));
    out.push_str(&format!("    \"max_worker_queue\": {MAX_WORKER_QUEUE},\n"));
    out.push_str(&format!(
        "    \"max_channel_depth\": {MAX_CHANNEL_DEPTH},\n"
    ));
    out.push_str(&format!("    \"max_partitions\": {MAX_PARTITIONS},\n"));
    out.push_str(&format!(
        "    \"max_partition_payload_bytes\": {MAX_PARTITION_PAYLOAD_BYTES},\n"
    ));
    out.push_str(&format!("    \"max_retries\": {MAX_RETRIES},\n"));
    out.push_str(&format!("    \"aux_slot_bytes\": {AUX_SLOT_BYTES},\n"));
    out.push_str(&format!("    \"aux_shared_bytes\": {AUX_SHARED_BYTES},\n"));
    out.push_str(&format!("    \"max_egraph_nodes\": {MAX_EGRAPH_NODES},\n"));
    out.push_str(&format!("    \"max_rewrite_steps\": {MAX_REWRITE_STEPS}\n"));
    out.push_str("  },\n");
    out.push_str("  \"parity_gate\": {\n");
    out.push_str("    \"passed\": true,\n");
    out.push_str(&format!(
        "    \"stream_cases_checked\": {},\n",
        parity.stream_cases_checked
    ));
    out.push_str(&format!(
        "    \"dag_cases_checked\": {},\n",
        parity.dag_cases_checked
    ));
    out.push_str(&format!(
        "    \"opt_cases_checked\": {},\n",
        parity.opt_cases_checked
    ));
    out.push_str(&format!(
        "    \"dist_cases_checked\": {},\n",
        parity.dist_cases_checked
    ));
    out.push_str(&format!(
        "    \"negative_cases_rejected\": {}\n",
        parity.negative_cases_rejected
    ));
    out.push_str("  },\n");
    out.push_str("  \"summaries\": [\n");
    for (idx, r) in summaries.iter().enumerate() {
        let rss_json = r
            .peak_rss_kib
            .map(|k| k.to_string())
            .unwrap_or_else(|| "null".to_owned());
        let comma = if idx + 1 < summaries.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"workload\": \"{}\", \"items\": {}, \"workers\": {}, \"warmup\": {}, \"samples\": {}, \"median_ns\": {:.2}, \"iqr_ns\": {:.2}, \"mad_ns\": {:.2}, \"stddev_ns\": {:.2}, \"p95_ns\": {}, \"p99_ns\": {}, \"min_ns\": {}, \"max_ns\": {}, \"setup_median_ns\": {:.2}, \"decode_median_ns\": {:.2}, \"compute_median_ns\": {:.2}, \"sync_median_ns\": {:.2}, \"speedup_vs_p1\": {:.4}, \"efficiency\": {:.4}, \"throughput_items_per_sec\": {:.2}, \"aux_state_bytes\": {}, \"peak_rss_kib\": {}, \"parity_verified\": {}}}{}\n",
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
            rss_json,
            r.parity_verified,
            comma
        ));
    }
    out.push_str("  ],\n");
    out.push_str("  \"caveats\": [\n");
    for (idx, c) in caveats.iter().enumerate() {
        let comma = if idx + 1 < caveats.len() { "," } else { "" };
        out.push_str(&format!("    \"{}\"{}\n", json_escape(c), comma));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");

    let mut file = fs::File::create(path)?;
    file.write_all(out.as_bytes())?;
    file.flush()
}

// Executes the full P1 suite: oracle parity gate -> interleaved warmup + >=15 samples -> TSV/CSV/JSON.
// Topic: r9 p1 harness
fn run_p1_suite(cfg: &CliConfig) -> Result<Vec<SummaryRow>, String> {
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

    // Prepare fixed deterministic workload inputs and sequential reference outputs once before timing.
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

    let mut raw_rows: Vec<RawSampleRow> = Vec::new();
    let mut seed: u64 = 0x4E49_5941_4D5F_5239;
    let total_rounds = cfg.warmup + cfg.samples;

    // Workload 1: E1/E3/E4 full-scan bounded stream.
    for round in 0..total_rounds {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, &mut seed);
        for w in order {
            let (out, timings) =
                stream_square_parallel(1, cfg.stream_items, u64::MAX, w).map_err(str::to_owned)?;
            let parity_ok = out.root == stream_ref.root
                && out.square == stream_ref.square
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
                    result_digest: stream_ref_digest.clone(),
                });
            }
        }
    }

    // Workload 2: E4 level-parallel Kahn DAG scheduler.
    let dag_items = (cfg.dag_layers * cfg.dag_width) as u64;
    for round in 0..total_rounds {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, &mut seed);
        for w in order {
            let (plan, timings) =
                eval_kahn_parallel(&kahn_graph, w, cfg.dag_work_rounds).map_err(str::to_owned)?;
            let parity_ok = plan == kahn_ref;
            if !parity_ok {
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
                    aux_state_bytes: kahn_graph.weights.len() * 16
                        + kahn_graph.edge_count * 16
                        + w * 64,
                    rss_kib: sample_rss_kib(),
                    parity_ok,
                    result_digest: kahn_ref_digest.clone(),
                });
            }
        }
    }

    // Workload 3: E5 parallel associative chunk reduction.
    for round in 0..total_rounds {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, &mut seed);
        for w in order {
            let (sum, timings) = reduce_sum_parallel(&opt_values, w).map_err(str::to_owned)?;
            let parity_ok = sum == opt_ref;
            if !parity_ok {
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
                    parity_ok,
                    result_digest: opt_ref_digest.clone(),
                });
            }
        }
    }

    // Workload 4: E6 bounded distributed partition-merge with SHA-256 receipts & backpressure.
    for round in 0..total_rounds {
        let mut order = cfg.workers.clone();
        deterministic_shuffle(&mut order, &mut seed);
        for w in order {
            let (merged, receipts, timings) =
                run_distributed_partition_merge(1, cfg.dist_items, u64::MAX, w, MAX_CHANNEL_DEPTH)
                    .map_err(str::to_owned)?;
            let parity_ok = merged == dist_ref && receipts.len() == w;
            if !parity_ok {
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
                    parity_ok,
                    result_digest: dist_ref_digest.clone(),
                });
            }
        }
    }

    // Sort raw rows deterministically by `(workload, workers, sample_index)` before writing.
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

    let tsv_name = format!("{}-samples.tsv", cfg.prefix);
    let csv_name = format!("{}-summary.csv", cfg.prefix);
    let json_name = format!("{}-report.json", cfg.prefix);
    let tsv_path = cfg.out_dir.join(&tsv_name);
    let csv_path = cfg.out_dir.join(&csv_name);
    let json_path = cfg.out_dir.join(&json_name);

    write_samples_tsv(&tsv_path, &raw_rows).map_err(|e| format!("failed to write TSV: {e}"))?;
    write_summary_csv(&csv_path, &summaries).map_err(|e| format!("failed to write CSV: {e}"))?;
    write_json_report(
        &json_path, &meta, cfg, &parity, &summaries, &tsv_name, &csv_name,
    )
    .map_err(|e| format!("failed to write JSON: {e}"))?;

    println!(
        "HOST commit={} os={} arch={} cores={} rss_method=\"{}\"",
        meta.commit, meta.os, meta.arch, meta.logical_cores, meta.rss_method
    );
    println!("WORKLOAD\tP\tMEDIAN_MS\tP95_MS\tSPEEDUP\tEFF\tAUX_B\tPARITY");
    for s in &summaries {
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
    Ok(summaries)
}

// Program entrypoint parsing arguments and reporting errors cleanly without panicking.
// Topic: r9 p1 harness
fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let cfg = match parse_cli(&args) {
        Ok(Some(c)) => c,
        Ok(None) => {
            println!("{}", usage_text());
            return;
        }
        Err(msg) => {
            eprintln!("E_CLI: {msg}\n{}", usage_text());
            std::process::exit(2);
        }
    };
    if let Err(err) = run_p1_suite(&cfg) {
        eprintln!("E_BENCH: {err}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Verifies pure safe-Rust SHA-256 matches FIPS 180-4 empty and "abc" test vectors.
    // Topic: tests
    #[test]
    fn sha256_fips_vectors() {
        assert_eq!(
            hex_digest(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex_digest(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    // Verifies stream partitions cover every interval disjointly and worker counts agree with oracle.
    // Topic: tests
    #[test]
    fn stream_partition_coverage_and_worker_parity() {
        for count in 1u64..=97 {
            for workers in 1usize..=64.min(count as usize) {
                let mut cursor = 17u64;
                for i in 0..workers {
                    let (start, end) = partition_bounds(17, count, workers, i);
                    assert_eq!(start, cursor);
                    assert!(end > start);
                    cursor = end;
                }
                assert_eq!(cursor, 17 + count);
            }
        }
        for (lo, hi, div) in [
            (1, 20_000, 9999),
            (1, 1000, u64::MAX),
            (MAX_ROOT - 50, MAX_ROOT, 13),
        ] {
            let expected = stream_square_oracle(lo, hi, div).unwrap();
            for w in [1, 2, 4, 8, 16] {
                let (actual, _) = stream_square_parallel(lo, hi, div, w).unwrap();
                assert_eq!(actual.root, expected.root);
                assert_eq!(actual.square, expected.square);
                assert_eq!(aux_stream_state_bytes(w), w * 64 + 64);
            }
        }
        assert!(stream_square_parallel(1, 10, 0, 1).is_err());
        assert!(stream_square_parallel(1, 10, 7, 0).is_err());
        assert!(stream_square_parallel(1, 10, 7, 65).is_err());
        assert!(stream_square_parallel(1, MAX_ROOT + 1, 7, 1).is_err());
    }

    // Verifies typed scalar DAG preserves exact values and ordered arithmetic faults across schedules.
    // Topic: tests
    #[test]
    fn scalar_dag_fault_order_and_negative_audit() {
        let div_then_overflow = ScalarDag {
            nodes: vec![
                ScalarDagNode {
                    op: DagOp::ConstU64(1),
                    ty: DagTy::U64,
                    fault_pred: None,
                },
                ScalarDagNode {
                    op: DagOp::ConstU64(0),
                    ty: DagTy::U64,
                    fault_pred: None,
                },
                ScalarDagNode {
                    op: DagOp::ConstU64(u64::MAX),
                    ty: DagTy::U64,
                    fault_pred: None,
                },
                ScalarDagNode {
                    op: DagOp::Div(0, 1),
                    ty: DagTy::U64,
                    fault_pred: None,
                },
                ScalarDagNode {
                    op: DagOp::Add(2, 0),
                    ty: DagTy::U64,
                    fault_pred: Some(3),
                },
            ],
            output: 4,
        };
        assert_eq!(
            eval_scalar_dag_oracle(&div_then_overflow),
            Ok(Err(DagFault::DivZero))
        );
        for w in [1, 2, 4, 8] {
            for rev in [false, true] {
                assert_eq!(
                    eval_scalar_dag_parallel(&div_then_overflow, w, rev),
                    Ok(Err(DagFault::DivZero))
                );
            }
        }
        // Removing the fault predecessor must be rejected fail-closed.
        let mut forged = div_then_overflow.clone();
        forged.nodes[4].fault_pred = None;
        assert!(audit_scalar_dag(&forged).is_err());
        // Self-edge must be rejected fail-closed.
        let self_edge = ScalarDag {
            nodes: vec![ScalarDagNode {
                op: DagOp::Add(0, 0),
                ty: DagTy::U64,
                fault_pred: None,
            }],
            output: 0,
        };
        assert!(audit_scalar_dag(&self_edge).is_err());
    }

    // Verifies Kahn DAG rejects cycles, forged ranks, and overflow while parallel levels match oracle.
    // Topic: tests
    #[test]
    fn kahn_dag_parallel_parity_and_rejections() {
        let g = build_layered_benchmark_dag(6, 12).unwrap();
        let expected = eval_kahn_oracle(&g).unwrap();
        for w in [1, 2, 4, 8] {
            let (actual, _) = eval_kahn_parallel(&g, w, 0).unwrap();
            assert_eq!(actual, expected);
        }
        let cyc = build_kahn_graph(vec![1, 1], &[(0, 1), (1, 0)]).unwrap();
        assert!(eval_kahn_oracle(&cyc).is_err());
        let ok_chain = build_kahn_graph(vec![1, 1], &[(0, 1)]).unwrap();
        assert!(validate_kahn_order(&ok_chain, &[1, 0]).is_err());
        assert!(validate_kahn_order(&ok_chain, &[0]).is_err());
        let ovf = build_kahn_graph(vec![u64::MAX, 1], &[(0, 1)]).unwrap();
        assert!(eval_kahn_oracle(&ovf).is_err());
    }

    // Verifies E5 active rewrites preserve values and faults and reject budget exhaustion.
    // Topic: tests
    #[test]
    fn e5_rewrite_soundness_and_negative_counterexamples() {
        let env = [11u64, 0u64, u64::MAX];
        let unsafe_zero_mul = OptExpr::Mul(
            Box::new(OptExpr::Lit(0)),
            Box::new(OptExpr::Div(
                Box::new(OptExpr::Lit(1)),
                Box::new(OptExpr::Var(1)),
            )),
        );
        let (rewritten, _) = rewrite_opt_bounded(&unsafe_zero_mul, 64, 16).unwrap();
        assert_eq!(
            eval_opt_oracle(&unsafe_zero_mul, &env),
            Err(DagFault::DivZero)
        );
        assert_eq!(eval_opt_oracle(&rewritten, &env), Err(DagFault::DivZero));

        // Budget exhaustion rejects fail-closed.
        assert!(rewrite_opt_bounded(&unsafe_zero_mul, 2, 16).is_err());
        assert!(rewrite_opt_bounded(&unsafe_zero_mul, MAX_EGRAPH_NODES + 1, 16).is_err());
        assert!(rewrite_opt_bounded(&unsafe_zero_mul, 64, MAX_REWRITE_STEPS + 1).is_err());
    }

    // Verifies E6 distributed partition-merge permutation invariance, duplicate replay, and tamper rejection.
    // Topic: tests
    #[test]
    fn e6_distributed_replay_and_tamper_rejection() {
        let expected = stream_square_oracle(1, 20_000, 9999).unwrap().root;
        let (merged, receipts, _) = run_distributed_partition_merge(1, 20_000, 9999, 4, 4).unwrap();
        assert_eq!(merged, expected);

        let mut rev: Vec<PartitionReceipt> = receipts.iter().rev().cloned().collect();
        let mut dup = receipts[2].clone();
        dup.attempt = 2;
        rev.push(dup);
        assert_eq!(verify_and_merge_receipts(&rev, 4).unwrap(), expected);

        // Reject missing partition.
        assert!(verify_and_merge_receipts(&receipts[..3], 4).is_err());
        // Reject forged digest.
        let mut tampered = receipts.clone();
        tampered[1].digest[3] ^= 1;
        assert!(verify_and_merge_receipts(&tampered, 4).is_err());
        // Reject retry quota exhaustion.
        let mut over_retry = receipts.clone();
        over_retry[0].attempt = MAX_RETRIES + 1;
        assert!(verify_and_merge_receipts(&over_retry, 4).is_err());
        // Reject payload quota exhaustion.
        let mut over_payload = receipts.clone();
        over_payload[0].payload_bytes = MAX_PARTITION_PAYLOAD_BYTES + 1;
        assert!(verify_and_merge_receipts(&over_payload, 4).is_err());
    }

    // Verifies P1 statistics estimator (median, IQR, MAD, unbiased stddev, p95/p99) and CLI validation.
    // Topic: tests
    #[test]
    fn p1_statistics_and_cli_validation() {
        let stats = compute_timing_stats(&[10, 20, 30, 40, 50]);
        assert!((stats.median_ns - 30.0).abs() < 1e-9);
        assert!((stats.iqr_ns - 30.0).abs() < 1e-9); // Q3=45, Q1=15
        assert!((stats.mad_ns - 10.0).abs() < 1e-9);
        // Unbiased sample stddev of [10,20,30,40,50]: sqrt(1000 / 4) = sqrt(250)
        assert!((stats.stddev_ns - 250.0f64.sqrt()).abs() < 1e-9);
        assert_eq!(stats.p95_ns, 50);
        assert_eq!(stats.min_ns, 10);
        assert_eq!(stats.max_ns, 50);

        // Enforce >=15 samples by default; reject missing worker 1 or bad prefix.
        assert!(parse_cli(&["--samples".into(), "5".into()]).is_err());
        assert!(parse_cli(&["--workers".into(), "2,4".into()]).is_err());
        assert!(parse_cli(&["--prefix".into(), "../bad".into()]).is_err());
    }

    // End-to-end test running the complete P1 suite into a temporary scratch directory and
    // verifying generated TSV, CSV, and JSON files are non-empty and schema-valid.
    // Topic: tests
    #[test]
    fn end_to_end_p1_artifact_generation() {
        let mut dir = env::temp_dir();
        dir.push(format!("niyam-r9-p1-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let cfg = CliConfig {
            out_dir: dir.clone(),
            prefix: "smoke".to_owned(),
            workers: vec![1, 2, 4],
            warmup: 1,
            samples: 15,
            stream_items: 25_000,
            dag_layers: 4,
            dag_width: 8,
            dag_work_rounds: 4,
            opt_items: 4_000,
            dist_items: 25_000,
            parity_only: false,
            allow_short_samples: false,
        };
        let summaries = run_p1_suite(&cfg).unwrap();
        assert_eq!(summaries.len(), 12); // 4 workloads x 3 worker counts
        assert!(summaries
            .iter()
            .all(|s| s.parity_verified && s.samples == 15));

        let tsv = fs::read_to_string(dir.join("smoke-samples.tsv")).unwrap();
        let csv = fs::read_to_string(dir.join("smoke-summary.csv")).unwrap();
        let json = fs::read_to_string(dir.join("smoke-report.json")).unwrap();
        assert_eq!(tsv.lines().count(), 1 + 12 * 15);
        assert_eq!(csv.lines().count(), 1 + 12);
        assert!(json.contains("\"schema_version\": \"niyam-r9-p1-v1\""));
        assert!(json.contains("\"protocol\": \"P1\""));
        assert!(json.contains("\"passed\": true"));

        let _ = fs::remove_dir_all(&dir);
    }
}
