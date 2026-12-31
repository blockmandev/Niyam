//! Experimental host execution foundation. No external scheduler or crates.
//! This is not yet a native Niyam source/ELF compilation profile.
use niyam_core::sha256_hex;
use niyam_proof::{
    ExecBounds, MAX_AUX_STATE_BYTES, MAX_CHANNEL_DEPTH, MAX_EDGES, MAX_NODES,
    MAX_PARTITION_PAYLOAD_BYTES, MAX_PARTITIONS, MAX_RETRIES, MAX_TOTAL_PAYLOAD_BYTES,
    WORKER_STACK_BYTES, aux_state_bytes,
};
use std::{
    collections::VecDeque,
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc,
    },
    thread,
};

/// Maximum admitted square-root endpoint so `n * n` fits in `u64`.
///
/// Topic: e1 e4 e6 host execution graph
const MAX_ROOT: u64 = u32::MAX as u64;
/// Minimum level width required to spawn scoped worker threads in E4 execution.
///
/// Topic: e1 e4 e6 host execution graph
const PARALLEL_LEVEL_MIN_WIDTH: usize = 4;
/// Result alias returning typed static diagnostic strings on host execution errors.
///
/// Topic: e1 e4 e6 host execution graph
type Result<T> = std::result::Result<T, &'static str>;

/// Directed dependency graph parsed from `.nydag` format with dense IDs `0..nodes`.
///
/// Topic: e1 e4 e6 host execution graph
#[derive(Debug)]
pub(crate) struct Graph {
    // IDs are dense 0..nodes. The file's edge order is part of the plan.
    weights: Vec<u64>,
    successors: Vec<Vec<usize>>,
    predecessors: Vec<Vec<usize>>,
    edges: usize,
}

/// Verified Kahn topological execution plan with dependency levels and computed values.
///
/// Topic: e1 e4 e6 host execution graph
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Plan {
    pub order: Vec<usize>,
    pub levels: Vec<usize>,
    pub values: Vec<u64>,
}

impl Graph {
    /// Parse a bounded `.nydag` graph (`nodes <count>`, `node <id> <weight>`,
    /// and `edge <from> <to>` records), rejecting malformed input, duplicate or
    /// missing nodes, and quota violations before planning.
    ///
    /// Topic: e1 e4 e6 host execution graph
    pub(crate) fn parse(source: &str) -> Result<Self> {
        let mut lines = source.lines().filter_map(|line| {
            let line = line.split('#').next()?.trim();
            (!line.is_empty()).then_some(line)
        });
        let header = lines.next().ok_or("E_DAG: missing header")?;
        let count = header
            .strip_prefix("nodes ")
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n > 0 && n <= MAX_NODES)
            .ok_or("E_DAG: invalid node budget")?;
        let mut weights = vec![None; count];
        let mut successors = vec![Vec::new(); count];
        let mut predecessors = vec![Vec::new(); count];
        let mut edges = 0;
        for line in lines {
            let mut fields = line.split_whitespace();
            let kind = fields.next().ok_or("E_DAG: record")?;
            let id = fields
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n < count)
                .ok_or("E_DAG: invalid node id")?;
            let value = fields.next().ok_or("E_DAG: missing value")?;
            if fields.next().is_some() {
                return Err("E_DAG: extra field");
            }
            match kind {
                "node" => {
                    let value = value.parse::<u64>().map_err(|_| "E_DAG: invalid weight")?;
                    if weights[id].replace(value).is_some() {
                        return Err("E_DAG: duplicate node");
                    }
                }
                "edge" => {
                    let to = value
                        .parse::<usize>()
                        .ok()
                        .filter(|&n| n < count)
                        .ok_or("E_DAG: invalid target")?;
                    if edges == MAX_EDGES {
                        return Err("E_DAG: edge budget exceeded");
                    }
                    successors[id].push(to);
                    predecessors[to].push(id);
                    edges += 1;
                }
                _ => return Err("E_DAG: unknown record"),
            }
        }
        let weights = weights
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("E_DAG: missing node")?;
        Ok(Self {
            weights,
            successors,
            predecessors,
            edges,
        })
    }

    /// Run FIFO Kahn topological sorting, compute dependency levels, and
    /// independently validate the full permutation before returning.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn plan_order_and_levels(&self) -> Result<(Vec<usize>, Vec<usize>)> {
        let n = self.weights.len();
        let mut remaining = vec![0usize; n];
        for list in &self.successors {
            for &to in list {
                remaining[to] += 1;
            }
        }
        let mut ready: VecDeque<_> = (0..n).filter(|&i| remaining[i] == 0).collect();
        let mut order = Vec::with_capacity(n);
        let mut levels = vec![0usize; n];
        while let Some(node) = ready.pop_front() {
            order.push(node);
            for &to in &self.successors[node] {
                levels[to] = levels[to].max(levels[node] + 1);
                remaining[to] -= 1;
                if remaining[to] == 0 {
                    ready.push_back(to);
                }
            }
        }
        // Fail before evaluation if the graph is cyclic.
        if order.len() != n {
            return Err("E_DAG_CYCLE: dependency cycle");
        }
        self.validate_order(&order)?;
        Ok((order, levels))
    }

    /// Compute one node's value from its initial weight plus all predecessor
    /// results using checked `u64` addition in deterministic predecessor order.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn eval_node(&self, node: usize, values: &[u64]) -> Result<u64> {
        let mut acc = self.weights[node];
        for &pred in &self.predecessors[node] {
            acc = acc
                .checked_add(values[pred])
                .ok_or("E_DAG_OVERFLOW: node sum exceeds U64")?;
        }
        Ok(acc)
    }

    /// Execute the graph sequentially in validated Kahn topological order.
    ///
    /// Topic: e1 e4 e6 host execution graph
    pub(crate) fn execute(&self) -> Result<Plan> {
        let (order, levels) = self.plan_order_and_levels()?;
        let mut values = self.weights.clone();
        for &node in &order {
            values[node] = self.eval_node(node, &values)?;
        }
        Ok(Plan {
            order,
            levels,
            values,
        })
    }

    /// Execute the graph by Kahn dependency levels with bounded workers
    /// (`1..=64`), bounded ready-queue capacity (`1..=1024`), and `O(P)`
    /// auxiliary coordination state, preserving exact sequential results and
    /// checked-arithmetic overflow detection.
    ///
    /// Topic: e1 e4 e6 host execution graph
    pub(crate) fn execute_parallel(&self, workers: usize, queue_cap: usize) -> Result<Plan> {
        self.execute_parallel_inner(workers, queue_cap, false)
    }

    /// Internal level-parallel executor supporting optional within-level order
    /// reversal for deterministic schedule-permutation parity testing.
    ///
    /// Called by `execute_parallel` and tests in `execution_graph::tests`.
    /// Delegates bounds checking to `validate_parallel_exec_bounds`, level
    /// grouping to `build_level_buckets`, and chunk dispatch to
    /// `execute_bucket`.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn execute_parallel_inner(
        &self,
        workers: usize,
        queue_cap: usize,
        reverse_within_level: bool,
    ) -> Result<Plan> {
        let chunk_limit = self.validate_parallel_exec_bounds(workers, queue_cap)?;
        let (order, levels) = self.plan_order_and_levels()?;
        let mut buckets = build_level_buckets(&order, &levels);
        let mut values = self.weights.clone();
        for bucket in &mut buckets {
            if reverse_within_level {
                bucket.reverse();
            }
            self.execute_bucket(bucket, &mut values, workers, chunk_limit)?;
        }
        Ok(Plan {
            order,
            levels,
            values,
        })
    }

    /// Validate graph, worker, queue-capacity, and `O(P)` auxiliary state
    /// budgets before launching level-parallel execution, returning the
    /// bounded chunk width (`workers * queue_cap`).
    ///
    /// Called by `execute_parallel_inner`. Reuses `ExecBounds::validate` and
    /// `aux_state_bytes` from `niyam_proof`.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn validate_parallel_exec_bounds(&self, workers: usize, queue_cap: usize) -> Result<usize> {
        let bounds = ExecBounds {
            queue_cap,
            ..ExecBounds::for_graph(self.weights.len(), self.edges, workers)
        };
        bounds
            .validate()
            .map_err(|_| "E_EXEC_QUOTA: invalid graph, worker, or queue bounds")?;
        let aux =
            aux_state_bytes(workers).map_err(|_| "E_EXEC_BOUNDS: workers must be in 1..=64")?;
        if aux > MAX_AUX_STATE_BYTES {
            return Err("E_EXEC_QUOTA: O(P) auxiliary state budget exceeded");
        }
        workers
            .checked_mul(queue_cap)
            .ok_or("E_EXEC_QUOTA: level queue budget overflow")
    }

    /// Evaluate a single Kahn dependency level in bounded chunks, falling back
    /// to sequential evaluation when width is below `PARALLEL_LEVEL_MIN_WIDTH`
    /// or `workers == 1`, and scattering parallel outputs back deterministically.
    ///
    /// Called by `execute_parallel_inner`. Delegates parallel dispatch to
    /// `eval_chunk_parallel` and scatter to `apply_chunk_results`.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn execute_bucket(
        &self,
        bucket: &[usize],
        values: &mut [u64],
        workers: usize,
        chunk_limit: usize,
    ) -> Result<()> {
        for chunk in bucket.chunks(chunk_limit) {
            let effective = workers.min(chunk.len());
            if effective == 1 || chunk.len() < PARALLEL_LEVEL_MIN_WIDTH {
                for &node in chunk {
                    values[node] = self.eval_node(node, values)?;
                }
                continue;
            }
            let results = self.eval_chunk_parallel(chunk, values, effective)?;
            apply_chunk_results(chunk, effective, results, values);
        }
        Ok(())
    }

    /// Evaluate one independent level chunk across `effective` scoped worker
    /// threads with explicit `WORKER_STACK_BYTES` stacks, returning per-worker
    /// output vectors in partition order.
    ///
    /// Called by `execute_bucket`. Uses `partition` and `eval_node_slice` to
    /// mirror sequential checked-arithmetic node evaluation.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn eval_chunk_parallel(
        &self,
        chunk: &[usize],
        snapshot: &[u64],
        effective: usize,
    ) -> Result<Vec<Vec<u64>>> {
        let len = chunk.len() as u64;
        thread::scope(|scope| -> Result<Vec<Vec<u64>>> {
            let mut handles = Vec::with_capacity(effective);
            for i in 0..effective {
                let (s, e) = partition(0, len, effective, i);
                let slice = &chunk[s as usize..e as usize];
                let handle = thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || self.eval_node_slice(slice, snapshot))
                    .map_err(|_| "E_STREAM: worker creation failed")?;
                handles.push(handle);
            }
            let mut out = Vec::with_capacity(effective);
            for handle in handles {
                out.push(
                    handle
                        .join()
                        .map_err(|_| "E_DAG: parallel worker panicked")??,
                );
            }
            Ok(out)
        })
    }

    /// Evaluate a contiguous slice of same-level nodes against an immutable
    /// parent-level snapshot so workers share no mutable state.
    ///
    /// Called by `eval_chunk_parallel`. Reuses `Graph::eval_node` so checked
    /// arithmetic semantics match `execute`.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn eval_node_slice(&self, slice: &[usize], snapshot: &[u64]) -> Result<Vec<u64>> {
        let mut local = Vec::with_capacity(slice.len());
        for &node in slice {
            local.push(self.eval_node(node, snapshot)?);
        }
        Ok(local)
    }

    /// Independent linear certificate replay checking that `order` is a full
    /// permutation with strictly increasing ranks along every directed edge.
    ///
    /// Topic: e1 e4 e6 host execution graph
    fn validate_order(&self, order: &[usize]) -> Result<()> {
        let n = self.weights.len();
        if order.len() != n {
            return Err("E_DAG_CERT: incomplete order");
        }
        let mut rank = vec![usize::MAX; n];
        for (i, &node) in order.iter().enumerate() {
            if node >= n || rank[node] != usize::MAX {
                return Err("E_DAG_CERT: invalid permutation");
            }
            rank[node] = i;
        }
        for (from, list) in self.successors.iter().enumerate() {
            for &to in list {
                if rank[from] >= rank[to] {
                    return Err("E_DAG_CERT: invalid dependency");
                }
            }
        }
        Ok(())
    }

    /// Return the total number of directed dependency edges in the graph.
    ///
    /// Topic: e1 e4 e6 host execution graph
    pub(crate) fn edge_count(&self) -> usize {
        self.edges
    }
}

/// Deterministic first-match square-search outcome across streaming, symbolic,
/// and distributed partition-merge execution modes.
///
/// Topic: e1 e4 e6 host execution graph
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Search {
    pub root: Option<u64>,
    pub tested: u64,
    pub workers: usize,
}

/// Validate inclusive range endpoints and nonzero divisor before scanning or
/// partitioning.
///
/// Topic: e1 e4 e6 host execution graph
fn validate_range(lo: u64, hi: u64, divisor: u64) -> Result<()> {
    if lo > hi || hi > MAX_ROOT || divisor == 0 {
        return Err("E_STREAM: require lo <= hi <= 4294967295 and nonzero divisor");
    }
    Ok(())
}

/// Compute half-open contiguous partition `[start, end)` using exact `u64`
/// arithmetic (`count <= 2^32`, `workers <= 64`).
///
/// Topic: e1 e4 e6 host execution graph
fn partition(lo: u64, count: u64, workers: usize, i: usize) -> (u64, u64) {
    (
        lo + count * i as u64 / workers as u64,
        lo + count * (i + 1) as u64 / workers as u64,
    )
}

/// Execute bounded-memory multi-worker streaming first-match search over
/// `[lo, hi]` with `O(P)` auxiliary state (`P * 64 + 64` bytes).
///
/// Topic: e1 e4 e6 host execution graph
pub(crate) fn stream_square(lo: u64, hi: u64, divisor: u64, workers: usize) -> Result<Search> {
    validate_range(lo, hi, divisor)?;
    if aux_state_bytes(workers).is_err() {
        return Err("E_STREAM: workers must be 1..64");
    }
    let count = hi - lo + 1;
    let workers = (workers as u64).min(count) as usize;
    let best = AtomicU64::new(u64::MAX);
    let tested = AtomicU64::new(0);
    let scan = |i| {
        let (start, end) = partition(lo, count, workers, i);
        let mut local = 0;
        for root in start..end {
            // A stale relaxed load can only cause extra work, never prune a
            // smaller candidate: best monotonically decreases to a real match.
            if root >= best.load(Ordering::Relaxed) {
                break;
            }
            local += 1;
            if (root * root).is_multiple_of(divisor) {
                best.fetch_min(root, Ordering::Relaxed);
                break;
            }
        }
        tested.fetch_add(local, Ordering::Relaxed);
    };
    // No external threadpool; one-worker baseline uses the caller.
    if workers == 1 {
        scan(0);
    } else {
        thread::scope(|scope| -> Result<()> {
            for i in 0..workers {
                let scan = &scan;
                thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || scan(i))
                    .map_err(|_| "E_STREAM: worker creation failed")?;
            }
            Ok(())
        })?;
    }
    let root = best.into_inner();
    Ok(Search {
        root: (root != u64::MAX).then_some(root),
        tested: tested.into_inner(),
        workers,
    })
}

/// Apply the exact symbolic rule `9999 | n^2 <-> 3333 | n` with a checked
/// concrete witness; no generalized symbolic solver is admitted.
///
/// Topic: e1 e4 e6 host execution graph
pub(crate) fn symbolic_square_9999(lo: u64, hi: u64) -> Result<Search> {
    validate_range(lo, hi, 9999)?;
    let root = lo.div_ceil(3333) * 3333;
    let root = (root <= hi).then_some(root);
    if root.is_some_and(|r| !(r * r).is_multiple_of(9999)) {
        return Err("E_STREAM: symbolic witness mismatch");
    }
    Ok(Search {
        root,
        tested: u64::from(root.is_some()),
        workers: 0,
    })
}

/// E6 distributed partition receipt binding a half-open range slice, its
/// local first-match result, retry/payload metadata, and canonical SHA-256
/// digest.
///
/// Topic: e6 distributed partition merge
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PartitionReceipt {
    pub partition_id: usize,
    pub total_partitions: usize,
    pub lo: u64,
    pub hi: u64,
    pub divisor: u64,
    pub root: Option<u64>,
    pub tested: u64,
    pub payload_bytes: usize,
    pub retry_count: usize,
    pub digest_hex: String,
}

impl PartitionReceipt {
    /// Compute the canonical LF SHA-256 digest binding every receipt field
    /// except `retry_count` (so idempotent retries share the same receipt digest).
    ///
    /// Topic: e6 distributed partition merge
    pub(crate) fn expected_digest(&self) -> String {
        let root_text = self
            .root
            .map_or_else(|| "none".to_owned(), |r| r.to_string());
        let canonical = format!(
            "niyam-dist-receipt-v1\npart={}\ntotal={}\nlo={}\nhi={}\ndivisor={}\nroot={root_text}\npayload={}\n",
            self.partition_id,
            self.total_partitions,
            self.lo,
            self.hi,
            self.divisor,
            self.payload_bytes
        );
        sha256_hex(canonical.as_bytes())
    }
}

/// Associative, commutative, idempotent least-witness combinator matching
/// `NiyamScalableExecution.optMin`.
///
/// Topic: e6 distributed partition merge
fn opt_min(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) => Some(x.min(y)),
    }
}

/// Execute `partitions` contiguous slices across a bounded synchronous
/// backpressure channel (`chan_depth <= 64`) and emit canonical SHA-256 signed
/// receipts.
///
/// Topic: e6 distributed partition merge
pub(crate) fn build_partition_receipts(
    lo: u64,
    hi: u64,
    divisor: u64,
    partitions: usize,
    chan_depth: usize,
) -> Result<Vec<PartitionReceipt>> {
    validate_range(lo, hi, divisor)?;
    if partitions == 0 || partitions > MAX_PARTITIONS {
        return Err("E_DIST_BOUNDS: partitions must be in 1..=64");
    }
    if chan_depth == 0 || chan_depth > MAX_CHANNEL_DEPTH {
        return Err("E_DIST_BOUNDS: channel depth must be in 1..=64");
    }
    let count = hi - lo + 1;
    let effective = (partitions as u64).min(count) as usize;
    let (tx, rx) = mpsc::sync_channel::<Result<PartitionReceipt>>(chan_depth);
    let collector = thread::spawn(move || -> Result<Vec<PartitionReceipt>> {
        let mut out = Vec::with_capacity(effective);
        for item in rx {
            out.push(item?);
        }
        Ok(out)
    });
    for i in 0..effective {
        let (start, end) = partition(lo, count, effective, i);
        let mut found = None;
        let mut tested = 0u64;
        for root in start..end {
            tested += 1;
            if (root * root).is_multiple_of(divisor) {
                found = Some(root);
                break;
            }
        }
        let mut receipt = PartitionReceipt {
            partition_id: i,
            total_partitions: effective,
            lo: start,
            hi: end,
            divisor,
            root: found,
            tested,
            payload_bytes: 0,
            retry_count: 0,
            digest_hex: String::new(),
        };
        receipt.payload_bytes = receipt.expected_digest().len();
        receipt.digest_hex = receipt.expected_digest();
        tx.send(Ok(receipt))
            .map_err(|_| "E_DIST_QUOTA: bounded backpressure channel closed")?;
    }
    drop(tx);
    collector
        .join()
        .map_err(|_| "E_DIST_QUOTA: receipt collector panicked")?
}

/// Group topological-order nodes into per-level buckets indexed by Kahn depth
/// so nodes within each bucket are mutually independent.
///
/// Called by `Graph::execute_parallel_inner`. Mirrors the level decomposition
/// produced by `Graph::plan_order_and_levels`.
///
/// Topic: e1 e4 e6 host execution graph
fn build_level_buckets(order: &[usize], levels: &[usize]) -> Vec<Vec<usize>> {
    let max_level = levels.iter().copied().max().unwrap_or(0);
    let mut buckets = vec![Vec::new(); max_level + 1];
    for &node in order {
        buckets[levels[node]].push(node);
    }
    buckets
}

/// Write per-worker parallel chunk evaluation results back into `values` at
/// their exact partition offsets so results are independent of thread timing.
///
/// Called by `Graph::execute_bucket`. Uses `partition` matching
/// `Graph::eval_chunk_parallel`.
///
/// Topic: e1 e4 e6 host execution graph
fn apply_chunk_results(
    chunk: &[usize],
    effective: usize,
    results: Vec<Vec<u64>>,
    values: &mut [u64],
) {
    let len = chunk.len() as u64;
    for (i, local) in results.into_iter().enumerate() {
        let (s, _) = partition(0, len, effective, i);
        for (offset, val) in local.into_iter().enumerate() {
            values[chunk[s as usize + offset]] = val;
        }
    }
}

/// Validate range, partition count, channel depth, and retry quota bounds for
/// E6 distributed receipt merging, returning the effective partition count.
///
/// Called by `merge_partition_receipts`. Reuses `validate_range`.
///
/// Topic: e6 distributed partition merge
fn validate_merge_bounds(
    lo: u64,
    hi: u64,
    divisor: u64,
    partitions: usize,
    chan_depth: usize,
    max_retries: usize,
) -> Result<usize> {
    validate_range(lo, hi, divisor)?;
    if partitions == 0 || partitions > MAX_PARTITIONS {
        return Err("E_DIST_BOUNDS: partitions must be in 1..=64");
    }
    if chan_depth == 0 || chan_depth > MAX_CHANNEL_DEPTH {
        return Err("E_DIST_BOUNDS: channel depth must be in 1..=64");
    }
    if max_retries > MAX_RETRIES {
        return Err("E_DIST_QUOTA: max retries exceeds bound");
    }
    let count = hi - lo + 1;
    Ok((partitions as u64).min(count) as usize)
}

/// Validate an optional partition root against its half-open range and
/// divisibility predicate using explicit checked multiplication.
///
/// Called by `validate_partition_receipt`. Prevents silent overflow without
/// relying on short-circuit evaluation order.
///
/// Topic: e6 distributed partition merge
fn validate_partition_root(
    root: Option<u64>,
    exp_lo: u64,
    exp_hi: u64,
    divisor: u64,
) -> Result<()> {
    let Some(root) = root else {
        return Ok(());
    };
    if root < exp_lo || root >= exp_hi {
        return Err("E_DIST_CONTRACT: partition root violates range or predicate");
    }
    if root
        .checked_mul(root)
        .is_none_or(|sq| !sq.is_multiple_of(divisor))
    {
        return Err("E_DIST_CONTRACT: partition root violates range or predicate");
    }
    Ok(())
}

/// Independently verify one E6 partition receipt's index, payload and retry
/// quotas, expected range boundaries, root contract, and SHA-256 digest.
///
/// Called by `merge_partition_receipts`. Delegates range/predicate verification
/// to `validate_partition_root` and digest recomputation to
/// `PartitionReceipt::expected_digest`.
///
/// Topic: e6 distributed partition merge
fn validate_partition_receipt(
    r: &PartitionReceipt,
    lo: u64,
    count: u64,
    divisor: u64,
    effective: usize,
    max_retries: usize,
) -> Result<()> {
    if r.partition_id >= effective || r.total_partitions != effective {
        return Err("E_DIST_BOUNDS: invalid partition index or total");
    }
    if r.payload_bytes > MAX_PARTITION_PAYLOAD_BYTES {
        return Err("E_DIST_QUOTA: partition payload exceeds 1 MiB");
    }
    if r.retry_count > max_retries {
        return Err("E_DIST_QUOTA: retry quota exhausted");
    }
    let (exp_lo, exp_hi) = partition(lo, count, effective, r.partition_id);
    if r.lo != exp_lo || r.hi != exp_hi || r.divisor != divisor {
        return Err("E_DIST_BOUNDS: partition boundary or divisor mismatch");
    }
    validate_partition_root(r.root, exp_lo, exp_hi, divisor)?;
    if r.digest_hex != r.expected_digest() {
        return Err("E_DIST_DIGEST: forged or corrupted partition receipt digest");
    }
    Ok(())
}

/// Independently verify and merge E6 distributed partition receipts in any
/// arrival order, rejecting missing/extra partitions, out-of-contract results,
/// forged SHA-256 digests, conflicting duplicate replays, and payload/retry
/// quota exhaustion fail-closed.
///
/// Called by `search_distributed` and CLI/unit tests. Delegates bounds checks
/// to `validate_merge_bounds` and per-receipt checks to
/// `validate_partition_receipt`.
///
/// Topic: e6 distributed partition merge
pub(crate) fn merge_partition_receipts(
    receipts: &[PartitionReceipt],
    lo: u64,
    hi: u64,
    divisor: u64,
    partitions: usize,
    chan_depth: usize,
    max_retries: usize,
) -> Result<Search> {
    let effective = validate_merge_bounds(lo, hi, divisor, partitions, chan_depth, max_retries)?;
    let count = hi - lo + 1;
    let mut seen: Vec<Option<&PartitionReceipt>> = vec![None; effective];
    let mut total_payload = 0usize;
    let mut tested_total = 0u64;
    let mut best = None;

    for r in receipts {
        validate_partition_receipt(r, lo, count, divisor, effective, max_retries)?;
        if let Some(prev) = seen[r.partition_id] {
            if prev.root != r.root || prev.digest_hex != r.digest_hex {
                return Err("E_DIST_CONFLICT: conflicting duplicate partition receipt");
            }
            // Idempotent duplicate replay: keep first verified receipt.
            continue;
        }
        total_payload = total_payload
            .checked_add(r.payload_bytes)
            .filter(|&n| n <= MAX_TOTAL_PAYLOAD_BYTES)
            .ok_or("E_DIST_QUOTA: aggregate payload exceeds 64 MiB")?;
        seen[r.partition_id] = Some(r);
        tested_total = tested_total.saturating_add(r.tested);
        best = opt_min(best, r.root);
    }

    if seen.iter().any(Option::is_none) {
        return Err("E_DIST_MISSING: missing one or more partition receipts");
    }
    Ok(Search {
        root: best,
        tested: tested_total,
        workers: effective,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use niyam_proof::{MAX_WORKER_QUEUE, MAX_WORKERS};
    const DIAMOND: &str = include_str!("../../../examples/execution_diamond.nydag");

    #[test]
    fn dag_dependency_and_values() {
        let graph = Graph::parse(DIAMOND).unwrap();
        let plan = graph.execute().unwrap();
        assert_eq!(plan.order, [0, 1, 2, 3]);
        assert_eq!(plan.levels, [0, 1, 1, 2]);
        assert_eq!(plan.values, [2, 5, 7, 23]);
        assert_eq!(graph.edge_count(), 4);
        for forged in [[0, 2, 3, 1], [0, 1, 1, 3], [4, 1, 2, 3]] {
            assert!(graph.validate_order(&forged).is_err());
        }
        assert!(graph.validate_order(&[0, 1, 2]).is_err());
    }

    #[test]
    fn dag_rejects_cycle_malformed_overflow() {
        for source in [
            "nodes 0",
            "nodes 100001",
            "nodes 1\nnode 0 1\nnode 0 2",
            "nodes 2\nnode 0 1",
            "nodes 1\nnode 0 1\nedge 0 1",
        ] {
            assert!(Graph::parse(source).is_err(), "{source}");
        }
        let cycle = Graph::parse("nodes 2\nnode 0 1\nnode 1 2\nedge 0 1\nedge 1 0").unwrap();
        assert_eq!(cycle.execute(), Err("E_DAG_CYCLE: dependency cycle"));
        let overflow =
            Graph::parse("nodes 2\nnode 0 18446744073709551615\nnode 1 1\nedge 0 1").unwrap();
        assert!(overflow.execute().is_err());
    }

    #[test]
    fn partitions_are_bounded_complete_and_disjoint() {
        for count in 1..=100 {
            for workers in 1..=64.min(count as usize) {
                let mut next = 17;
                for i in 0..workers {
                    let (start, end) = partition(17, count, workers, i);
                    assert_eq!(start, next);
                    assert!(end > start);
                    next = end;
                }
                assert_eq!(next, 17 + count);
            }
        }
    }

    #[test]
    fn stream_deterministic_and_bounded() {
        for (lo, hi, divisor) in [
            (1, 1_000_000_000, 9999),
            (0, 0, 1),
            (1, 100, 9999),
            (MAX_ROOT - 20, MAX_ROOT, 17),
            (10, 100, 9),
        ] {
            // For the billion-range fixture, the sequential oracle exits at 3333.
            let expected = (lo..=hi).find(|n| (n * n).is_multiple_of(divisor));
            for workers in [1, 2, 4, 8, 16] {
                let result = stream_square(lo, hi, divisor, workers).unwrap();
                assert_eq!(result.root, expected);
                assert!(result.tested <= hi - lo + 1);
            }
        }
        assert!(stream_square(1, 2, 0, 1).is_err());
        assert!(stream_square(0, MAX_ROOT + 1, 1, 1).is_err());
        assert!(stream_square(1, 2, 2, 65).is_err());
    }

    /// Verify E4 parallel level execution matches sequential Kahn results
    /// across worker counts and reversed within-level orders while rejecting
    /// invalid worker and queue quotas.
    ///
    /// Topic: tests
    #[test]
    fn parallel_dag_levels_parity_and_bounds() {
        // Wide level (width 8) triggers actual multi-worker scoped thread dispatch.
        let mut src = String::from("nodes 10\nnode 0 3\nnode 9 1\n");
        for i in 1..=8 {
            src.push_str(&format!("node {i} {i}\nedge 0 {i}\nedge {i} 9\n"));
        }
        let graph = Graph::parse(&src).unwrap();
        let seq = graph.execute().unwrap();
        for workers in [1, 2, 4, 8] {
            let fwd = graph.execute_parallel(workers, MAX_WORKER_QUEUE).unwrap();
            let rev = graph
                .execute_parallel_inner(workers, MAX_WORKER_QUEUE, true)
                .unwrap();
            assert_eq!(fwd, seq);
            assert_eq!(rev, seq);
        }
        assert!(graph.execute_parallel(0, MAX_WORKER_QUEUE).is_err());
        assert!(
            graph
                .execute_parallel(MAX_WORKERS + 1, MAX_WORKER_QUEUE)
                .is_err()
        );
        assert!(graph.execute_parallel(4, 0).is_err());
        assert!(graph.execute_parallel(4, MAX_WORKER_QUEUE + 1).is_err());
    }

    /// Verify E6 distributed partition-merge produces order-independent results
    /// across arrival permutations and idempotent retries while rejecting
    /// forged SHA-256 digests, conflicting duplicates, missing partitions,
    /// out-of-contract roots, and payload/retry quota overflows.
    ///
    /// Topic: tests
    #[test]
    fn distributed_partition_merge_and_negative_rejections() {
        let lo = 1;
        let hi = 50_000;
        let divisor = 9999;
        let expected = stream_square(lo, hi, divisor, 4).unwrap().root;
        let receipts = build_partition_receipts(lo, hi, divisor, 8, 4).unwrap();
        // Forward order.
        let merged =
            merge_partition_receipts(&receipts, lo, hi, divisor, 8, 4, MAX_RETRIES).unwrap();
        assert_eq!(merged.root, expected);
        // Reversed arrival order + idempotent duplicate replay.
        let mut shuffled: Vec<_> = receipts.iter().rev().cloned().collect();
        let mut dup = receipts[0].clone();
        dup.retry_count = 2;
        shuffled.push(dup);
        let merged_rev =
            merge_partition_receipts(&shuffled, lo, hi, divisor, 8, 4, MAX_RETRIES).unwrap();
        assert_eq!(merged_rev.root, expected);

        // Missing partition fails closed.
        assert_eq!(
            merge_partition_receipts(&receipts[..receipts.len() - 1], lo, hi, divisor, 8, 4, 3)
                .unwrap_err(),
            "E_DIST_MISSING: missing one or more partition receipts"
        );
        // Forged SHA-256 digest fails closed.
        let mut forged = receipts.clone();
        forged[0].digest_hex = "0".repeat(64);
        assert_eq!(
            merge_partition_receipts(&forged, lo, hi, divisor, 8, 4, 3).unwrap_err(),
            "E_DIST_DIGEST: forged or corrupted partition receipt digest"
        );
        // Conflicting duplicate receipt fails closed.
        let mut conflict = receipts.clone();
        let mut bad_dup = receipts[0].clone();
        bad_dup.root = Some(bad_dup.lo);
        bad_dup.digest_hex = bad_dup.expected_digest();
        conflict.push(bad_dup);
        assert!(merge_partition_receipts(&conflict, lo, hi, divisor, 8, 4, 3).is_err());
        // Retry quota exhaustion fails closed.
        let mut retries = receipts.clone();
        retries[0].retry_count = MAX_RETRIES + 1;
        assert_eq!(
            merge_partition_receipts(&retries, lo, hi, divisor, 8, 4, MAX_RETRIES).unwrap_err(),
            "E_DIST_QUOTA: retry quota exhausted"
        );
        // Per-partition payload exhaustion (> 1 MiB) fails closed.
        let mut big = receipts.clone();
        big[0].payload_bytes = MAX_PARTITION_PAYLOAD_BYTES + 1;
        big[0].digest_hex = big[0].expected_digest();
        assert_eq!(
            merge_partition_receipts(&big, lo, hi, divisor, 8, 4, MAX_RETRIES).unwrap_err(),
            "E_DIST_QUOTA: partition payload exceeds 1 MiB"
        );
        // Invalid partition count and channel depth fail closed.
        assert!(build_partition_receipts(lo, hi, divisor, 0, 4).is_err());
        assert!(build_partition_receipts(lo, hi, divisor, 65, 4).is_err());
        assert!(build_partition_receipts(lo, hi, divisor, 4, 0).is_err());
        assert!(build_partition_receipts(lo, hi, divisor, 4, 65).is_err());
    }

    #[test]
    fn symbolic_matches_stream_at_boundaries() {
        for (lo, hi) in [
            (0, 0),
            (1, 1_000_000_000),
            (3333, 3333),
            (3334, 6665),
            (3334, 6666),
            (MAX_ROOT - 5000, MAX_ROOT),
        ] {
            assert_eq!(
                symbolic_square_9999(lo, hi).unwrap().root,
                stream_square(lo, hi, 9999, 4).unwrap().root
            );
        }
    }
}
