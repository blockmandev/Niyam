//! Workload B: Bounded Kahn execution DAG with a persistent bounded-channel (`sync_channel`) worker pool.

use crate::common::{
    duration_ns, PhaseTimings, MAX_EDGES, MAX_NODES, MAX_WORKERS, MAX_WORKER_QUEUE,
    WORKER_STACK_BYTES,
};
use std::{
    collections::VecDeque,
    hint::black_box,
    sync::{
        mpsc::{sync_channel, Receiver, SyncSender},
        RwLock,
    },
    thread::{self, Scope, ScopedJoinHandle},
    time::Instant,
};

/// Bounded weighted Kahn execution graph mirroring `.nydag` in `EXECUTION_GRAPH.md`.
/// Callers: `build_kahn_graph`, `validate_kahn_order`, `plan_kahn_levels`, `eval_kahn_oracle`, `eval_kahn_parallel`.
/// Related: `EXECUTION_GRAPH.md`, `proofs/ExecutionGraph.lean`.
// Topic: r9 dag engine
#[derive(Debug, Clone)]
pub(crate) struct KahnGraph {
    pub(crate) weights: Vec<u64>,
    pub(crate) predecessors: Vec<Vec<usize>>,
    pub(crate) successors: Vec<Vec<usize>>,
    pub(crate) edge_count: usize,
}

/// Verified Kahn plan containing topological order, dependency levels, and computed node values.
/// Callers: `eval_kahn_oracle`, `eval_kahn_parallel`, `parity`, `runner`, `tests`.
/// Related: `KahnGraph`.
// Topic: r9 dag engine
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct KahnPlan {
    pub(crate) order: Vec<usize>,
    pub(crate) levels: Vec<usize>,
    pub(crate) values: Vec<u64>,
}

/// Builds a bounded weighted Kahn graph validating node/edge caps and endpoint bounds.
/// Fails closed if quotas or node IDs are out of bounds.
/// Callers: `build_layered_benchmark_dag`, `parity`, `tests`.
/// Related: `MAX_NODES`, `MAX_EDGES`.
// Topic: r9 dag engine
pub(crate) fn build_kahn_graph(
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

/// Independent linear rank/permutation certificate checker for a proposed topological order.
/// Rejects incomplete orders, duplicate/out-of-range nodes, and dependency-violating ranks.
/// Callers: `plan_kahn_levels`, `parity`, `tests`.
/// Related: `proofs/ExecutionGraph.lean`.
// Topic: r9 dag engine
pub(crate) fn validate_kahn_order(graph: &KahnGraph, order: &[usize]) -> Result<(), &'static str> {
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

/// Computes Kahn topological order and dependency levels, rejecting cycles fail-closed.
/// Callers: `eval_kahn_oracle`, `eval_kahn_parallel`.
/// Related: `validate_kahn_order`.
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

/// Sequential reference oracle for bounded weighted Kahn graph evaluation.
/// Callers: `parity::verify_dag_parity`, `parity::verify_negative_dag_rejections`, `tests`.
/// Related: `eval_kahn_parallel`.
// Topic: r9 dag engine
pub(crate) fn eval_kahn_oracle(graph: &KahnGraph) -> Result<KahnPlan, &'static str> {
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

/// Evaluates one weighted Kahn node with controlled deterministic mixing (`work_rounds`).
/// Computes exact E1 `.nydag` checked U64 sum when `work_rounds == 0`.
/// Callers: `eval_kahn_slice_locked`, `run_kahn_buckets_single`.
/// Related: `eval_kahn_oracle`.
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

/// Bounded channel pair connecting the coordinator to one persistent Kahn level worker.
/// Dropping the peer closes both channels so idle or blocked workers exit promptly.
/// Callers: `spawn_kahn_workers`, `run_kahn_batch_parallel`, `run_kahn_buckets_pool`.
/// Related: `benchmarks/ternary-session.rs::StreamPeer`.
// Topic: r9 dag engine
struct KahnWorkerPeer<'env> {
    job_tx: SyncSender<&'env [usize]>,
    res_rx: Receiver<(Result<Vec<(usize, u64)>, &'static str>, u64)>,
}

/// Evaluates a ready Kahn slice under a shared read lock, releasing the guard before returning.
/// Callers: `spawn_kahn_workers`, `run_kahn_batch_parallel`.
/// Related: `eval_kahn_node_value`, `apply_kahn_updates`.
// Topic: r9 dag engine
fn eval_kahn_slice_locked(
    graph: &KahnGraph,
    values_lock: &RwLock<Vec<u64>>,
    slice: &[usize],
    work_rounds: usize,
) -> Result<Vec<(usize, u64)>, &'static str> {
    let guard = values_lock
        .read()
        .map_err(|_| "E_DAG: state read lock poisoned")?;
    let mut local = Vec::with_capacity(slice.len());
    for &node in slice {
        local.push((node, eval_kahn_node_value(graph, &guard, node, work_rounds)?));
    }
    Ok(local)
}

/// Writes one level batch's node outputs into `values_lock` under a single uncontended write lock.
/// Callers: `run_kahn_batch_parallel`.
/// Related: `eval_kahn_slice_locked`.
// Topic: r9 dag engine
fn apply_kahn_updates(
    values_lock: &RwLock<Vec<u64>>,
    parts: Vec<Vec<(usize, u64)>>,
) -> Result<(), &'static str> {
    let mut guard = values_lock
        .write()
        .map_err(|_| "E_DAG: state write lock poisoned")?;
    for part in parts {
        for (node, val) in part {
            guard[node] = val;
        }
    }
    Ok(())
}

/// Spawns `helper_count` persistent scoped workers with capacity-1 bounded `sync_channel` pairs.
/// Reused across every level in one `eval_kahn_parallel` call to eliminate inner-loop thread spawns.
/// Callers: `run_kahn_buckets_pool`.
/// Related: `KahnWorkerPeer`, `join_kahn_workers`.
// Topic: r9 dag engine
fn spawn_kahn_workers<'scope, 'env>(
    scope: &'scope Scope<'scope, 'env>,
    graph: &'env KahnGraph,
    values_lock: &'env RwLock<Vec<u64>>,
    helper_count: usize,
    work_rounds: usize,
) -> Result<(Vec<ScopedJoinHandle<'scope, ()>>, Vec<KahnWorkerPeer<'env>>), &'static str> {
    let mut handles = Vec::with_capacity(helper_count);
    let mut peers = Vec::with_capacity(helper_count);
    for _ in 0..helper_count {
        let (job_tx, job_rx) = sync_channel::<&'env [usize]>(1);
        let (res_tx, res_rx) = sync_channel::<(Result<Vec<(usize, u64)>, &'static str>, u64)>(1);
        let handle = thread::Builder::new()
            .stack_size(WORKER_STACK_BYTES)
            .spawn_scoped(scope, move || {
                while let Ok(slice) = job_rx.recv() {
                    let tw = Instant::now();
                    let out = eval_kahn_slice_locked(graph, values_lock, slice, work_rounds);
                    let elapsed = duration_ns(tw.elapsed());
                    let failed = out.is_err();
                    if res_tx.send((out, elapsed)).is_err() || failed {
                        break;
                    }
                }
            })
            .map_err(|_| "E_DAG: persistent worker spawn failed")?;
        handles.push(handle);
        peers.push(KahnWorkerPeer { job_tx, res_rx });
    }
    Ok((handles, peers))
}

/// Joins every persistent Kahn worker handle and reports any thread panic cleanly.
/// Must be called only after dropping all `KahnWorkerPeer` senders.
/// Callers: `run_kahn_buckets_pool`.
/// Related: `spawn_kahn_workers`.
// Topic: r9 dag engine
fn join_kahn_workers(handles: Vec<ScopedJoinHandle<'_, ()>>) -> Result<(), &'static str> {
    let mut join_err = None;
    for handle in handles {
        if handle.join().is_err() && join_err.is_none() {
            join_err = Some("E_DAG: persistent worker panicked");
        }
    }
    match join_err {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

/// Receives results from `active_peers`, combining them with `main_res` and tracking max worker time.
/// Drains every active peer reply even on error so all workers release read locks cleanly.
/// Callers: `run_kahn_batch_parallel`.
/// Related: `KahnWorkerPeer`.
// Topic: r9 dag engine
fn collect_kahn_peer_results(
    active_peers: &[KahnWorkerPeer<'_>],
    main_res: Result<Vec<(usize, u64)>, &'static str>,
    mut max_w_ns: u64,
) -> Result<(Vec<Vec<(usize, u64)>>, u64), &'static str> {
    let mut first_err = main_res.as_ref().err().copied();
    let mut parts = Vec::with_capacity(active_peers.len() + 1);
    if let Ok(part) = main_res {
        parts.push(part);
    }
    for peer in active_peers {
        match peer.res_rx.recv() {
            Ok((Ok(part), w_ns)) => {
                max_w_ns = max_w_ns.max(w_ns);
                parts.push(part);
            }
            Ok((Err(err), w_ns)) => {
                max_w_ns = max_w_ns.max(w_ns);
                if first_err.is_none() {
                    first_err = Some(err);
                }
            }
            Err(_) => {
                if first_err.is_none() {
                    first_err = Some("E_DAG: worker response channel closed");
                }
            }
        }
    }
    match first_err {
        Some(err) => Err(err),
        None => Ok((parts, max_w_ns)),
    }
}

/// Dispatches one bounded ready batch across the main thread and `eff - 1` persistent workers.
/// Returns `(compute_ns, sync_ns)` for this batch.
/// Callers: `dispatch_all_kahn_buckets`.
/// Related: `collect_kahn_peer_results`, `apply_kahn_updates`.
// Topic: r9 dag engine
fn run_kahn_batch_parallel<'env>(
    graph: &'env KahnGraph,
    values_lock: &'env RwLock<Vec<u64>>,
    batch: &'env [usize],
    eff: usize,
    work_rounds: usize,
    peers: &[KahnWorkerPeer<'env>],
) -> Result<(u64, u64), &'static str> {
    let t_lvl = Instant::now();
    let len = batch.len();
    if eff == 1 {
        let tc = Instant::now();
        let part = eval_kahn_slice_locked(graph, values_lock, batch, work_rounds)?;
        let c_ns = duration_ns(tc.elapsed());
        let ts = Instant::now();
        apply_kahn_updates(values_lock, vec![part])?;
        return Ok((c_ns, duration_ns(ts.elapsed())));
    }
    let active_helpers = eff - 1;
    for helper_idx in 0..active_helpers {
        let w = helper_idx + 1;
        let slice = &batch[(len * w / eff)..(len * (w + 1) / eff)];
        peers[helper_idx]
            .job_tx
            .send(slice)
            .map_err(|_| "E_DAG: worker request channel closed")?;
    }
    let tm = Instant::now();
    let main_res = eval_kahn_slice_locked(graph, values_lock, &batch[0..(len / eff)], work_rounds);
    let main_ns = duration_ns(tm.elapsed());
    let (parts, max_w_ns) =
        collect_kahn_peer_results(&peers[..active_helpers], main_res, main_ns)?;
    let ts_merge = Instant::now();
    apply_kahn_updates(values_lock, parts)?;
    let merge_ns = duration_ns(ts_merge.elapsed());
    let full_lvl_ns = duration_ns(t_lvl.elapsed());
    let clamped_compute = max_w_ns.min(full_lvl_ns);
    let level_sync = full_lvl_ns.saturating_sub(clamped_compute).max(merge_ns);
    Ok((clamped_compute, level_sync))
}

/// Evaluates all Kahn levels sequentially without locking or spawning when `workers == 1`.
/// Returns `(compute_ns, sync_ns)`.
/// Callers: `eval_kahn_parallel`.
/// Related: `run_kahn_buckets_pool`.
// Topic: r9 dag engine
fn run_kahn_buckets_single(
    graph: &KahnGraph,
    buckets: &[Vec<usize>],
    work_rounds: usize,
    values: &mut [u64],
) -> Result<(u64, u64), &'static str> {
    let mut compute_ns = 0u64;
    let mut sync_ns = 0u64;
    for bucket in buckets {
        for batch in bucket.chunks(MAX_WORKER_QUEUE) {
            let tc = Instant::now();
            let mut updates = Vec::with_capacity(batch.len());
            for &node in batch {
                updates.push((node, eval_kahn_node_value(graph, values, node, work_rounds)?));
            }
            compute_ns = compute_ns.saturating_add(duration_ns(tc.elapsed()));
            let ts = Instant::now();
            for (node, val) in updates {
                values[node] = val;
            }
            sync_ns = sync_ns.saturating_add(duration_ns(ts.elapsed()));
        }
    }
    Ok((compute_ns, sync_ns))
}

/// Runs every level bucket through `peers`, respecting bounded `workers * MAX_WORKER_QUEUE` chunks.
/// Callers: `run_kahn_buckets_pool`.
/// Related: `run_kahn_batch_parallel`.
// Topic: r9 dag engine
fn dispatch_all_kahn_buckets<'env>(
    graph: &'env KahnGraph,
    values_lock: &'env RwLock<Vec<u64>>,
    buckets: &'env [Vec<usize>],
    workers: usize,
    work_rounds: usize,
    peers: &[KahnWorkerPeer<'env>],
) -> Result<(u64, u64), &'static str> {
    let mut compute_ns = 0u64;
    let mut sync_ns = 0u64;
    let batch_limit = workers.saturating_mul(MAX_WORKER_QUEUE).max(1);
    for bucket in buckets {
        if bucket.is_empty() {
            continue;
        }
        for batch in bucket.chunks(batch_limit) {
            let eff = workers.min(batch.len());
            let (c_ns, s_ns) =
                run_kahn_batch_parallel(graph, values_lock, batch, eff, work_rounds, peers)?;
            compute_ns = compute_ns.saturating_add(c_ns);
            sync_ns = sync_ns.saturating_add(s_ns);
        }
    }
    Ok((compute_ns, sync_ns))
}

/// Spawns `workers - 1` persistent workers once, evaluates all Kahn levels, and tears down cleanly.
/// Pool spawn and teardown overhead are explicitly recorded in `sync_ns`.
/// Callers: `eval_kahn_parallel`.
/// Related: `spawn_kahn_workers`, `dispatch_all_kahn_buckets`, `join_kahn_workers`.
// Topic: r9 dag engine
fn run_kahn_buckets_pool(
    graph: &KahnGraph,
    buckets: &[Vec<usize>],
    workers: usize,
    work_rounds: usize,
    values: Vec<u64>,
) -> Result<(Vec<u64>, u64, u64), &'static str> {
    let values_lock = RwLock::new(values);
    let (compute_ns, sync_ns) = thread::scope(|scope| {
        let t_spawn = Instant::now();
        let (handles, peers) =
            spawn_kahn_workers(scope, graph, &values_lock, workers - 1, work_rounds)?;
        let spawn_ns = duration_ns(t_spawn.elapsed());
        let exec_res =
            dispatch_all_kahn_buckets(graph, &values_lock, buckets, workers, work_rounds, &peers);
        let t_join = Instant::now();
        drop(peers);
        let join_res = join_kahn_workers(handles);
        let join_ns = duration_ns(t_join.elapsed());
        let (c_ns, s_ns) = exec_res?;
        join_res?;
        Ok((
            c_ns,
            s_ns.saturating_add(spawn_ns).saturating_add(join_ns),
        ))
    })?;
    let final_values = values_lock
        .into_inner()
        .map_err(|_| "E_DAG: state lock poisoned on extraction")?;
    Ok((final_values, compute_ns, sync_ns))
}

/// Level-parallel Kahn DAG evaluator across `workers` persistent bounded-channel workers.
/// Returns verified plan and separated setup/decode/compute/sync phase timings.
/// Callers: `parity`, `runner::prepare_benchmark_fixtures`, `runner::measure_kahn_samples`, `tests`.
/// Related: `run_kahn_buckets_single`, `run_kahn_buckets_pool`.
// Topic: r9 dag engine
pub(crate) fn eval_kahn_parallel(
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

    let (values, compute_ns, sync_ns) = if workers == 1 {
        let (c_ns, s_ns) = run_kahn_buckets_single(graph, &buckets, work_rounds, &mut values)?;
        (values, c_ns, s_ns)
    } else {
        run_kahn_buckets_pool(graph, &buckets, workers, work_rounds, values)?
    };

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

/// Constructs a deterministic layered diamond DAG (`layers * width` nodes) with bounded edges.
/// Used for P1 Kahn parallel level-scheduler parity and scaling benchmarks.
/// Callers: `parity`, `runner::prepare_benchmark_fixtures`, `tests`.
/// Related: `build_kahn_graph`.
// Topic: r9 dag engine
pub(crate) fn build_layered_benchmark_dag(
    layers: usize,
    width: usize,
) -> Result<KahnGraph, &'static str> {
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
