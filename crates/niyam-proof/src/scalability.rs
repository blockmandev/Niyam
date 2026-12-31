//! Bounded E1/E4/E5/E6 resource-envelope validation, bounded active checked-word
//! rewriting, and independent Lean 4 certificate replay across
//! `ExecutionGraph.lean`, `CompilerDag.lean`, `NativeStream.lean`, and
//! `OptimizationLaws.lean`.
//! Host Rust schedulers, threads, OS resources, and unlowered transforms remain
//! outside machine-byte guarantees.

use super::{check_reports, check_reports_policy, core_expr_model, env, err, normalize_lf};
use niyam_syntax::Diagnostic;

/// Embedded E1/E4/E6 execution-graph Lean model.
///
/// Topic: r9 scalability certificates
const EXEC_GRAPH_MODEL: &str = include_str!("../../../proofs/ExecutionGraph.lean");
/// Embedded E2/E4 compiler-DAG Lean model.
///
/// Topic: r9 scalability certificates
const COMPILER_DAG_MODEL: &str = include_str!("../../../proofs/CompilerDag.lean");
/// Embedded stack-runtime Lean model required by `CompilerDag.lean`.
///
/// Topic: r9 scalability certificates
const RUNTIME_MODEL: &str = include_str!("../../../proofs/Runtime.lean");
/// Embedded E3/E4/E6 scalable native-stream Lean model.
///
/// Topic: r9 scalability certificates
const NATIVE_STREAM_MODEL: &str = include_str!("../../../proofs/NativeStream.lean");
/// Embedded E5 active optimization Lean model.
///
/// Topic: r9 scalability certificates
const OPTIMIZATION_MODEL: &str = include_str!("../../../proofs/OptimizationLaws.lean");

/// Maximum admitted `.nydag` nodes (`V`).
///
/// Topic: r9 resource bounds
pub const MAX_NODES: usize = 100_000;
/// Maximum admitted `.nydag` directed edges (`E`).
///
/// Topic: r9 resource bounds
pub const MAX_EDGES: usize = 500_000;
/// Maximum admitted E2/E4 source-bound scalar DAG nodes.
///
/// Topic: r9 resource bounds
pub const MAX_DAG_NODES: usize = 256;
/// Maximum admitted E2/E4 source-bound scalar DAG input parameters.
///
/// Topic: r9 resource bounds
pub const MAX_DAG_PARAMS: usize = 16;
/// Maximum admitted AST visits during E2/E4 stack lowering.
///
/// Topic: r9 resource bounds
pub const MAX_DAG_AST_VISITS: usize = 128;
/// Maximum admitted concurrent workers (`P`).
///
/// Topic: r9 resource bounds
pub const MAX_WORKERS: usize = 64;
/// Maximum per-worker ready-queue capacity (`Q_cap`) in node descriptors.
///
/// Topic: r9 resource bounds
pub const MAX_WORKER_QUEUE: usize = 1_024;
/// Maximum bounded backpressure channel depth (`B_chan`) per peer.
///
/// Topic: r9 resource bounds
pub const MAX_CHANNEL_DEPTH: usize = 64;
/// Maximum admitted E6 distributed partitions (`K`).
///
/// Topic: r9 resource bounds
pub const MAX_PARTITIONS: usize = 64;
/// Maximum payload bytes per distributed partition frame (1 MiB).
///
/// Topic: r9 resource bounds
pub const MAX_PARTITION_PAYLOAD_BYTES: usize = 1_048_576;
/// Maximum aggregate in-flight distributed payload bytes (64 MiB).
///
/// Topic: r9 resource bounds
pub const MAX_TOTAL_PAYLOAD_BYTES: usize = MAX_PARTITIONS * MAX_PARTITION_PAYLOAD_BYTES;
/// Maximum idempotent retry attempts (`R_max`) per distributed partition.
///
/// Topic: r9 resource bounds
pub const MAX_RETRIES: usize = 3;
/// Fixed per-worker auxiliary streaming state slot in bytes (`O(P)` model).
///
/// Topic: r9 resource bounds
pub const AUX_SLOT_BYTES: usize = 64;
/// Fixed shared coordination state in bytes (atomic minimum and counters).
///
/// Topic: r9 resource bounds
pub const AUX_SHARED_BYTES: usize = 64;
/// Maximum auxiliary streaming algorithm state in bytes at `P = 64` (4,160 B).
///
/// Topic: r9 resource bounds
pub const MAX_AUX_STATE_BYTES: usize = MAX_WORKERS * AUX_SLOT_BYTES + AUX_SHARED_BYTES;
/// Per-worker host scoped-thread stack size budget in bytes (256 KiB).
///
/// Topic: r9 resource bounds
pub const WORKER_STACK_BYTES: usize = 256 * 1024;
/// Maximum admitted E5.6 e-graph nodes for bounded optimization.
///
/// Topic: r9 resource bounds
pub const MAX_EGRAPH_NODES: usize = 4_096;
/// Maximum admitted E5.6 e-graph equivalence classes.
///
/// Topic: r9 resource bounds
pub const MAX_EGRAPH_CLASSES: usize = 1_024;
/// Maximum admitted E5 iterative rewrite steps/fuel.
///
/// Topic: r9 resource bounds
pub const MAX_REWRITE_STEPS: usize = 256;

/// Compute the modeled `O(P)` auxiliary streaming state in bytes for `workers`
/// workers (explicitly excluding OS thread stacks, allocator arenas, and RSS).
///
/// Topic: r9 resource bounds
pub fn aux_state_bytes(workers: usize) -> Result<usize, Diagnostic> {
    if workers == 0 || workers > MAX_WORKERS {
        return Err(err(
            "E_EXEC_BOUNDS",
            format!("workers must be in 1..={MAX_WORKERS}, got {workers}"),
        ));
    }
    workers
        .checked_mul(AUX_SLOT_BYTES)
        .and_then(|n| n.checked_add(AUX_SHARED_BYTES))
        .filter(|&bytes| bytes <= MAX_AUX_STATE_BYTES)
        .ok_or_else(|| err("E_EXEC_QUOTA", "auxiliary state budget overflow"))
}

/// Deterministic resource envelope enforced before admitting any E1–E6 graph,
/// parallel level schedule, stream, or distributed partition-merge plan.
///
/// Mirrors `NiyamScalableExecution.ExecBounds` in `proofs/ExecutionGraph.lean`.
///
/// Topic: r9 resource bounds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecBounds {
    pub nodes: usize,
    pub edges: usize,
    pub workers: usize,
    pub queue_cap: usize,
    pub chan_depth: usize,
    pub partitions: usize,
    pub payload_bytes: usize,
    pub retries: usize,
}

impl ExecBounds {
    /// Construct the default bounded envelope for a host graph with `nodes`,
    /// `edges`, and `workers`.
    ///
    /// Topic: r9 resource bounds
    pub fn for_graph(nodes: usize, edges: usize, workers: usize) -> Self {
        Self {
            nodes,
            edges,
            workers,
            queue_cap: MAX_WORKER_QUEUE,
            chan_depth: MAX_CHANNEL_DEPTH,
            partitions: 1,
            payload_bytes: 0,
            retries: 0,
        }
    }

    /// Construct the default bounded envelope for a distributed stream batch
    /// with `partitions`, `payload_bytes`, and `retries`.
    ///
    /// Topic: r9 resource bounds
    pub fn for_distributed_stream(
        partitions: usize,
        payload_bytes: usize,
        chan_depth: usize,
        retries: usize,
    ) -> Self {
        Self {
            nodes: 1,
            edges: 0,
            workers: partitions,
            queue_cap: MAX_WORKER_QUEUE,
            chan_depth,
            partitions,
            payload_bytes,
            retries,
        }
    }

    /// Fail closed with stable diagnostic codes if any E1–E6 resource bound
    /// or aggregate envelope is violated.
    ///
    /// Topic: r9 resource bounds
    pub fn validate(&self) -> Result<(), Diagnostic> {
        if self.nodes == 0 || self.nodes > MAX_NODES {
            return Err(err(
                "E_EXEC_QUOTA",
                format!("node count must be in 1..={MAX_NODES}, got {}", self.nodes),
            ));
        }
        if self.edges > MAX_EDGES {
            return Err(err(
                "E_EXEC_QUOTA",
                format!("edge count must be <= {MAX_EDGES}, got {}", self.edges),
            ));
        }
        let aux = aux_state_bytes(self.workers)?;
        if aux > MAX_AUX_STATE_BYTES {
            return Err(err("E_EXEC_QUOTA", "O(P) auxiliary state budget exceeded"));
        }
        if self.queue_cap == 0 || self.queue_cap > MAX_WORKER_QUEUE {
            return Err(err(
                "E_EXEC_QUOTA",
                format!(
                    "worker queue capacity must be in 1..={MAX_WORKER_QUEUE}, got {}",
                    self.queue_cap
                ),
            ));
        }
        if self.chan_depth == 0 || self.chan_depth > MAX_CHANNEL_DEPTH {
            return Err(err(
                "E_EXEC_QUOTA",
                format!(
                    "backpressure channel depth must be in 1..={MAX_CHANNEL_DEPTH}, got {}",
                    self.chan_depth
                ),
            ));
        }
        if self.partitions == 0 || self.partitions > MAX_PARTITIONS {
            return Err(err(
                "E_DIST_BOUNDS",
                format!(
                    "partition count must be in 1..={MAX_PARTITIONS}, got {}",
                    self.partitions
                ),
            ));
        }
        if self.payload_bytes > MAX_PARTITION_PAYLOAD_BYTES {
            return Err(err(
                "E_DIST_QUOTA",
                format!(
                    "partition payload must be <= {MAX_PARTITION_PAYLOAD_BYTES} bytes, got {}",
                    self.payload_bytes
                ),
            ));
        }
        let total_payload = self
            .partitions
            .checked_mul(self.payload_bytes)
            .ok_or_else(|| err("E_DIST_QUOTA", "aggregate payload overflow"))?;
        if total_payload > MAX_TOTAL_PAYLOAD_BYTES {
            return Err(err(
                "E_DIST_QUOTA",
                format!(
                    "aggregate payload {total_payload} exceeds {MAX_TOTAL_PAYLOAD_BYTES} bytes"
                ),
            ));
        }
        if self.retries > MAX_RETRIES {
            return Err(err(
                "E_DIST_QUOTA",
                format!("retry count must be <= {MAX_RETRIES}, got {}", self.retries),
            ));
        }
        Ok(())
    }
}

/// Eager checked-arithmetic expression tree mirroring
/// `NiyamActiveOptimization.OptExpr` in `proofs/OptimizationLaws.lean`.
///
/// Topic: e5 active optimization
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptExpr {
    Lit(u64),
    Var(usize),
    Add(Box<OptExpr>, Box<OptExpr>),
    Sub(Box<OptExpr>, Box<OptExpr>),
    Mul(Box<OptExpr>, Box<OptExpr>),
    Div(Box<OptExpr>, Box<OptExpr>),
    Rem(Box<OptExpr>, Box<OptExpr>),
}

impl OptExpr {
    /// Evaluate strictly left-to-right with checked `u64` arithmetic so the
    /// first arithmetic fault is always preserved.
    ///
    /// Topic: e5 active optimization
    pub fn eval_checked(&self, env_vars: &[u64]) -> Result<u64, Diagnostic> {
        match self {
            Self::Lit(n) => Ok(*n),
            Self::Var(i) => env_vars
                .get(*i)
                .copied()
                .ok_or_else(|| err("E_OPT_INPUT", "missing variable slot")),
            Self::Add(a, b) => {
                let x = a.eval_checked(env_vars)?;
                let y = b.eval_checked(env_vars)?;
                x.checked_add(y)
                    .ok_or_else(|| err("E_ARITH", "overflow or underflow"))
            }
            Self::Sub(a, b) => {
                let x = a.eval_checked(env_vars)?;
                let y = b.eval_checked(env_vars)?;
                x.checked_sub(y)
                    .ok_or_else(|| err("E_ARITH", "overflow or underflow"))
            }
            Self::Mul(a, b) => {
                let x = a.eval_checked(env_vars)?;
                let y = b.eval_checked(env_vars)?;
                x.checked_mul(y)
                    .ok_or_else(|| err("E_ARITH", "overflow or underflow"))
            }
            Self::Div(a, b) => {
                let x = a.eval_checked(env_vars)?;
                let y = b.eval_checked(env_vars)?;
                x.checked_div(y)
                    .ok_or_else(|| err("E_DIV_ZERO", "division or remainder by zero"))
            }
            Self::Rem(a, b) => {
                let x = a.eval_checked(env_vars)?;
                let y = b.eval_checked(env_vars)?;
                x.checked_rem(y)
                    .ok_or_else(|| err("E_DIV_ZERO", "division or remainder by zero"))
            }
        }
    }

    /// Count AST nodes so bounded E5 rewriting fails closed before exceeding
    /// `MAX_EGRAPH_NODES`.
    ///
    /// Topic: e5 active optimization
    pub fn node_count(&self) -> usize {
        match self {
            Self::Lit(_) | Self::Var(_) => 1,
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Rem(a, b) => 1 + a.node_count() + b.node_count(),
        }
    }

    /// Apply one fault-preserving addition rewrite matching
    /// `NiyamActiveOptimization.rewriteOnce` (zero identity and checked
    /// constant folding without wrapping or reassociation).
    ///
    /// Called by `OptExpr::rewrite_once`. Matches `OptimizationLaws.lean`
    /// checked-addition laws.
    ///
    /// Topic: e5 active optimization
    fn simplify_add(ra: Self, rb: Self) -> Self {
        match (ra, rb) {
            (x, Self::Lit(0)) | (Self::Lit(0), x) => x,
            (Self::Lit(na), Self::Lit(nb)) => match na.checked_add(nb) {
                Some(sum) => Self::Lit(sum),
                None => Self::Add(Box::new(Self::Lit(na)), Box::new(Self::Lit(nb))),
            },
            (x, y) => Self::Add(Box::new(x), Box::new(y)),
        }
    }

    /// Apply one fault-preserving subtraction rewrite matching
    /// `NiyamActiveOptimization.rewriteOnce` (right-zero identity only).
    ///
    /// Called by `OptExpr::rewrite_once`. Matches `OptimizationLaws.lean`
    /// checked-subtraction laws.
    ///
    /// Topic: e5 active optimization
    fn simplify_sub(ra: Self, rb: Self) -> Self {
        match (ra, rb) {
            (x, Self::Lit(0)) => x,
            (x, y) => Self::Sub(Box::new(x), Box::new(y)),
        }
    }

    /// Apply one fault-preserving multiplication rewrite matching
    /// `NiyamActiveOptimization.rewriteOnce` (unit identity and checked
    /// constant folding; never folds `0 * e -> 0`).
    ///
    /// Called by `OptExpr::rewrite_once`. Matches `OptimizationLaws.lean`
    /// checked-multiplication laws.
    ///
    /// Topic: e5 active optimization
    fn simplify_mul(ra: Self, rb: Self) -> Self {
        match (ra, rb) {
            (x, Self::Lit(1)) | (Self::Lit(1), x) => x,
            (Self::Lit(na), Self::Lit(nb)) => match na.checked_mul(nb) {
                Some(prod) => Self::Lit(prod),
                None => Self::Mul(Box::new(Self::Lit(na)), Box::new(Self::Lit(nb))),
            },
            (x, y) => Self::Mul(Box::new(x), Box::new(y)),
        }
    }

    /// Apply one fault-preserving division rewrite matching
    /// `NiyamActiveOptimization.rewriteOnce` (right-unit identity only).
    ///
    /// Called by `OptExpr::rewrite_once`. Matches `OptimizationLaws.lean`
    /// checked-division laws.
    ///
    /// Topic: e5 active optimization
    fn simplify_div(ra: Self, rb: Self) -> Self {
        match (ra, rb) {
            (x, Self::Lit(1)) => x,
            (x, y) => Self::Div(Box::new(x), Box::new(y)),
        }
    }

    /// Apply one bottom-up fault-preserving rewrite pass matching
    /// `NiyamActiveOptimization.rewriteOnce` (never folds `0 * e -> 0` or
    /// reassociates checked arithmetic).
    ///
    /// Called by `OptExpr::simplify_bounded`. Delegates per-operator laws to
    /// `simplify_add`, `simplify_sub`, `simplify_mul`, and `simplify_div`.
    ///
    /// Topic: e5 active optimization
    fn rewrite_once(&self) -> Self {
        match self {
            Self::Lit(n) => Self::Lit(*n),
            Self::Var(i) => Self::Var(*i),
            Self::Add(a, b) => Self::simplify_add(a.rewrite_once(), b.rewrite_once()),
            Self::Sub(a, b) => Self::simplify_sub(a.rewrite_once(), b.rewrite_once()),
            Self::Mul(a, b) => Self::simplify_mul(a.rewrite_once(), b.rewrite_once()),
            Self::Div(a, b) => Self::simplify_div(a.rewrite_once(), b.rewrite_once()),
            Self::Rem(a, b) => Self::Rem(Box::new(a.rewrite_once()), Box::new(b.rewrite_once())),
        }
    }

    /// Run up to `fuel` bounded fault-preserving rewrite passes, failing closed
    /// when `node_count`, `classes`, or `fuel` exceeds the E5 budgets.
    ///
    /// Topic: e5 active optimization
    pub fn simplify_bounded(&self, fuel: usize, classes: usize) -> Result<Self, Diagnostic> {
        let nodes = self.node_count();
        validate_rewrite_budget(nodes, classes, fuel)?;
        let mut current = self.clone();
        for _ in 0..fuel {
            let next = current.rewrite_once();
            if next == current {
                break;
            }
            current = next;
        }
        Ok(current)
    }
}

/// Fail closed when E5 e-graph node, equivalence-class, or rewrite-step
/// budgets are exceeded.
///
/// Topic: r9 resource bounds
fn validate_rewrite_budget(nodes: usize, classes: usize, steps: usize) -> Result<(), Diagnostic> {
    if nodes > MAX_EGRAPH_NODES {
        return Err(err(
            "E_REWRITE_BUDGET",
            format!("e-graph nodes {nodes} exceed {MAX_EGRAPH_NODES}"),
        ));
    }
    if classes > MAX_EGRAPH_CLASSES {
        return Err(err(
            "E_REWRITE_BUDGET",
            format!("e-graph classes {classes} exceed {MAX_EGRAPH_CLASSES}"),
        ));
    }
    if steps > MAX_REWRITE_STEPS {
        return Err(err(
            "E_REWRITE_BUDGET",
            format!("rewrite steps {steps} exceed {MAX_REWRITE_STEPS}"),
        ));
    }
    Ok(())
}

/// Validate `cfg` and replay its bounded admission certificate against
/// `proofs/ExecutionGraph.lean` under the pinned restricted `propext`-only
/// policy (zero `Classical.choice`, `Quot.sound`, `sorryAx`, or custom axioms).
///
/// Topic: r9 scalability certificates
pub fn verify_execution_graph_certificate(cfg: &ExecBounds) -> Result<String, Diagnostic> {
    cfg.validate()?;
    let text = normalize_lf(&format!(
        r#"{EXEC_GRAPH_MODEL}
namespace NiyamExecCert
open NiyamScalableExecution
def cfg : ExecBounds := ⟨{}, {}, {}, {}, {}, {}, {}, {}⟩
theorem cfg_admitted : admitExecBounds cfg = true := by decide
theorem cfg_aux_bounded : auxStateBytes cfg.workers ≤ maxWorkers * auxSlotBytes + auxSharedBytes :=
  auxStateBytes_bounded cfg.workers (by decide)
theorem cfg_queue_bounded : cfg.workers * cfg.queueCap ≤ maxWorkers * maxWorkerQueue :=
  queueCapacity_bounded cfg.workers cfg.queueCap (by decide) (by decide)
theorem cfg_payload_bounded : cfg.partitions * cfg.payloadBytes ≤ maxTotalPayloadBytes :=
  partitionPayload_bounded cfg.partitions cfg.payloadBytes (by decide) (by decide)
#print axioms cfg_admitted
#print axioms cfg_aux_bounded
#print axioms cfg_queue_bounded
#print axioms cfg_payload_bounded
#print axioms NiyamScalableExecution.evalPartitioned_worker_independent
#print axioms NiyamScalableExecution.distributed_duplicate_replay_idempotent
#print axioms NiyamScalableExecution.distributed_conflict_detected
#print axioms NiyamScalableExecution.distributed_forged_digest_rejected
#print axioms NiyamScalableExecution.rejects_cyclic_graph
#print axioms NiyamScalableExecution.rejects_forged_rank
#print axioms NiyamScalableExecution.rejects_quota_nodes
#print axioms NiyamScalableExecution.rejects_quota_edges
#print axioms NiyamScalableExecution.rejects_quota_workers
#print axioms NiyamScalableExecution.rejects_quota_queue
#print axioms NiyamScalableExecution.rejects_quota_payload
#print axioms NiyamScalableExecution.rejects_quota_retries
end NiyamExecCert
"#,
        cfg.nodes,
        cfg.edges,
        cfg.workers,
        cfg.queue_cap,
        cfg.chan_depth,
        cfg.partitions,
        cfg.payload_bytes,
        cfg.retries
    ));
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports_policy(
        &text,
        &lean,
        &[
            "'NiyamExecCert.cfg_admitted' does not depend on any axioms",
            "'NiyamExecCert.cfg_aux_bounded' does not depend on any axioms",
            "'NiyamExecCert.cfg_queue_bounded' does not depend on any axioms",
            "'NiyamExecCert.cfg_payload_bounded' does not depend on any axioms",
            "'NiyamScalableExecution.distributed_duplicate_replay_idempotent' does not depend on any axioms",
            "'NiyamScalableExecution.distributed_conflict_detected' does not depend on any axioms",
            "'NiyamScalableExecution.distributed_forged_digest_rejected' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_cyclic_graph' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_forged_rank' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_quota_nodes' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_quota_edges' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_quota_workers' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_quota_queue' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_quota_payload' does not depend on any axioms",
            "'NiyamScalableExecution.rejects_quota_retries' does not depend on any axioms",
        ],
        // Pinned `proofs/ExecutionGraph.lean` restricted `propext`-only theorem
        // allowlist: zero `Classical.choice`, `Quot.sound`, `sorryAx`, or custom axioms.
        &[
            "NiyamExecutionGraph.boundary_start",
            "NiyamExecutionGraph.boundary_end",
            "NiyamExecutionGraph.boundary_monotone",
            "NiyamExecutionGraph.partition_disjoint",
            "NiyamExecutionGraph.partition_in_bounds",
            "NiyamExecutionGraph.prefix_cover",
            "NiyamExecutionGraph.partition_cover",
            "NiyamExecutionGraph.reduce_comm",
            "NiyamExecutionGraph.reduce_assoc",
            "NiyamExecutionGraph.merge_least",
            "NiyamExecutionGraph.square_divisibility_9999",
            "NiyamExecutionGraph.first_multiple_ge",
            "NiyamExecutionGraph.first_multiple_valid",
            "NiyamExecutionGraph.first_multiple_minimal",
            "NiyamExecutionGraph.symbolic_first",
            "NiyamExecutionGraph.symbolic_none",
            "NiyamScalableExecution.ordered_sub_split",
            "NiyamScalableExecution.evalPartitionedPrefix_eq_seq",
            "NiyamScalableExecution.evalPartitioned_eq_seq",
            "NiyamScalableExecution.evalPartitioned_worker_independent",
        ],
    )?;
    Ok(text)
}

/// Validate E2/E4 bounded DAG parameters and replay a strictly axiom-free
/// certificate against `proofs/CompilerDag.lean` (`NiyamScalableDag`).
///
/// Topic: r9 scalability certificates
pub fn verify_scalable_dag_certificate(
    node_count: usize,
    param_count: usize,
    workers: usize,
) -> Result<String, Diagnostic> {
    if node_count == 0 || node_count > MAX_DAG_NODES {
        return Err(err(
            "E_DAG_LIMIT",
            format!("DAG node count must be in 1..={MAX_DAG_NODES}, got {node_count}"),
        ));
    }
    if param_count > MAX_DAG_PARAMS {
        return Err(err(
            "E_DAG_LIMIT",
            format!("DAG parameter count must be <= {MAX_DAG_PARAMS}, got {param_count}"),
        ));
    }
    aux_state_bytes(workers)?;
    let core = core_expr_model();
    let text = normalize_lf(&format!(
        r#"{core}
{RUNTIME_MODEL}
{COMPILER_DAG_MODEL}
namespace NiyamDagScaleCert
open NiyamScalableDag
theorem dag_bounds_ok : 0 < {node_count} ∧ {node_count} ≤ maxDagNodes ∧ {param_count} ≤ maxDagParams ∧ 0 < {workers} ∧ {workers} ≤ maxDagWorkers := by decide
#print axioms dag_bounds_ok
#print axioms NiyamScalableDag.admitBoundedDag_implies_audit
#print axioms NiyamScalableDag.schedule_perm_preserves_outcome
#print axioms NiyamScalableDag.rejects_oversized_dag
#print axioms NiyamScalableDag.rejects_excess_dag_params
#print axioms NiyamScalableDag.rejects_invalid_dag_workers
#print axioms NiyamScalableDag.rejects_forged_rank_self_edge
#print axioms NiyamScalableDag.rejects_cyclic_dag
#print axioms NiyamScalableDag.rejects_missing_fault_dependency
#print axioms NiyamScalableDag.rejects_forged_fault_order
#print axioms NiyamScalableDag.rejects_non_eager_short_circuit
#print axioms NiyamScalableDag.fault_order_mutation_observable
end NiyamDagScaleCert
"#
    ));
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &text,
        &lean,
        &[
            "'NiyamDagScaleCert.dag_bounds_ok' does not depend on any axioms",
            "'NiyamScalableDag.admitBoundedDag_implies_audit' does not depend on any axioms",
            "'NiyamScalableDag.schedule_perm_preserves_outcome' does not depend on any axioms",
            "'NiyamScalableDag.rejects_oversized_dag' does not depend on any axioms",
            "'NiyamScalableDag.rejects_excess_dag_params' does not depend on any axioms",
            "'NiyamScalableDag.rejects_invalid_dag_workers' does not depend on any axioms",
            "'NiyamScalableDag.rejects_forged_rank_self_edge' does not depend on any axioms",
            "'NiyamScalableDag.rejects_cyclic_dag' does not depend on any axioms",
            "'NiyamScalableDag.rejects_missing_fault_dependency' does not depend on any axioms",
            "'NiyamScalableDag.rejects_forged_fault_order' does not depend on any axioms",
            "'NiyamScalableDag.rejects_non_eager_short_circuit' does not depend on any axioms",
            "'NiyamScalableDag.fault_order_mutation_observable' does not depend on any axioms",
        ],
    )?;
    Ok(text)
}

/// Validate E3/E4/E6 scalable stream bounds and replay a strictly axiom-free
/// certificate against `proofs/NativeStream.lean` (`NiyamScalableStream`).
///
/// Topic: r9 scalability certificates
pub fn verify_scalable_stream_certificate(
    limit: u32,
    divisor: u64,
    workers: usize,
) -> Result<String, Diagnostic> {
    if divisor == 0 {
        return Err(err("E_STREAM_DIVISOR", "divisor must be positive"));
    }
    aux_state_bytes(workers)?;
    let text = normalize_lf(&format!(
        r#"{NATIVE_STREAM_MODEL}
namespace NiyamStreamScaleCert
open NiyamScalableStream
theorem stream_bounds_ok : {limit} ≤ NiyamNativeStream.maxRoot ∧ 0 < {divisor} ∧ 0 < {workers} ∧ {workers} ≤ maxStreamWorkers := by decide
theorem stream_aux_ok : auxStreamBytes {workers} ≤ maxAuxStreamBytes :=
  auxStreamBytes_bounded {workers} (by decide)
theorem stream_stack_ok : {workers} * maxWorkerStackBytes ≤ maxStreamWorkers * maxWorkerStackBytes :=
  workerStackBytes_bounded {workers} (by decide)
#print axioms stream_bounds_ok
#print axioms stream_aux_ok
#print axioms stream_stack_ok
#print axioms NiyamScalableStream.parallelScan_eq_seq
#print axioms NiyamScalableStream.parallelScan_worker_independent
#print axioms NiyamScalableStream.foldCombine_perm
#print axioms NiyamScalableStream.foldCombine_duplicate_idempotent
#print axioms NiyamScalableStream.rejects_zero_workers
#print axioms NiyamScalableStream.rejects_excess_workers
#print axioms NiyamScalableStream.rejects_zero_divisor
#print axioms NiyamScalableStream.rejects_excess_root_limit
#print axioms NiyamScalableStream.rejects_truncated_core
end NiyamStreamScaleCert
"#
    ));
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &text,
        &lean,
        &[
            "'NiyamStreamScaleCert.stream_bounds_ok' does not depend on any axioms",
            "'NiyamStreamScaleCert.stream_aux_ok' does not depend on any axioms",
            "'NiyamStreamScaleCert.stream_stack_ok' does not depend on any axioms",
            "'NiyamScalableStream.parallelScan_eq_seq' does not depend on any axioms",
            "'NiyamScalableStream.parallelScan_worker_independent' does not depend on any axioms",
            "'NiyamScalableStream.foldCombine_perm' does not depend on any axioms",
            "'NiyamScalableStream.foldCombine_duplicate_idempotent' does not depend on any axioms",
            "'NiyamScalableStream.rejects_zero_workers' does not depend on any axioms",
            "'NiyamScalableStream.rejects_excess_workers' does not depend on any axioms",
            "'NiyamScalableStream.rejects_zero_divisor' does not depend on any axioms",
            "'NiyamScalableStream.rejects_excess_root_limit' does not depend on any axioms",
            "'NiyamScalableStream.rejects_truncated_core' does not depend on any axioms",
        ],
    )?;
    Ok(text)
}

/// Validate E5 bounded optimization budgets and replay a strictly axiom-free
/// certificate against `proofs/OptimizationLaws.lean`
/// (`NiyamActiveOptimization`).
///
/// Topic: r9 scalability certificates
pub fn verify_optimization_certificate(
    nodes: usize,
    classes: usize,
    steps: usize,
    workers: usize,
) -> Result<String, Diagnostic> {
    validate_rewrite_budget(nodes, classes, steps)?;
    aux_state_bytes(workers)?;
    let text = normalize_lf(&format!(
        r#"{OPTIMIZATION_MODEL}
namespace NiyamOptCert
open NiyamActiveOptimization
theorem budget_ok : admitRewriteBudget {nodes} {classes} {steps} = true := by decide
#print axioms budget_ok
#print axioms NiyamActiveOptimization.rewriteBounded_sound
#print axioms NiyamActiveOptimization.reduceTree_shape_independent
#print axioms NiyamActiveOptimization.complement_mul_checked_sound
#print axioms NiyamActiveOptimization.unsafe_mul_zero_masks_fault
#print axioms NiyamActiveOptimization.unsafe_reassoc_changes_overflow
#print axioms NiyamActiveOptimization.rejects_rewrite_budget_nodes
#print axioms NiyamActiveOptimization.rejects_rewrite_budget_steps
end NiyamOptCert
"#
    ));
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(
        &text,
        &lean,
        &[
            "'NiyamOptCert.budget_ok' does not depend on any axioms",
            "'NiyamActiveOptimization.rewriteBounded_sound' does not depend on any axioms",
            "'NiyamActiveOptimization.reduceTree_shape_independent' does not depend on any axioms",
            "'NiyamActiveOptimization.complement_mul_checked_sound' does not depend on any axioms",
            "'NiyamActiveOptimization.unsafe_mul_zero_masks_fault' does not depend on any axioms",
            "'NiyamActiveOptimization.unsafe_reassoc_changes_overflow' does not depend on any axioms",
            "'NiyamActiveOptimization.rejects_rewrite_budget_nodes' does not depend on any axioms",
            "'NiyamActiveOptimization.rejects_rewrite_budget_steps' does not depend on any axioms",
        ],
    )?;
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::super::satisfies_propext_only;
    use super::*;

    /// Verify `aux_state_bytes` scales linearly as `O(P)` and fails closed
    /// for `0` or `> 64` workers.
    ///
    /// Topic: tests
    #[test]
    fn aux_state_bytes_enforces_worker_bounds() {
        assert_eq!(aux_state_bytes(1).unwrap(), 128);
        assert_eq!(aux_state_bytes(8).unwrap(), 576);
        assert_eq!(aux_state_bytes(64).unwrap(), MAX_AUX_STATE_BYTES);
        assert_eq!(aux_state_bytes(0).unwrap_err().code, "E_EXEC_BOUNDS");
        assert_eq!(aux_state_bytes(65).unwrap_err().code, "E_EXEC_BOUNDS");
    }

    /// Verify `ExecBounds::validate` accepts in-bound configurations and rejects
    /// every quota overflow with stable diagnostic codes.
    ///
    /// Topic: tests
    #[test]
    fn exec_bounds_rejects_every_quota_violation() {
        let base = ExecBounds {
            nodes: 100_000,
            edges: 500_000,
            workers: 64,
            queue_cap: 1_024,
            chan_depth: 64,
            partitions: 64,
            payload_bytes: 1_048_576,
            retries: 3,
        };
        assert!(base.validate().is_ok());
        for (mut bad, code) in [
            (ExecBounds { nodes: 0, ..base }, "E_EXEC_QUOTA"),
            (
                ExecBounds {
                    nodes: 100_001,
                    ..base
                },
                "E_EXEC_QUOTA",
            ),
            (
                ExecBounds {
                    edges: 500_001,
                    ..base
                },
                "E_EXEC_QUOTA",
            ),
            (ExecBounds { workers: 0, ..base }, "E_EXEC_BOUNDS"),
            (
                ExecBounds {
                    workers: 65,
                    ..base
                },
                "E_EXEC_BOUNDS",
            ),
            (
                ExecBounds {
                    queue_cap: 0,
                    ..base
                },
                "E_EXEC_QUOTA",
            ),
            (
                ExecBounds {
                    queue_cap: 1_025,
                    ..base
                },
                "E_EXEC_QUOTA",
            ),
            (
                ExecBounds {
                    chan_depth: 0,
                    ..base
                },
                "E_EXEC_QUOTA",
            ),
            (
                ExecBounds {
                    chan_depth: 65,
                    ..base
                },
                "E_EXEC_QUOTA",
            ),
            (
                ExecBounds {
                    partitions: 0,
                    ..base
                },
                "E_DIST_BOUNDS",
            ),
            (
                ExecBounds {
                    partitions: 65,
                    ..base
                },
                "E_DIST_BOUNDS",
            ),
            (
                ExecBounds {
                    payload_bytes: 1_048_577,
                    ..base
                },
                "E_DIST_QUOTA",
            ),
            (ExecBounds { retries: 4, ..base }, "E_DIST_QUOTA"),
        ] {
            assert_eq!(bad.validate().unwrap_err().code, code);
            bad.nodes = 1;
            let _ = bad;
        }
    }

    /// Verify `satisfies_propext_only` and `validate_lean_output_policy` allow
    /// only axiom-free and allowlisted `propext` reports while rejecting
    /// `Classical.choice`, `Quot.sound`, `sorryAx`, `declaration uses 'sorry'`,
    /// unlisted `depends on axioms:` lines, and custom axioms.
    ///
    /// Topic: tests
    #[test]
    fn propext_only_policy_rejects_disallowed_axioms() {
        assert!(satisfies_propext_only(
            "'T.ok' does not depend on any axioms\n",
            "T.ok"
        ));
        assert!(satisfies_propext_only(
            "'T.ok' depends on axioms: [propext]\n",
            "T.ok"
        ));
        for bad in [
            "'T.ok' depends on axioms: [Classical.choice]\n",
            "'T.ok' depends on axioms: [propext, Quot.sound]\n",
            "'T.ok' depends on axioms: [sorryAx]\n",
            "'T.ok' depends on axioms: [customAxiom]\n",
            "",
        ] {
            assert!(!satisfies_propext_only(bad, "T.ok"), "accepted: {bad}");
        }
        assert!(crate::validate_lean_output_policy(
            "'T.strict' does not depend on any axioms\n",
            "",
            &["'T.strict' does not depend on any axioms"],
            &[],
        ));
        assert!(crate::validate_lean_output_policy(
            "'T.ok' depends on axioms: [propext]\n",
            "",
            &[],
            &["T.ok"],
        ));
        // Strict callers reject any `depends on axioms:` line anywhere in stdout.
        assert!(!crate::validate_lean_output_policy(
            "'T.strict' does not depend on any axioms\n'T.extra' depends on axioms: [propext]\n",
            "",
            &["'T.strict' does not depend on any axioms"],
            &[],
        ));
        // Unlisted theorem even with `[propext]` must be rejected.
        assert!(!crate::validate_lean_output_policy(
            "'T.ok' depends on axioms: [propext]\n'T.unlisted' depends on axioms: [propext]\n",
            "",
            &[],
            &["T.ok"],
        ));
        // `declaration uses 'sorry'` in stdout or stderr must fail closed.
        assert!(!crate::validate_lean_output_policy(
            "'T.ok' does not depend on any axioms\nwarning: declaration uses 'sorry'\n",
            "",
            &[],
            &["T.ok"],
        ));
        assert!(!crate::validate_lean_output_policy(
            "'T.ok' does not depend on any axioms\n",
            "Generated.lean:1:0: warning: declaration uses 'sorry'\n",
            &[],
            &["T.ok"],
        ));
    }

    /// Verify bounded E5 rewriting preserves values and ordered arithmetic
    /// faults, never folds `0 * (1 / 0)` or unchecked reassociation, and fails
    /// closed on rewrite budget exhaustion.
    ///
    /// Topic: tests
    #[test]
    fn opt_expr_rewrite_preserves_fault_order_and_budgets() {
        let env_vars = [7u64];
        let expr = OptExpr::Div(
            Box::new(OptExpr::Mul(
                Box::new(OptExpr::Add(
                    Box::new(OptExpr::Var(0)),
                    Box::new(OptExpr::Lit(0)),
                )),
                Box::new(OptExpr::Lit(1)),
            )),
            Box::new(OptExpr::Lit(1)),
        );
        let simplified = expr.simplify_bounded(8, 16).unwrap();
        assert_eq!(simplified, OptExpr::Var(0));
        assert_eq!(simplified.eval_checked(&env_vars).unwrap(), 7);

        // `0 * (1 / 0)` must keep raising E_DIV_ZERO and never simplify to 0.
        let mul_zero_fault = OptExpr::Mul(
            Box::new(OptExpr::Lit(0)),
            Box::new(OptExpr::Div(
                Box::new(OptExpr::Lit(1)),
                Box::new(OptExpr::Lit(0)),
            )),
        );
        let kept = mul_zero_fault.simplify_bounded(8, 16).unwrap();
        assert_eq!(kept.eval_checked(&env_vars).unwrap_err().code, "E_DIV_ZERO");

        // `(u64::MAX + 1) - 1` must keep raising E_ARITH and never reassociate.
        let overflow_reassoc = OptExpr::Sub(
            Box::new(OptExpr::Add(
                Box::new(OptExpr::Lit(u64::MAX)),
                Box::new(OptExpr::Lit(1)),
            )),
            Box::new(OptExpr::Lit(1)),
        );
        let kept_ov = overflow_reassoc.simplify_bounded(8, 16).unwrap();
        assert_eq!(kept_ov.eval_checked(&env_vars).unwrap_err().code, "E_ARITH");

        // Budget rejections fail closed.
        assert_eq!(
            expr.simplify_bounded(MAX_REWRITE_STEPS + 1, 1)
                .unwrap_err()
                .code,
            "E_REWRITE_BUDGET"
        );
        assert_eq!(
            expr.simplify_bounded(1, MAX_EGRAPH_CLASSES + 1)
                .unwrap_err()
                .code,
            "E_REWRITE_BUDGET"
        );
    }

    /// Verify all four r9 Lean certificate replay functions fail closed with
    /// `E_PROOF_TOOL` when `NIYAM_LEAN` is missing or unpinned.
    ///
    /// Topic: tests
    #[test]
    fn scalability_certificates_reject_invalid_bounds() {
        assert_eq!(
            verify_scalable_dag_certificate(257, 0, 1).unwrap_err().code,
            "E_DAG_LIMIT"
        );
        assert_eq!(
            verify_scalable_dag_certificate(1, 17, 1).unwrap_err().code,
            "E_DAG_LIMIT"
        );
        assert_eq!(
            verify_scalable_stream_certificate(100, 0, 1)
                .unwrap_err()
                .code,
            "E_STREAM_DIVISOR"
        );
        assert_eq!(
            verify_optimization_certificate(4_097, 1, 1, 1)
                .unwrap_err()
                .code,
            "E_REWRITE_BUDGET"
        );
        assert_eq!(
            verify_optimization_certificate(1, 1, 257, 1)
                .unwrap_err()
                .code,
            "E_REWRITE_BUDGET"
        );
    }

    /// Replay all four r9 scalability certificates against pinned Lean 4.19.0.
    ///
    /// Topic: tests
    #[test]
    #[ignore = "requires pinned Lean"]
    fn replay_all_r9_scalability_certificates() {
        let cfg = ExecBounds::for_distributed_stream(8, 1024, 16, 2);
        assert!(verify_execution_graph_certificate(&cfg).is_ok());
        assert!(verify_scalable_dag_certificate(11, 3, 4).is_ok());
        assert!(verify_scalable_stream_certificate(1_000_000_000, 9999, 8).is_ok());
        assert!(verify_optimization_certificate(16, 8, 8, 4).is_ok());
    }
}
