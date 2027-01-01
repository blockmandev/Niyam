//! Source-bound typed scalar DAG with independent forward auditing and ordered arithmetic faults (E2/E4).

use crate::common::{MAX_SCALAR_DAG_NODES, MAX_WORKERS, WORKER_STACK_BYTES};
use std::thread;

/// Explicit checked arithmetic and typing fault categories matching `Core.lean`.
/// Callers: `scalar_dag`, `opt`, `parity`, `tests`.
/// Related: `proofs/CompilerDag.lean`, `proofs/OptimizationLaws.lean`.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DagFault {
    Overflow,
    Underflow,
    DivZero,
    TypeError,
}

/// Scalar value domain for typed E2/E4 DAG nodes.
/// Callers: `eval_scalar_node`, `eval_scalar_dag_oracle`, `eval_scalar_dag_parallel`.
/// Related: `DagTy`, `ScalarDagNode`.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DagVal {
    U64(u64),
    Bool(bool),
}

/// Scalar DAG value type tag for independent forward auditing.
/// Callers: `check_dag_node_type`, `audit_scalar_dag`, `parity`, `tests`.
/// Related: `DagVal`, `ScalarDagNode`.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DagTy {
    U64,
    Bool,
}

/// Supported eager scalar DAG operations (short-circuit `&&`/`||` excluded by design).
/// Callers: `dag_op_is_fallible`, `dag_op_refs`, `audit_scalar_dag`, `eval_scalar_node`.
/// Related: `COMPILER_DAG.md`, `proofs/CompilerDag.lean`.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DagOp {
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

/// One immutable SSA scalar DAG node carrying explicit data operands and optional fault predecessor.
/// Mirrors `NiyamCompilerDag.Node` in `proofs/CompilerDag.lean`.
/// Callers: `ScalarDag`, `audit_scalar_dag`, `eval_scalar_dag_oracle`, `eval_scalar_dag_parallel`.
/// Related: `proofs/CompilerDag.lean`.
// Topic: r9 dag engine
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ScalarDagNode {
    pub(crate) op: DagOp,
    pub(crate) ty: DagTy,
    pub(crate) fault_pred: Option<usize>,
}

/// Bounded source-derived typed scalar DAG with designated output node index.
/// Callers: `audit_scalar_dag`, `eval_scalar_dag_oracle`, `eval_scalar_dag_parallel`, `parity`, `tests`.
/// Related: `ScalarDagNode`.
// Topic: r9 dag engine
#[derive(Debug, Clone)]
pub(crate) struct ScalarDag {
    pub(crate) nodes: Vec<ScalarDagNode>,
    pub(crate) output: usize,
}

/// Returns whether a scalar DAG operation can raise a checked arithmetic fault.
/// Mirrors `NiyamCompilerDag.isFault`.
/// Callers: `check_dag_fault_link`.
/// Related: `proofs/CompilerDag.lean`.
// Topic: r9 dag engine
pub(crate) fn dag_op_is_fallible(op: DagOp) -> bool {
    matches!(
        op,
        DagOp::Add(_, _)
            | DagOp::Sub(_, _)
            | DagOp::Mul(_, _)
            | DagOp::Div(_, _)
            | DagOp::Rem(_, _)
    )
}

/// Returns the data operand indices referenced by `op`.
/// Mirrors `NiyamCompilerDag.refs`.
/// Callers: `check_dag_node_ranks`, `compute_scalar_dag_levels`.
/// Related: `proofs/CompilerDag.lean`.
// Topic: r9 dag engine
pub(crate) fn dag_op_refs(op: DagOp) -> Vec<usize> {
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

/// Verifies that all data and fault predecessor indices of `node` are strictly earlier than `rank`.
/// Prevents cycles and self-edges during independent forward DAG auditing.
/// Callers: `audit_scalar_dag`.
/// Related: `dag_op_refs`.
// Topic: r9 dag engine
fn check_dag_node_ranks(rank: usize, node: &ScalarDagNode) -> Result<(), &'static str> {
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
    Ok(())
}

/// Ensures two operand nodes both have declared type `DagTy::U64`.
/// Helper reducing branching inside `check_dag_node_type`.
/// Callers: `check_dag_node_type`.
/// Related: `DagTy`.
// Topic: r9 dag engine
fn require_u64_operands(
    nodes: &[ScalarDagNode],
    a: usize,
    b: usize,
    err: &'static str,
) -> Result<(), &'static str> {
    if nodes[a].ty != DagTy::U64 || nodes[b].ty != DagTy::U64 {
        return Err(err);
    }
    Ok(())
}

/// Checks operand types and declared output type for a single audited scalar DAG node.
/// Callers: `audit_scalar_dag`.
/// Related: `require_u64_operands`.
// Topic: r9 dag engine
fn check_dag_node_type(nodes: &[ScalarDagNode], node: &ScalarDagNode) -> Result<(), &'static str> {
    let expected_ty = match node.op {
        DagOp::ConstU64(_) => DagTy::U64,
        DagOp::ConstBool(_) => DagTy::Bool,
        DagOp::NotBool(a) => {
            if nodes[a].ty != DagTy::Bool {
                return Err("E_DAG_AUDIT: not expects Bool");
            }
            DagTy::Bool
        }
        DagOp::Add(a, b)
        | DagOp::Sub(a, b)
        | DagOp::Mul(a, b)
        | DagOp::Div(a, b)
        | DagOp::Rem(a, b) => {
            require_u64_operands(nodes, a, b, "E_DAG_AUDIT: arithmetic expects U64 operands")?;
            DagTy::U64
        }
        DagOp::EqU64(a, b) | DagOp::LtU64(a, b) => {
            require_u64_operands(nodes, a, b, "E_DAG_AUDIT: comparison expects U64 operands")?;
            DagTy::Bool
        }
    };
    if node.ty != expected_ty {
        return Err("E_DAG_AUDIT: declared node type mismatch");
    }
    Ok(())
}

/// Checks and advances the ordered fault-chain predecessor link for one scalar DAG node.
/// Callers: `audit_scalar_dag`.
/// Related: `dag_op_is_fallible`.
// Topic: r9 dag engine
fn check_dag_fault_link(
    node: &ScalarDagNode,
    rank: usize,
    last_fault: &mut Option<usize>,
) -> Result<(), &'static str> {
    let fallible = dag_op_is_fallible(node.op);
    let expected_fault = if fallible { *last_fault } else { None };
    if node.fault_pred != expected_fault {
        return Err("E_DAG_AUDIT: ordered fault chain mismatch");
    }
    if fallible {
        *last_fault = Some(rank);
    }
    Ok(())
}

/// Independent forward audit mirroring `NiyamCompilerDag.audit`: rejects empty/oversized graphs,
/// self-edges, forward/cyclic edges, type mismatches, and missing or forged ordered fault edges.
/// Callers: `eval_scalar_dag_oracle`, `eval_scalar_dag_parallel`, `parity`, `tests`.
/// Related: `check_dag_node_ranks`, `check_dag_node_type`, `check_dag_fault_link`.
// Topic: r9 dag engine
pub(crate) fn audit_scalar_dag(dag: &ScalarDag) -> Result<(), &'static str> {
    if dag.nodes.is_empty() || dag.nodes.len() > MAX_SCALAR_DAG_NODES {
        return Err("E_DAG_AUDIT: node count out of bounds 1..=256");
    }
    if dag.output >= dag.nodes.len() {
        return Err("E_DAG_AUDIT: output index out of bounds");
    }
    let mut last_fault: Option<usize> = None;
    for (rank, node) in dag.nodes.iter().enumerate() {
        check_dag_node_ranks(rank, node)?;
        check_dag_node_type(&dag.nodes, node)?;
        check_dag_fault_link(node, rank, &mut last_fault)?;
    }
    Ok(())
}

/// Reads an immutable `U64` slot from `values`, failing closed with `DagFault::TypeError`.
/// Callers: `read_u64_pair`.
/// Related: `read_bool_slot`.
// Topic: r9 dag engine
fn read_u64_slot(values: &[Option<DagVal>], idx: usize) -> Result<u64, DagFault> {
    match values.get(idx).copied().flatten() {
        Some(DagVal::U64(v)) => Ok(v),
        _ => Err(DagFault::TypeError),
    }
}

/// Reads two immutable `U64` operand slots for binary arithmetic or comparison nodes.
/// Callers: `eval_scalar_add_sub_mul`, `eval_scalar_div_rem`, `eval_scalar_cmp`.
/// Related: `read_u64_slot`.
// Topic: r9 dag engine
fn read_u64_pair(values: &[Option<DagVal>], a: usize, b: usize) -> Result<(u64, u64), DagFault> {
    Ok((read_u64_slot(values, a)?, read_u64_slot(values, b)?))
}

/// Reads an immutable `Bool` slot from `values`, failing closed with `DagFault::TypeError`.
/// Callers: `eval_scalar_node`.
/// Related: `read_u64_slot`.
// Topic: r9 dag engine
fn read_bool_slot(values: &[Option<DagVal>], idx: usize) -> Result<bool, DagFault> {
    match values.get(idx).copied().flatten() {
        Some(DagVal::Bool(b)) => Ok(b),
        _ => Err(DagFault::TypeError),
    }
}

/// Evaluates checked U64 addition, subtraction, or multiplication for a scalar DAG node.
/// Callers: `eval_scalar_node`.
/// Related: `eval_scalar_div_rem`, `read_u64_pair`.
// Topic: r9 dag engine
fn eval_scalar_add_sub_mul(op: DagOp, values: &[Option<DagVal>]) -> Result<DagVal, DagFault> {
    match op {
        DagOp::Add(a, b) => {
            let (lhs, rhs) = read_u64_pair(values, a, b)?;
            lhs.checked_add(rhs)
                .map(DagVal::U64)
                .ok_or(DagFault::Overflow)
        }
        DagOp::Sub(a, b) => {
            let (lhs, rhs) = read_u64_pair(values, a, b)?;
            lhs.checked_sub(rhs)
                .map(DagVal::U64)
                .ok_or(DagFault::Underflow)
        }
        DagOp::Mul(a, b) => {
            let (lhs, rhs) = read_u64_pair(values, a, b)?;
            lhs.checked_mul(rhs)
                .map(DagVal::U64)
                .ok_or(DagFault::Overflow)
        }
        _ => Err(DagFault::TypeError),
    }
}

/// Evaluates checked U64 division or remainder with explicit `DagFault::DivZero` on zero divisor.
/// Callers: `eval_scalar_node`.
/// Related: `eval_scalar_add_sub_mul`, `read_u64_pair`.
// Topic: r9 dag engine
fn eval_scalar_div_rem(op: DagOp, values: &[Option<DagVal>]) -> Result<DagVal, DagFault> {
    match op {
        DagOp::Div(a, b) => {
            let (lhs, rhs) = read_u64_pair(values, a, b)?;
            if rhs == 0 {
                Err(DagFault::DivZero)
            } else {
                Ok(DagVal::U64(lhs / rhs))
            }
        }
        DagOp::Rem(a, b) => {
            let (lhs, rhs) = read_u64_pair(values, a, b)?;
            if rhs == 0 {
                Err(DagFault::DivZero)
            } else {
                Ok(DagVal::U64(lhs % rhs))
            }
        }
        _ => Err(DagFault::TypeError),
    }
}

/// Evaluates equality or less-than comparison on two U64 operand slots.
/// Callers: `eval_scalar_node`.
/// Related: `read_u64_pair`.
// Topic: r9 dag engine
fn eval_scalar_cmp(op: DagOp, values: &[Option<DagVal>]) -> Result<DagVal, DagFault> {
    match op {
        DagOp::EqU64(a, b) => {
            let (lhs, rhs) = read_u64_pair(values, a, b)?;
            Ok(DagVal::Bool(lhs == rhs))
        }
        DagOp::LtU64(a, b) => {
            let (lhs, rhs) = read_u64_pair(values, a, b)?;
            Ok(DagVal::Bool(lhs < rhs))
        }
        _ => Err(DagFault::TypeError),
    }
}

/// Evaluates a single scalar DAG node against previously computed immutable slots.
/// Dispatches to operator-group helpers to preserve low cyclomatic complexity.
/// Callers: `eval_scalar_dag_oracle`, `eval_scalar_bucket_parallel`, `eval_scalar_dag_parallel`.
/// Related: `eval_scalar_add_sub_mul`, `eval_scalar_div_rem`, `eval_scalar_cmp`.
// Topic: r9 dag engine
fn eval_scalar_node(op: DagOp, values: &[Option<DagVal>]) -> Result<DagVal, DagFault> {
    match op {
        DagOp::ConstU64(v) => Ok(DagVal::U64(v)),
        DagOp::ConstBool(b) => Ok(DagVal::Bool(b)),
        DagOp::NotBool(a) => Ok(DagVal::Bool(!read_bool_slot(values, a)?)),
        DagOp::Add(_, _) | DagOp::Sub(_, _) | DagOp::Mul(_, _) => {
            eval_scalar_add_sub_mul(op, values)
        }
        DagOp::Div(_, _) | DagOp::Rem(_, _) => eval_scalar_div_rem(op, values),
        DagOp::EqU64(_, _) | DagOp::LtU64(_, _) => eval_scalar_cmp(op, values),
    }
}

/// Sequential reference oracle for an audited typed scalar DAG.
/// Evaluates nodes in strict source rank order, stopping at the exact first fault.
/// Callers: `parity::verify_dag_parity`, `tests::scalar_dag_fault_order_and_negative_audit`.
/// Related: `eval_scalar_dag_parallel`.
// Topic: r9 dag engine
pub(crate) fn eval_scalar_dag_oracle(
    dag: &ScalarDag,
) -> Result<Result<DagVal, DagFault>, &'static str> {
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

/// Partitions audited scalar DAG node IDs into dependency-respecting level buckets.
/// Callers: `eval_scalar_dag_parallel`.
/// Related: `dag_op_refs`.
// Topic: r9 dag engine
fn compute_scalar_dag_levels(dag: &ScalarDag) -> Vec<Vec<usize>> {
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
    buckets
}

/// Evaluates one scalar DAG level bucket across `eff` fixed-stack scoped workers.
/// Callers: `eval_scalar_dag_parallel`.
/// Related: `eval_scalar_node`.
// Topic: r9 dag engine
fn eval_scalar_bucket_parallel(
    nodes: &[ScalarDagNode],
    values: &[Option<DagVal>],
    bucket: &[usize],
    eff: usize,
) -> Result<Vec<(usize, Result<DagVal, DagFault>)>, &'static str> {
    if eff == 1 {
        let mut out = Vec::with_capacity(bucket.len());
        for &id in bucket {
            out.push((id, eval_scalar_node(nodes[id].op, values)));
        }
        return Ok(out);
    }
    let parts: Result<Vec<Vec<(usize, Result<DagVal, DagFault>)>>, &'static str> =
        thread::scope(|scope| {
            let mut handles = Vec::with_capacity(eff);
            let len = bucket.len();
            for w in 0..eff {
                let slice = &bucket[(len * w / eff)..(len * (w + 1) / eff)];
                let handle = thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        let mut local = Vec::with_capacity(slice.len());
                        for &id in slice {
                            local.push((id, eval_scalar_node(nodes[id].op, values)));
                        }
                        local
                    })
                    .map_err(|_| "E_DAG: worker spawn failed")?;
                handles.push(handle);
            }
            let mut collected = Vec::with_capacity(eff);
            for handle in handles {
                collected.push(handle.join().map_err(|_| "E_DAG: worker panicked")?);
            }
            Ok(collected)
        });
    let mut merged = Vec::with_capacity(bucket.len());
    for part in parts? {
        merged.extend(part);
    }
    Ok(merged)
}

/// Merges one level's outcomes in ascending node ID order so the earliest fault wins deterministically.
/// Callers: `eval_scalar_dag_parallel`.
/// Related: `eval_scalar_bucket_parallel`.
// Topic: r9 dag engine
fn merge_scalar_level_outcomes(
    values: &mut [Option<DagVal>],
    mut outcomes: Vec<(usize, Result<DagVal, DagFault>)>,
) -> Option<DagFault> {
    outcomes.sort_by_key(|&(id, _)| id);
    for (id, outcome) in outcomes {
        match outcome {
            Ok(v) => values[id] = Some(v),
            Err(f) => return Some(f),
        }
    }
    None
}

/// Level-parallel evaluator for an audited scalar DAG preserving exact values and first fault.
/// Reversing within-level scheduling order verifies schedule-order independence against the oracle.
/// Callers: `parity::verify_dag_parity`, `tests::scalar_dag_fault_order_and_negative_audit`.
/// Related: `compute_scalar_dag_levels`, `eval_scalar_bucket_parallel`, `merge_scalar_level_outcomes`.
// Topic: r9 dag engine
pub(crate) fn eval_scalar_dag_parallel(
    dag: &ScalarDag,
    workers: usize,
    reverse_within_level: bool,
) -> Result<Result<DagVal, DagFault>, &'static str> {
    if !(1..=MAX_WORKERS).contains(&workers) {
        return Err("E_DAG: workers must be in 1..=64");
    }
    audit_scalar_dag(dag)?;
    let mut buckets = compute_scalar_dag_levels(dag);
    let mut values: Vec<Option<DagVal>> = vec![None; dag.nodes.len()];
    for bucket in &mut buckets {
        if bucket.is_empty() {
            continue;
        }
        if reverse_within_level {
            bucket.reverse();
        }
        let eff = workers.min(bucket.len());
        let outcomes = eval_scalar_bucket_parallel(&dag.nodes, &values, bucket, eff)?;
        if let Some(fault) = merge_scalar_level_outcomes(&mut values, outcomes) {
            return Ok(Err(fault));
        }
    }
    match values[dag.output] {
        Some(v) => Ok(Ok(v)),
        None => Ok(Err(DagFault::TypeError)),
    }
}
