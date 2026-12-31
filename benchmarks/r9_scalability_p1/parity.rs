//! Mandatory pre-timing oracle parity and fail-closed negative rejection gates for r9 (E1-E6).

use crate::{
    common::{MAX_CHANNEL_DEPTH, MAX_EGRAPH_NODES, MAX_REWRITE_STEPS, MAX_ROOT, MAX_WORKERS},
    dag::{
        build_kahn_graph, build_layered_benchmark_dag, eval_kahn_oracle, eval_kahn_parallel,
        validate_kahn_order,
    },
    dist::{
        compute_receipt_digest, run_distributed_partition_merge, verify_and_merge_receipts,
        PartitionReceipt,
    },
    opt::{eval_opt_oracle, reduce_sum_oracle, reduce_sum_parallel, rewrite_opt_bounded, OptExpr},
    scalar_dag::{
        audit_scalar_dag, eval_scalar_dag_oracle, eval_scalar_dag_parallel, DagFault, DagOp, DagTy,
        ScalarDag, ScalarDagNode,
    },
    stream::{stream_square_oracle, stream_square_parallel, symbolic_square_9999},
};

/// Summary record of pre-timing oracle parity and fail-closed negative rejection checks.
/// Callers: `run_oracle_parity_gate`, `runner::run_p1_suite`, `report::write_json_report`.
/// Related: `BENCHMARKS.md`.
// Topic: r9 p1 harness
#[derive(Debug, Clone)]
pub(crate) struct ParityGateReport {
    pub(crate) stream_cases_checked: usize,
    pub(crate) dag_cases_checked: usize,
    pub(crate) opt_cases_checked: usize,
    pub(crate) dist_cases_checked: usize,
    pub(crate) negative_cases_rejected: usize,
}

/// Verifies stream oracle parity across configured worker counts and symbolic `9999` shortcut.
/// Callers: `run_oracle_parity_gate`.
/// Related: `stream::stream_square_parallel`, `stream::symbolic_square_9999`.
// Topic: r9 p1 harness
fn verify_stream_parity(workers_list: &[usize]) -> Result<usize, String> {
    let mut checked = 0usize;
    let fixtures: [(u64, u64, u64); 5] = [
        (1, 50_000, 9999),
        (1, 10_000, u64::MAX),
        (0, 0, 1),
        (3334, 6666, 9999),
        (MAX_ROOT - 200, MAX_ROOT, 17),
    ];
    for &(lo, hi, divisor) in &fixtures {
        let expected = stream_square_oracle(lo, hi, divisor).map_err(str::to_owned)?;
        if divisor == 9999 {
            let sym = symbolic_square_9999(lo, hi).map_err(str::to_owned)?;
            if sym.root != expected.root || sym.square != expected.square {
                return Err(format!("symbolic_square_9999 mismatch on {lo}..={hi}"));
            }
            checked += 1;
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
            checked += 1;
        }
    }
    Ok(checked)
}

/// Builds a compact helper `ScalarDagNode` to keep fixture constructors short and readable.
/// Callers: `fixture_dag_ok`, `fixture_dag_fault_order`, `fixture_dag_underflow`, `verify_negative_dag_rejections`.
/// Related: `ScalarDagNode`.
// Topic: r9 p1 harness
fn dag_node(op: DagOp, ty: DagTy, fault_pred: Option<usize>) -> ScalarDagNode {
    ScalarDagNode { op, ty, fault_pred }
}

/// Builds a multi-operation valid scalar DAG fixture exercising arithmetic, comparisons, and bools.
/// Callers: `verify_dag_parity`.
/// Related: `dag_node`.
// Topic: r9 p1 harness
fn fixture_dag_ok() -> ScalarDag {
    ScalarDag {
        nodes: vec![
            dag_node(DagOp::ConstU64(19), DagTy::U64, None),
            dag_node(DagOp::ConstU64(23), DagTy::U64, None),
            dag_node(DagOp::ConstU64(2), DagTy::U64, None),
            dag_node(DagOp::ConstBool(true), DagTy::Bool, None),
            dag_node(DagOp::Add(0, 1), DagTy::U64, None),
            dag_node(DagOp::Mul(4, 2), DagTy::U64, Some(4)),
            dag_node(DagOp::Rem(5, 0), DagTy::U64, Some(5)),
            dag_node(DagOp::LtU64(0, 1), DagTy::Bool, None),
            dag_node(DagOp::EqU64(6, 2), DagTy::Bool, None),
            dag_node(DagOp::NotBool(3), DagTy::Bool, None),
        ],
        output: 6,
    }
}

/// Builds a two-fault ordered scalar DAG fixture testing `DivZero` before `Overflow` or vice versa.
/// Callers: `verify_dag_parity`.
/// Related: `dag_node`.
// Topic: r9 p1 harness
fn fixture_dag_fault_order(div_first: bool) -> ScalarDag {
    let first_op = if div_first {
        DagOp::Div(0, 1)
    } else {
        DagOp::Add(2, 0)
    };
    let second_op = if div_first {
        DagOp::Add(2, 0)
    } else {
        DagOp::Div(0, 1)
    };
    ScalarDag {
        nodes: vec![
            dag_node(DagOp::ConstU64(1), DagTy::U64, None),
            dag_node(DagOp::ConstU64(0), DagTy::U64, None),
            dag_node(DagOp::ConstU64(u64::MAX), DagTy::U64, None),
            dag_node(first_op, DagTy::U64, None),
            dag_node(second_op, DagTy::U64, Some(3)),
        ],
        output: 4,
    }
}

/// Builds a scalar DAG fixture raising `DagFault::Underflow`.
/// Callers: `verify_dag_parity`.
/// Related: `dag_node`.
// Topic: r9 p1 harness
fn fixture_dag_underflow() -> ScalarDag {
    ScalarDag {
        nodes: vec![
            dag_node(DagOp::ConstU64(3), DagTy::U64, None),
            dag_node(DagOp::ConstU64(9), DagTy::U64, None),
            dag_node(DagOp::Sub(0, 1), DagTy::U64, None),
        ],
        output: 2,
    }
}

/// Verifies typed scalar DAG value/fault-order parity and Kahn layered DAG parallel parity.
/// Callers: `run_oracle_parity_gate`.
/// Related: `dag::eval_scalar_dag_parallel`, `dag::eval_kahn_parallel`.
// Topic: r9 p1 harness
fn verify_dag_parity(workers_list: &[usize]) -> Result<usize, String> {
    let mut checked = 0usize;
    let dag_ok = fixture_dag_ok();
    let dag_div_first = fixture_dag_fault_order(true);
    let dag_overflow_first = fixture_dag_fault_order(false);
    let dag_underflow = fixture_dag_underflow();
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
                checked += 1;
            }
        }
    }
    if eval_scalar_dag_oracle(&dag_div_first) != Ok(Err(DagFault::DivZero))
        || eval_scalar_dag_oracle(&dag_overflow_first) != Ok(Err(DagFault::Overflow))
    {
        return Err("ordered fault distinction check failed".to_owned());
    }
    let small_layered = build_layered_benchmark_dag(8, 16).map_err(str::to_owned)?;
    let kahn_expected = eval_kahn_oracle(&small_layered).map_err(str::to_owned)?;
    for &w in workers_list {
        let (actual, _) = eval_kahn_parallel(&small_layered, w, 0).map_err(str::to_owned)?;
        if actual != kahn_expected {
            return Err(format!("Kahn DAG parallel parity failure at workers={w}"));
        }
        checked += 1;
    }
    Ok(checked)
}

/// Builds the positive and fault-preserving E5 rewrite test expressions.
/// Callers: `verify_opt_parity`, `verify_negative_quota_and_dist_rejections`.
/// Related: `opt::OptExpr`.
// Topic: r9 p1 harness
fn opt_parity_fixtures() -> [OptExpr; 4] {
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
    [expr_ok, expr_fault, expr_overflow, expr_rem]
}

/// Verifies E5 bounded active rewrite soundness and parallel associative reduction parity.
/// Callers: `run_oracle_parity_gate`.
/// Related: `opt::rewrite_opt_bounded`, `opt::reduce_sum_parallel`.
// Topic: r9 p1 harness
fn verify_opt_parity(workers_list: &[usize]) -> Result<usize, String> {
    let mut checked = 0usize;
    let env_vals = [42u64, 7u64, 0u64, u64::MAX];
    for expr in &opt_parity_fixtures() {
        let before = eval_opt_oracle(expr, &env_vals);
        let (rewritten, _) = rewrite_opt_bounded(expr, MAX_EGRAPH_NODES, MAX_REWRITE_STEPS)
            .map_err(str::to_owned)?;
        let after = eval_opt_oracle(&rewritten, &env_vals);
        if before != after {
            return Err(format!(
                "E5 rewrite parity mismatch: before={before:?}, after={after:?}"
            ));
        }
        checked += 1;
    }
    let red_inputs: Vec<u64> = (1..=4096u64).map(|i| (i * 13) % 97).collect();
    let red_expected =
        reduce_sum_oracle(&red_inputs).map_err(|_| "unexpected sum overflow".to_owned())?;
    for &w in workers_list {
        let (actual, _) = reduce_sum_parallel(&red_inputs, w).map_err(str::to_owned)?;
        if actual != red_expected {
            return Err(format!("E5 reduction parity failure at workers={w}"));
        }
        checked += 1;
    }
    Ok(checked)
}

/// Verifies E6 distributed partition-merge parity across reversed arrival order and duplicate replay.
/// Callers: `run_oracle_parity_gate`.
/// Related: `dist::run_distributed_partition_merge`, `dist::verify_and_merge_receipts`.
// Topic: r9 p1 harness
fn verify_dist_parity(workers_list: &[usize]) -> Result<usize, String> {
    let mut checked = 0usize;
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
        checked += 2;
    }
    Ok(checked)
}

/// Verifies fail-closed rejection of cyclic Kahn graphs, forged ranks, and missing fault edges.
/// Callers: `verify_negative_rejections`.
/// Related: `dag::eval_kahn_oracle`, `dag::validate_kahn_order`, `dag::audit_scalar_dag`.
// Topic: r9 p1 harness
fn verify_negative_dag_rejections() -> Result<usize, String> {
    let cyclic = build_kahn_graph(vec![1, 2], &[(0, 1), (1, 0)]).map_err(str::to_owned)?;
    if eval_kahn_oracle(&cyclic).is_ok() {
        return Err("negative gate failed: cyclic Kahn graph was not rejected".to_owned());
    }
    let chain = build_kahn_graph(vec![1, 2], &[(0, 1)]).map_err(str::to_owned)?;
    if validate_kahn_order(&chain, &[1, 0]).is_ok() {
        return Err("negative gate failed: forged topological rank was not rejected".to_owned());
    }
    let missing_fault_edge = ScalarDag {
        nodes: vec![
            dag_node(DagOp::ConstU64(1), DagTy::U64, None),
            dag_node(DagOp::ConstU64(0), DagTy::U64, None),
            dag_node(DagOp::Add(0, 0), DagTy::U64, None),
            dag_node(DagOp::Div(0, 1), DagTy::U64, None),
        ],
        output: 3,
    };
    if audit_scalar_dag(&missing_fault_edge).is_ok() {
        return Err("negative gate failed: missing fault edge was not rejected".to_owned());
    }
    Ok(3)
}

/// Verifies fail-closed rejection of quota exhaustion, forged digests, and conflicting duplicates.
/// Callers: `verify_negative_rejections`.
/// Related: `stream::stream_square_parallel`, `opt::rewrite_opt_bounded`, `dist::verify_and_merge_receipts`.
// Topic: r9 p1 harness
fn verify_negative_quota_and_dist_rejections() -> Result<usize, String> {
    let expr_ok = &opt_parity_fixtures()[0];
    if stream_square_parallel(1, 10, 7, MAX_WORKERS + 1).is_ok()
        || stream_square_parallel(1, 10, 0, 1).is_ok()
        || stream_square_parallel(1, MAX_ROOT + 1, 7, 1).is_ok()
        || rewrite_opt_bounded(expr_ok, MAX_EGRAPH_NODES + 1, 1).is_ok()
    {
        return Err("negative gate failed: quota exceedance was not rejected".to_owned());
    }
    let (_, base_receipts, _) =
        run_distributed_partition_merge(1, 1000, 9999, 2, 4).map_err(str::to_owned)?;
    let mut forged = base_receipts.clone();
    forged[0].digest[0] ^= 0xFF;
    if verify_and_merge_receipts(&forged, 2).is_ok() {
        return Err("negative gate failed: forged partition digest was not rejected".to_owned());
    }
    let mut conflicting = base_receipts;
    let r0 = &conflicting[0];
    let alt_res = Some(999);
    let alt_dig = compute_receipt_digest(r0.part_id, r0.lo, r0.hi, alt_res, r0.payload_bytes);
    conflicting.push(PartitionReceipt {
        part_id: r0.part_id,
        lo: r0.lo,
        hi: r0.hi,
        result: alt_res,
        tested: 1,
        payload_bytes: r0.payload_bytes,
        attempt: 1,
        digest: alt_dig,
    });
    if verify_and_merge_receipts(&conflicting, 2).is_ok() {
        return Err(
            "negative gate failed: conflicting duplicate receipt was not rejected".to_owned(),
        );
    }
    Ok(6)
}

/// Runs all mandatory fail-closed negative rejection checks before any benchmark timing starts.
/// Callers: `run_oracle_parity_gate`.
/// Related: `verify_negative_dag_rejections`, `verify_negative_quota_and_dist_rejections`.
// Topic: r9 p1 harness
fn verify_negative_rejections() -> Result<usize, String> {
    let dag_neg = verify_negative_dag_rejections()?;
    let quota_dist_neg = verify_negative_quota_and_dist_rejections()?;
    Ok(dag_neg + quota_dist_neg)
}

/// Executes the mandatory oracle-first parity and fail-closed negative rejection suite across
/// all configured worker counts P BEFORE warmup or timed benchmark sampling starts.
/// Callers: `runner::run_p1_suite`.
/// Related: `verify_stream_parity`, `verify_dag_parity`, `verify_opt_parity`, `verify_dist_parity`, `verify_negative_rejections`.
// Topic: r9 p1 harness
pub(crate) fn run_oracle_parity_gate(workers_list: &[usize]) -> Result<ParityGateReport, String> {
    let stream_cases_checked = verify_stream_parity(workers_list)?;
    let dag_cases_checked = verify_dag_parity(workers_list)?;
    let opt_cases_checked = verify_opt_parity(workers_list)?;
    let dist_cases_checked = verify_dist_parity(workers_list)?;
    let negative_cases_rejected = verify_negative_rejections()?;
    Ok(ParityGateReport {
        stream_cases_checked,
        dag_cases_checked,
        opt_cases_checked,
        dist_cases_checked,
        negative_cases_rejected,
    })
}
