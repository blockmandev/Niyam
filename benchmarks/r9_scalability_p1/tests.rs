//! Unit and end-to-end parity tests for the standalone r9 P1 scalability benchmark suite.

use crate::{
    common::{
        aux_stream_state_bytes, hex_digest, sha256, MAX_EGRAPH_NODES, MAX_PARTITION_PAYLOAD_BYTES,
        MAX_RETRIES, MAX_REWRITE_STEPS, MAX_ROOT,
    },
    dag::{
        build_kahn_graph, build_layered_benchmark_dag, eval_kahn_oracle, eval_kahn_parallel,
        validate_kahn_order,
    },
    dist::{run_distributed_partition_merge, verify_and_merge_receipts, PartitionReceipt},
    opt::{eval_opt_oracle, rewrite_opt_bounded, OptExpr},
    report::{compute_timing_stats, CliConfig},
    runner::{parse_cli, run_p1_suite},
    scalar_dag::{
        audit_scalar_dag, eval_scalar_dag_oracle, eval_scalar_dag_parallel, DagFault, DagOp, DagTy,
        ScalarDag, ScalarDagNode,
    },
    stream::{partition_bounds, stream_square_oracle, stream_square_parallel},
};
use std::{env, fs};

/// Verifies pure safe-Rust SHA-256 matches FIPS 180-4 empty and "abc" test vectors.
/// Callers: `rustc --test` harness.
/// Related: `common::sha256`, `common::hex_digest`.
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

/// Verifies stream partitions cover every interval disjointly and worker counts agree with oracle.
/// Callers: `rustc --test` harness.
/// Related: `stream::partition_bounds`, `stream::stream_square_parallel`.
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

/// Verifies typed scalar DAG preserves exact values and ordered arithmetic faults across schedules.
/// Callers: `rustc --test` harness.
/// Related: `dag::eval_scalar_dag_parallel`, `dag::audit_scalar_dag`.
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
    let mut forged = div_then_overflow.clone();
    forged.nodes[4].fault_pred = None;
    assert!(audit_scalar_dag(&forged).is_err());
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

/// Verifies Kahn DAG rejects cycles, forged ranks, and overflow while persistent parallel pool matches oracle.
/// Callers: `rustc --test` harness.
/// Related: `dag::eval_kahn_parallel`, `dag::eval_kahn_oracle`.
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

/// Verifies persistent Kahn worker pool tears down cleanly on mid-DAG overflow errors and narrow levels.
/// Callers: `rustc --test` harness.
/// Related: `dag::eval_kahn_parallel`.
// Topic: tests
#[test]
fn kahn_dag_persistent_pool_error_and_single_level_cleanup() {
    // Multi-level graph where level 1 has 4 nodes and one node overflows U64 in parallel.
    let weights = vec![u64::MAX, 1, 2, 3, 1, 1, 1, 1];
    let edges = [(0, 4), (1, 4), (1, 5), (2, 6), (3, 7)];
    let ovf_graph = build_kahn_graph(weights, &edges).unwrap();
    for w in [2, 4, 8] {
        assert!(eval_kahn_parallel(&ovf_graph, w, 0).is_err());
    }
    // Single-width chain exercises `eff == 1` fast path inside the persistent worker pool.
    let chain = build_layered_benchmark_dag(10, 1).unwrap();
    let expected = eval_kahn_oracle(&chain).unwrap();
    for w in [2, 4] {
        let (actual, _) = eval_kahn_parallel(&chain, w, 0).unwrap();
        assert_eq!(actual, expected);
    }
}

/// Verifies E5 active rewrites preserve values and faults and reject budget exhaustion.
/// Callers: `rustc --test` harness.
/// Related: `opt::rewrite_opt_bounded`, `opt::eval_opt_oracle`.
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

    assert!(rewrite_opt_bounded(&unsafe_zero_mul, 2, 16).is_err());
    assert!(rewrite_opt_bounded(&unsafe_zero_mul, MAX_EGRAPH_NODES + 1, 16).is_err());
    assert!(rewrite_opt_bounded(&unsafe_zero_mul, 64, MAX_REWRITE_STEPS + 1).is_err());
}

/// Verifies E6 distributed partition-merge permutation invariance, backpressure, and tamper rejection.
/// Callers: `rustc --test` harness.
/// Related: `dist::run_distributed_partition_merge`, `dist::verify_and_merge_receipts`.
// Topic: tests
#[test]
fn e6_distributed_replay_and_tamper_rejection() {
    let expected = stream_square_oracle(1, 20_000, 9999).unwrap().root;
    // Also exercises narrow backpressure (`channel_depth = 1 < partitions = 4`) to prove deadlock-free drain.
    let (merged, receipts, _) = run_distributed_partition_merge(1, 20_000, 9999, 4, 1).unwrap();
    assert_eq!(merged, expected);

    let mut rev: Vec<PartitionReceipt> = receipts.iter().rev().cloned().collect();
    let mut dup = receipts[2].clone();
    dup.attempt = 2;
    rev.push(dup);
    assert_eq!(verify_and_merge_receipts(&rev, 4).unwrap(), expected);

    assert!(verify_and_merge_receipts(&receipts[..3], 4).is_err());
    let mut tampered = receipts.clone();
    tampered[1].digest[3] ^= 1;
    assert!(verify_and_merge_receipts(&tampered, 4).is_err());
    let mut over_retry = receipts.clone();
    over_retry[0].attempt = MAX_RETRIES + 1;
    assert!(verify_and_merge_receipts(&over_retry, 4).is_err());
    let mut over_payload = receipts.clone();
    over_payload[0].payload_bytes = MAX_PARTITION_PAYLOAD_BYTES + 1;
    assert!(verify_and_merge_receipts(&over_payload, 4).is_err());
}

/// Verifies P1 statistics estimator (median, IQR, MAD, unbiased stddev, p95/p99) and CLI validation.
/// Callers: `rustc --test` harness.
/// Related: `report::compute_timing_stats`, `runner::parse_cli`.
// Topic: tests
#[test]
fn p1_statistics_and_cli_validation() {
    let stats = compute_timing_stats(&[10, 20, 30, 40, 50]);
    assert!((stats.median_ns - 30.0).abs() < 1e-9);
    assert!((stats.iqr_ns - 30.0).abs() < 1e-9);
    assert!((stats.mad_ns - 10.0).abs() < 1e-9);
    assert!((stats.stddev_ns - 250.0f64.sqrt()).abs() < 1e-9);
    assert_eq!(stats.p95_ns, 50);
    assert_eq!(stats.min_ns, 10);
    assert_eq!(stats.max_ns, 50);

    assert!(parse_cli(&["--samples".into(), "5".into()]).is_err());
    assert!(parse_cli(&["--workers".into(), "2,4".into()]).is_err());
    assert!(parse_cli(&["--prefix".into(), "../bad".into()]).is_err());
}

/// End-to-end test running the complete P1 suite into a temporary scratch directory and
/// verifying generated TSV, CSV, and JSON files are non-empty and schema-valid.
/// Callers: `rustc --test` harness.
/// Related: `runner::run_p1_suite`.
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
    assert_eq!(summaries.len(), 12);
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
