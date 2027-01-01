//! Workload C: Bounded E5 active optimization rewrite pass and parallel associative reduction.

use crate::{
    common::{
        duration_ns, PhaseTimings, MAX_EGRAPH_NODES, MAX_REWRITE_STEPS, MAX_WORKERS,
        WORKER_STACK_BYTES,
    },
    scalar_dag::DagFault,
};
use std::{
    hint::black_box,
    sync::atomic::{AtomicU64, Ordering},
    thread::{self, ScopedJoinHandle},
    time::Instant,
};

/// Eager checked-arithmetic AST mirroring `NiyamActiveOptimization.OptExpr`.
/// Callers: `opt_node_count`, `eval_opt_oracle`, `rewrite_opt_once`, `parity`, `tests`.
/// Related: `proofs/OptimizationLaws.lean`.
// Topic: r9 opt engine
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum OptExpr {
    Lit(u64),
    Var(usize),
    Add(Box<OptExpr>, Box<OptExpr>),
    Sub(Box<OptExpr>, Box<OptExpr>),
    Mul(Box<OptExpr>, Box<OptExpr>),
    Div(Box<OptExpr>, Box<OptExpr>),
    Rem(Box<OptExpr>, Box<OptExpr>),
}

/// Counts total AST nodes in `expr` to enforce `MAX_EGRAPH_NODES`.
/// Callers: `rewrite_opt_bounded`.
/// Related: `MAX_EGRAPH_NODES`.
// Topic: r9 opt engine
pub(crate) fn opt_node_count(expr: &OptExpr) -> usize {
    match expr {
        OptExpr::Lit(_) | OptExpr::Var(_) => 1,
        OptExpr::Add(a, b)
        | OptExpr::Sub(a, b)
        | OptExpr::Mul(a, b)
        | OptExpr::Div(a, b)
        | OptExpr::Rem(a, b) => 1 + opt_node_count(a) + opt_node_count(b),
    }
}

/// Evaluates checked U64 division or remainder for `eval_opt_oracle` in left-to-right order.
/// Callers: `eval_opt_oracle`.
/// Related: `DagFault::DivZero`.
// Topic: r9 opt engine
fn eval_opt_div_rem(
    a: &OptExpr,
    b: &OptExpr,
    env: &[u64],
    is_rem: bool,
) -> Result<u64, DagFault> {
    let lhs = eval_opt_oracle(a, env)?;
    let rhs = eval_opt_oracle(b, env)?;
    if rhs == 0 {
        Err(DagFault::DivZero)
    } else if is_rem {
        Ok(lhs % rhs)
    } else {
        Ok(lhs / rhs)
    }
}

/// Reference left-to-right checked evaluator mirroring `NiyamActiveOptimization.evalOpt`.
/// Preserves exact arithmetic values and first ordered fault.
/// Callers: `eval_opt_div_rem`, `parity::verify_opt_parity`, `tests`.
/// Related: `proofs/OptimizationLaws.lean`.
// Topic: r9 opt engine
pub(crate) fn eval_opt_oracle(expr: &OptExpr, env: &[u64]) -> Result<u64, DagFault> {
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
        OptExpr::Div(a, b) => eval_opt_div_rem(a, b, env, false),
        OptExpr::Rem(a, b) => eval_opt_div_rem(a, b, env, true),
    }
}

/// Applies proved fault-preserving additive identities and overflow-safe literal folding.
/// Mirrors `OptimizationLaws.lean` add rewrite theorems.
/// Callers: `rewrite_opt_once`.
/// Related: `simplify_sub`, `simplify_mul`, `simplify_div`.
// Topic: r9 opt engine
fn simplify_add(ra: OptExpr, rb: OptExpr, count: usize) -> (OptExpr, usize) {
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

/// Applies proved fault-preserving right-zero subtraction elimination (`x - 0 -> x`).
/// Mirrors `OptimizationLaws.lean` subtraction identity theorem.
/// Callers: `rewrite_opt_once`.
/// Related: `simplify_add`, `simplify_mul`, `simplify_div`.
// Topic: r9 opt engine
fn simplify_sub(ra: OptExpr, rb: OptExpr, count: usize) -> (OptExpr, usize) {
    match (ra, rb) {
        (x, OptExpr::Lit(0)) => (x, count + 1),
        (x, y) => (OptExpr::Sub(Box::new(x), Box::new(y)), count),
    }
}

/// Applies proved multiplicative unit identities and overflow-safe literal folding.
/// Explicitly refuses `0 * e -> 0` so fallible right operands keep their exact fault.
/// Callers: `rewrite_opt_once`.
/// Related: `proofs/OptimizationLaws.lean`, `simplify_add`, `simplify_div`.
// Topic: r9 opt engine
fn simplify_mul(ra: OptExpr, rb: OptExpr, count: usize) -> (OptExpr, usize) {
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

/// Applies proved fault-preserving unit division elimination (`x / 1 -> x`).
/// Mirrors `OptimizationLaws.lean` division identity theorem.
/// Callers: `rewrite_opt_once`.
/// Related: `simplify_add`, `simplify_sub`, `simplify_mul`.
// Topic: r9 opt engine
fn simplify_div(ra: OptExpr, rb: OptExpr, count: usize) -> (OptExpr, usize) {
    match (ra, rb) {
        (x, OptExpr::Lit(1)) => (x, count + 1),
        (x, y) => (OptExpr::Div(Box::new(x), Box::new(y)), count),
    }
}

/// Single bottom-up pass applying only Lean-proved fault-preserving rules (`OptimizationLaws.lean`).
/// Dispatches each binary operator to its matching simplify helper.
/// Callers: `rewrite_opt_bounded`.
/// Related: `simplify_add`, `simplify_sub`, `simplify_mul`, `simplify_div`.
// Topic: r9 opt engine
fn rewrite_opt_once(expr: &OptExpr) -> (OptExpr, usize) {
    match expr {
        OptExpr::Lit(v) => (OptExpr::Lit(*v), 0),
        OptExpr::Var(i) => (OptExpr::Var(*i), 0),
        OptExpr::Add(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            simplify_add(ra, rb, ca + cb)
        }
        OptExpr::Sub(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            simplify_sub(ra, rb, ca + cb)
        }
        OptExpr::Mul(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            simplify_mul(ra, rb, ca + cb)
        }
        OptExpr::Div(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            simplify_div(ra, rb, ca + cb)
        }
        OptExpr::Rem(a, b) => {
            let (ra, ca) = rewrite_opt_once(a);
            let (rb, cb) = rewrite_opt_once(b);
            (OptExpr::Rem(Box::new(ra), Box::new(rb)), ca + cb)
        }
    }
}

/// Bounded iterated E5 active rewrite pass enforcing node and step caps fail-closed.
/// Callers: `parity::verify_opt_parity`, `parity::verify_negative_quota_and_dist_rejections`, `tests`.
/// Related: `rewrite_opt_once`, `MAX_EGRAPH_NODES`, `MAX_REWRITE_STEPS`.
// Topic: r9 opt engine
pub(crate) fn rewrite_opt_bounded(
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
    let (_probe, remaining) = rewrite_opt_once(&current);
    if remaining > 0 {
        return Err("E_OPT_BUDGET: rewrite step budget exhausted before fixpoint");
    }
    Ok((current, total_rewrites))
}

/// Sequential checked-sum oracle over a bounded slice (E5.1 associative monoid under proved range).
/// Callers: `parity::verify_opt_parity`, `runner::prepare_benchmark_fixtures`.
/// Related: `reduce_sum_parallel`.
// Topic: r9 opt engine
pub(crate) fn reduce_sum_oracle(values: &[u64]) -> Result<u64, DagFault> {
    let mut acc = 0u64;
    for &v in values {
        acc = acc.checked_add(v).ok_or(DagFault::Overflow)?;
    }
    Ok(acc)
}

/// Computes a checked sum over `slice` using `black_box` to prevent dead-code elimination.
/// Shared by both single-worker and multi-worker paths in `reduce_sum_parallel`.
/// Callers: `reduce_sum_parallel`, `run_reduce_workers`.
/// Related: `reduce_sum_oracle`.
// Topic: r9 opt engine
fn sum_slice_checked(slice: &[u64]) -> Result<u64, &'static str> {
    let mut acc = 0u64;
    for &v in slice {
        acc = acc
            .checked_add(black_box(v))
            .ok_or("E_OPT_OVERFLOW: reduction sum exceeds U64")?;
    }
    Ok(acc)
}

/// Joins all reduction worker handles and returns partial sums or the first error/panic.
/// Extracted from `run_reduce_workers` to keep cyclomatic complexity strictly below 15.
/// Callers: `run_reduce_workers`.
/// Related: `sum_slice_checked`.
// Topic: r9 opt engine
fn join_reduce_handles(
    handles: Vec<ScopedJoinHandle<'_, Result<u64, &'static str>>>,
) -> Result<Vec<u64>, &'static str> {
    let mut out = Vec::with_capacity(handles.len());
    let mut first_err = None;
    for handle in handles {
        match handle.join() {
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
}

/// Sums disjoint slices across fixed-stack scoped workers, joins cleanly, and merges partial sums.
/// Returns `(total_sum, compute_ns, sync_ns)`.
/// Callers: `reduce_sum_parallel`.
/// Related: `sum_slice_checked`, `join_reduce_handles`.
// Topic: r9 opt engine
fn run_reduce_workers(
    values: &[u64],
    ranges: &[(usize, usize)],
) -> Result<(u64, u64, u64), &'static str> {
    let t_exec = Instant::now();
    let worker_max = AtomicU64::new(0);
    let partials: Result<Vec<u64>, &'static str> = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(ranges.len());
        for &(start, end) in ranges {
            let slice = &values[start..end];
            let max_ref = &worker_max;
            let handle = thread::Builder::new()
                .stack_size(WORKER_STACK_BYTES)
                .spawn_scoped(scope, move || -> Result<u64, &'static str> {
                    let tw = Instant::now();
                    let sum = sum_slice_checked(slice)?;
                    max_ref.fetch_max(duration_ns(tw.elapsed()), Ordering::Relaxed);
                    Ok(sum)
                })
                .map_err(|_| "E_OPT: worker spawn failed")?;
            handles.push(handle);
        }
        join_reduce_handles(handles)
    });
    let mut total = 0u64;
    for partial in partials? {
        total = total
            .checked_add(partial)
            .ok_or("E_OPT_OVERFLOW: merged sum exceeds U64")?;
    }
    let full_ns = duration_ns(t_exec.elapsed());
    let max_w = worker_max.into_inner().min(full_ns);
    Ok((total, max_w, full_ns.saturating_sub(max_w)))
}

/// Parallel balanced associative reduction across `workers` contiguous partitions with phase timings.
/// Mirrors `NiyamActiveOptimization.reduceTree_eq_seq`.
/// Callers: `parity::verify_opt_parity`, `runner::measure_opt_samples`.
/// Related: `sum_slice_checked`, `run_reduce_workers`.
// Topic: r9 opt engine
pub(crate) fn reduce_sum_parallel(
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
        ranges.push((len * w / eff, len * (w + 1) / eff));
    }
    let decode_ns = duration_ns(t_decode.elapsed());

    let (total_sum, compute_ns, sync_ns) = if eff == 1 {
        let t_exec = Instant::now();
        let sum = sum_slice_checked(values)?;
        (sum, duration_ns(t_exec.elapsed()), 0u64)
    } else {
        run_reduce_workers(values, &ranges)?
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
