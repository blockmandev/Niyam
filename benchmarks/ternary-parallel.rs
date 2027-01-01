// AI6 specialized fork/join DAG: prepare -> disjoint row shards -> join.
// The scheduler and partitioning use safe Rust only. Existing AI5 kernel
// intrinsics retain their separately documented trust boundary.
#[cfg(target_arch = "x86_64")]
use super::{group_eval, prepare_groups, prepare_signs, sign_eval, simd};
use super::{supported, validate_pack5_dense, validate_prefix};
use std::{hint::black_box, ops::Range, thread, time::Instant};

// Phase timing breakdown (nanoseconds) for one fork/join matvec execution.
// Topic: ternary matvec execution
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct RunMetrics {
    pub(super) setup_ns: u128,
    pub(super) decode_ns: u128,
    pub(super) compute_ns: u128,
    pub(super) barrier_ns: u128,
}

// Upper bound on parallel worker threads for deterministic row partitioning.
// Topic: ternary matvec execution
const MAX_WORKERS: usize = 64;
// Per-worker stack size in bytes for scoped shard execution threads.
// Topic: ternary matvec execution
pub(super) const STACK: usize = 256 * 1024;
// Disjoint row interval and corresponding encoded byte slice assigned to one worker.
// Topic: ternary matvec execution
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Shard {
    pub(super) rows: Range<usize>,
    pub(super) bytes: Range<usize>,
}
// Computes the deterministic floor-divided row boundary for worker index `i`.
// Topic: ternary matvec execution
fn boundary(rows: usize, workers: usize, i: usize) -> usize {
    rows * i / workers
}

// Validates matrix shape, encoding, and weight buffer layout, returning disjoint worker shards.
// Topic: ternary matvec execution
pub(super) fn plan(
    mode: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    requested: usize,
) -> Result<Vec<Shard>, &'static str> {
    if !(1..=8192).contains(&rows)
        || !(1..=8192).contains(&cols)
        || !(1..=MAX_WORKERS).contains(&requested)
    {
        return Err("invalid shape or workers");
    }
    let workers = requested.min(rows);
    let units = if mode == "signs" {
        cols
    } else {
        cols.div_ceil(5)
    };
    let dense = dense_mode(mode);
    if !dense && !matches!(mode, "groups" | "signs") {
        return Err("invalid encoding");
    }
    if dense && !validate_pack5_dense(w, rows, cols) {
        return Err("invalid dense input");
    }
    let mut tail = w;
    let mut shards = Vec::with_capacity(workers);
    for i in 0..workers {
        let start = boundary(rows, workers, i);
        let end = boundary(rows, workers, i + 1);
        let before = w.len() - tail.len();
        tail = if dense {
            tail.get((end - start) * units..)
                .ok_or("truncated dense input")?
        } else {
            validate_prefix(tail, end - start, cols, mode == "signs")
                .ok_or("invalid sparse partition")?
        };
        let after = w.len() - tail.len();
        shards.push(Shard {
            rows: start..end,
            bytes: before..after,
        });
    }
    if !tail.is_empty() {
        return Err("trailing data");
    }
    Ok(shards)
}

// Reports whether `mode` uses dense 5-trit packed bytes rather than sparse row encoding.
// Topic: ternary matvec execution
fn dense_mode(mode: &str) -> bool {
    matches!(
        mode,
        "scalar" | "avx2" | "vnni" | "vbmi" | "packed1" | "packed2" | "packed4"
    )
}

// Holds activation layouts prepared once per token and shared across row shards.
// Topic: ternary matvec execution
pub(super) enum Prepared {
    Dense {
        #[cfg(target_arch = "x86_64")]
        mode: String,
        acts: Vec<[i16; 5]>,
        #[cfg(target_arch = "x86_64")]
        packed: Option<simd::Prepared>,
    },
    #[cfg(target_arch = "x86_64")]
    Groups(Vec<([[i8; 64]; 5], i32)>),
    #[cfg(target_arch = "x86_64")]
    Signs(Vec<[u8; 64]>),
}
impl Prepared {
    // Validates target feature support and prepares activations once for the chosen mode.
    // Topic: ternary matvec execution
    pub(super) fn new(mode: &str, a: &[u8]) -> Result<Self, &'static str> {
        if mode != "scalar" && !supported(mode) {
            return Err("CPU feature unavailable");
        }
        Ok(match mode {
            m if dense_mode(m) => {
                let acts: Vec<[i16; 5]> = a
                    .chunks(5)
                    .map(|g| {
                        std::array::from_fn(|i| i16::from(g.get(i).copied().unwrap_or(0) as i8))
                    })
                    .collect();
                #[cfg(target_arch = "x86_64")]
                let packed = (mode != "scalar").then(|| {
                    if matches!(mode, "avx2" | "vnni") {
                        simd::Prepared::new(&acts)
                    } else {
                        simd::Prepared::planar_only(&acts)
                    }
                });
                Self::Dense {
                    #[cfg(target_arch = "x86_64")]
                    mode: mode.to_owned(),
                    acts,
                    #[cfg(target_arch = "x86_64")]
                    packed,
                }
            }
            #[cfg(target_arch = "x86_64")]
            "groups" => Self::Groups(prepare_groups(a)),
            #[cfg(target_arch = "x86_64")]
            "signs" => Self::Signs(prepare_signs(a)),
            _ => return Err("invalid encoding"),
        })
    }
    // Evaluates one disjoint row shard; scalar mode uses checked i32 arithmetic and fails closed on overflow.
    // Topic: ternary matvec execution
    pub(super) fn eval(&self, w: &[u8], out: &mut [i32]) -> Result<(), &'static str> {
        match self {
            #[cfg(target_arch = "x86_64")]
            Self::Dense {
                mode,
                acts,
                packed: Some(p),
            } => {
                simd::evaluate(mode, w, acts, p, out);
                Ok(())
            }
            Self::Dense { acts, .. } => {
                // Safe portable fallback, used by tests even without SIMD.
                if acts.is_empty() || w.len() != out.len().checked_mul(acts.len()).ok_or("weight size overflow")? {
                    return Err("invalid dense shard");
                }
                for (row, y) in w.chunks_exact(acts.len()).zip(out) {
                    let mut row_sum = 0i32;
                    for (&b, a) in row.iter().zip(acts) {
                        if b >= 243 {
                            return Err("invalid dense code");
                        }
                        let mut q = b;
                        for &x in a {
                            let term = (i32::from(q % 3) - 1)
                                .checked_mul(i32::from(x))
                                .ok_or("arithmetic overflow")?;
                            row_sum = row_sum.checked_add(term).ok_or("arithmetic overflow")?;
                            q /= 3;
                        }
                    }
                    *y = row_sum;
                }
                Ok(())
            }
            // SAFETY: plan validated complete encoded rows; Prepared::new
            // checked feature support. Each worker receives exactly its rows.
            #[cfg(target_arch = "x86_64")]
            Self::Groups(t) => {
                unsafe { group_eval(w, t, out) };
                Ok(())
            }
            #[cfg(target_arch = "x86_64")]
            Self::Signs(t) => {
                unsafe { sign_eval(w, t, out) };
                Ok(())
            }
        }
    }
}
// Runs the prepared evaluator `reps` times, propagating any checked-arithmetic or shape error.
// Topic: ternary matvec execution
fn repeat(p: &Prepared, w: &[u8], out: &mut [i32], reps: usize) -> Result<(), &'static str> {
    for _ in 0..reps {
        p.eval(black_box(w), black_box(out))?;
        black_box(&*out);
    }
    Ok(())
}
// Evaluates a multi-shard parallel pass and returns `(max_worker_compute_ns, barrier_ns)`.
// Topic: ternary matvec execution
fn run_scoped_shards(
    p: &Prepared,
    w: &[u8],
    out: &mut [i32],
    shards: Vec<Shard>,
    reps: usize,
) -> Result<(u128, u128), &'static str> {
    let t_par = Instant::now();
    let max_worker = thread::scope(|s| {
        let mut rest = out;
        let mut handles = Vec::with_capacity(shards.len());
        for shard in shards {
            let n = shard.rows.len();
            let (ys, tail) = rest.split_at_mut(n);
            rest = tail;
            let ws = &w[shard.bytes];
            // No barriers: if spawning fails, existing scoped workers finish
            // and join normally before error return; no stranded waiter.
            let h = thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(s, move || {
                    let wt = Instant::now();
                    repeat(p, ws, ys, reps)?;
                    Ok::<u128, &'static str>(wt.elapsed().as_nanos())
                })
                .map_err(|_| "worker spawn failed")?;
            handles.push(h);
        }
        debug_assert!(rest.is_empty());
        let mut first_err = None;
        let mut max_ns = 0u128;
        for h in handles {
            match h.join() {
                Ok(Ok(ns)) => max_ns = max_ns.max(ns),
                Ok(Err(e)) => {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
                Err(_) => {
                    if first_err.is_none() {
                        first_err = Some("worker panicked");
                    }
                }
            }
        }
        match first_err {
            Some(e) => Err(e),
            None => Ok(max_ns),
        }
    })?;
    let wall_ns = t_par.elapsed().as_nanos();
    let compute_ns = max_worker.min(wall_ns);
    let barrier_ns = wall_ns.saturating_sub(compute_ns);
    Ok((compute_ns, barrier_ns))
}
// Partitions rows deterministically, evaluates across scoped workers, and returns separated phase timings.
// Topic: ternary matvec execution
pub(super) fn run_timed(
    mode: &str,
    w: &[u8],
    a: &[u8],
    out: &mut [i32],
    requested: usize,
    reps: usize,
) -> Result<RunMetrics, &'static str> {
    if !(1..=128).contains(&reps) {
        return Err("invalid repetitions");
    }
    let t_setup = Instant::now();
    let shards = plan(mode, w, out.len(), a.len(), requested)?;
    let setup_ns = t_setup.elapsed().as_nanos();
    // Prepare once, share by immutable reference; no cloned packed matrix
    // and no per-worker copy of the prepared activation.
    let t_dec = Instant::now();
    let p = Prepared::new(mode, a)?;
    let decode_ns = t_dec.elapsed().as_nanos();
    if shards.len() == 1 {
        let t_cmp = Instant::now();
        repeat(&p, w, out, reps)?;
        return Ok(RunMetrics {
            setup_ns,
            decode_ns,
            compute_ns: t_cmp.elapsed().as_nanos(),
            barrier_ns: 0,
        });
    }
    let (compute_ns, barrier_ns) = run_scoped_shards(&p, w, out, shards, reps)?;
    Ok(RunMetrics {
        setup_ns,
        decode_ns,
        compute_ns,
        barrier_ns,
    })
}
// Partitions rows deterministically and evaluates one activation vector across scoped worker threads.
// Topic: ternary matvec execution
pub(super) fn run(
    mode: &str,
    w: &[u8],
    a: &[u8],
    out: &mut [i32],
    requested: usize,
    reps: usize,
) -> Result<(), &'static str> {
    run_timed(mode, w, a, out, requested, reps).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode_groups, encode_signs, pack5};
    // Verifies row partitioning covers all rows and bytes contiguously with no overlaps.
    // Topic: tests
    #[test]
    fn all_partitions_cover_without_overlap() {
        for rows in 1usize..=97 {
            for workers in 1..=64 {
                let n = rows.div_ceil(5);
                let w = vec![121; rows * n];
                let p = plan("scalar", &w, rows, rows, workers).unwrap();
                assert_eq!(p.len(), rows.min(workers));
                let (mut r, mut b) = (0, 0);
                for s in p {
                    assert_eq!(s.rows.start, r);
                    assert_eq!(s.bytes.start, b);
                    assert!(!s.rows.is_empty());
                    r = s.rows.end;
                    b = s.bytes.end;
                }
                assert_eq!((r, b), (rows, w.len()));
            }
        }
    }
    // Verifies uneven dense/sparse shard evaluation matches reference and rejects truncated, trailing, or invalid-padding inputs.
    // Topic: tests
    #[test]
    fn uneven_sparse_dense_shards_exact_and_reject_malformed() {
        for cols in [1, 5, 63, 64, 65, 319, 320, 321, 8192] {
            let rows = 9;
            let a: Vec<u8> = (0..cols).map(|i| [128, 127, 1, 255, 0][i % 5]).collect();
            let (mut dense, mut groups, mut signs, mut reference) =
                (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            for r in 0..rows {
                let row: Vec<u8> = (0..cols)
                    .map(|i| {
                        if r % 3 == 0 || i % 7 < r % 7 {
                            1
                        } else {
                            ((r + i) % 3) as u8
                        }
                    })
                    .collect();
                let packed = pack5(&row);
                dense.extend(&packed);
                encode_groups(&packed, &mut groups);
                encode_signs(&row, &mut signs);
                reference.push(
                    row.iter()
                        .zip(&a)
                        .map(|(&w, &x)| (i32::from(w) - 1) * i32::from(x as i8))
                        .sum::<i32>(),
                );
            }
            for (mode, w) in [
                ("scalar", &dense),
                ("packed1", &dense),
                ("groups", &groups),
                ("signs", &signs),
            ] {
                for workers in [1, 2, 4, 8, 16] {
                    let p = plan(mode, w, rows, cols, workers).unwrap();
                    assert_eq!(p.last().unwrap().bytes.end, w.len());
                    if mode != "scalar" && !supported(mode) {
                        continue;
                    }
                    let mut actual = vec![0; rows];
                    run(mode, w, &a, &mut actual, workers, 2).unwrap();
                    assert_eq!(actual, reference, "{mode} {cols} {workers}");
                }
                assert!(plan(mode, &w[..w.len() - 1], rows, cols, 4).is_err());
                let mut extra = w.clone();
                extra.push(0);
                assert!(plan(mode, &extra, rows, cols, 4).is_err());
            }
            assert!(plan("scalar", &dense, rows, cols, 0).is_err());
            assert!(plan("scalar", &dense, rows, cols, 65).is_err());
        }
    }
}
