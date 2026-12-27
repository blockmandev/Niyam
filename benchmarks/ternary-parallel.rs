// AI6 specialized fork/join DAG: prepare -> disjoint row shards -> join.
// The scheduler and partitioning use safe Rust only. Existing AI5 kernel
// intrinsics retain their separately documented trust boundary.
use super::{
    group_eval, prepare_groups, prepare_signs, sign_eval, simd, supported, validate_prefix,
};
use std::{hint::black_box, ops::Range, thread};

const MAX_WORKERS: usize = 64;
pub(super) const STACK: usize = 256 * 1024;
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Shard {
    pub(super) rows: Range<usize>,
    pub(super) bytes: Range<usize>,
}
fn boundary(rows: usize, workers: usize, i: usize) -> usize {
    rows * i / workers
}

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
    if dense && (w.len() != rows * units || w.iter().any(|&b| b >= 243)) {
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
            validate_prefix(tail, end - start, units, mode == "signs")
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

fn dense_mode(mode: &str) -> bool {
    matches!(
        mode,
        "scalar" | "avx2" | "vnni" | "vbmi" | "packed1" | "packed2" | "packed4"
    )
}

pub(super) enum Prepared {
    Dense {
        mode: String,
        acts: Vec<[i16; 5]>,
        packed: Option<simd::Prepared>,
    },
    Groups(Vec<([[i8; 64]; 5], i32)>),
    Signs(Vec<[u8; 64]>),
}
impl Prepared {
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
                let packed = (mode != "scalar").then(|| {
                    if matches!(mode, "avx2" | "vnni") {
                        simd::Prepared::new(&acts)
                    } else {
                        simd::Prepared::planar_only(&acts)
                    }
                });
                Self::Dense {
                    mode: mode.to_owned(),
                    acts,
                    packed,
                }
            }
            "groups" => Self::Groups(prepare_groups(a)),
            "signs" => Self::Signs(prepare_signs(a)),
            _ => return Err("invalid encoding"),
        })
    }
    pub(super) fn eval(&self, w: &[u8], out: &mut [i32]) {
        match self {
            Self::Dense {
                mode,
                acts,
                packed: Some(p),
            } => simd::evaluate(mode, w, acts, p, out),
            Self::Dense {
                acts, packed: None, ..
            } => {
                // Safe portable fallback, used by tests even without SIMD.
                for (row, y) in w.chunks_exact(acts.len()).zip(out) {
                    *y = row
                        .iter()
                        .zip(acts)
                        .map(|(&b, a)| {
                            let mut q = b;
                            let mut sum = 0i32;
                            for &x in a {
                                sum += (i32::from(q % 3) - 1) * i32::from(x);
                                q /= 3;
                            }
                            sum
                        })
                        .sum();
                }
            }
            // SAFETY: plan validated complete encoded rows; Prepared::new
            // checked feature support. Each worker receives exactly its rows.
            Self::Groups(t) => unsafe { group_eval(w, t, out) },
            Self::Signs(t) => unsafe { sign_eval(w, t, out) },
        }
    }
}
fn repeat(p: &Prepared, w: &[u8], out: &mut [i32], reps: usize) {
    for _ in 0..reps {
        p.eval(black_box(w), black_box(out));
        black_box(&*out);
    }
}
pub(super) fn run(
    mode: &str,
    w: &[u8],
    a: &[u8],
    out: &mut [i32],
    requested: usize,
    reps: usize,
) -> Result<(), &'static str> {
    if !(1..=128).contains(&reps) {
        return Err("invalid repetitions");
    }
    let shards = plan(mode, w, out.len(), a.len(), requested)?;
    // Prepare once, share by immutable reference; no cloned packed matrix
    // and no per-worker copy of the prepared activation.
    let p = Prepared::new(mode, a)?;
    if shards.len() == 1 {
        repeat(&p, w, out, reps);
        return Ok(());
    }
    thread::scope(|s| {
        let mut rest = out;
        let mut handles = Vec::with_capacity(shards.len());
        for shard in shards {
            let n = shard.rows.len();
            let (ys, tail) = rest.split_at_mut(n);
            rest = tail;
            let ws = &w[shard.bytes];
            let p = &p;
            // No barriers: if spawning fails, existing scoped workers finish
            // and join normally before error return; no stranded waiter.
            let h = thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(s, move || repeat(p, ws, ys, reps))
                .map_err(|_| "worker spawn failed")?;
            handles.push(h);
        }
        debug_assert!(rest.is_empty());
        for h in handles {
            h.join().map_err(|_| "worker panicked")?;
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode_groups, encode_signs, pack5};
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
