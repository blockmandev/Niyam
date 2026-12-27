// AI8 experimental persistent row workers; no new unsafe code.
#![forbid(unsafe_code)]
use super::{parallel, supported, tune};
use std::{
    sync::{Arc, mpsc::sync_channel},
    thread,
    time::Instant,
};

const MAX_WORKERS: usize = 8;
const MAX_TOKENS: usize = 128;

fn shape(rows: usize, cols: usize, acts: &[u8], workers: usize) -> Result<(), &'static str> {
    if !(1..=8192).contains(&rows)
        || !(1..=8192).contains(&cols)
        || !(1..=MAX_WORKERS).contains(&workers)
        || acts.is_empty()
        || acts.len() % cols != 0
        || acts.len() / cols > MAX_TOKENS
    {
        return Err("invalid stream shape or worker budget");
    }
    Ok(())
}

// Weight bytes are validated and partitioned once. Each worker owns a
// reusable result buffer. Capacity-one channels provide backpressure;
// the coordinator joins every row shard before issuing another token.
fn stream(
    mode: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    acts: &[u8],
    workers: usize,
    mut emit: impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    shape(rows, cols, acts, workers)?;
    let shards = parallel::plan(mode, w, rows, cols, workers)?;
    if mode != "scalar" && !supported(mode) {
        return Err("CPU feature unavailable");
    }
    let mut y = vec![0; rows];
    if shards.len() == 1 {
        for a in acts.chunks_exact(cols) {
            parallel::Prepared::new(mode, a)?.eval(w, &mut y);
            emit(&y)?;
        }
        return Ok(());
    }
    thread::scope(|scope| {
        let mut peers = Vec::new();
        let mut handles = Vec::new();
        for shard in shards {
            let ws = &w[shard.bytes];
            let n = shard.rows.len();
            let (tx, rx) = sync_channel::<(Arc<parallel::Prepared>, Vec<i32>)>(1);
            let (done, result) = sync_channel::<Vec<i32>>(1);
            let h = thread::Builder::new()
                .stack_size(parallel::STACK)
                .spawn_scoped(scope, move || {
                    while let Ok((p, mut buffer)) = rx.recv() {
                        p.eval(ws, &mut buffer);
                        if done.send(buffer).is_err() {
                            break;
                        }
                    }
                })
                .map_err(|_| "worker spawn failed")?;
            handles.push(h);
            peers.push((tx, result, vec![0; n], shard.rows));
        }
        for a in acts.chunks_exact(cols) {
            let p = Arc::new(parallel::Prepared::new(mode, a)?);
            for (tx, _, buf, _) in &mut peers {
                tx.send((Arc::clone(&p), std::mem::take(buf)))
                    .map_err(|_| "worker disconnected")?;
            }
            for (_, rx, buf, range) in &mut peers {
                *buf = rx.recv().map_err(|_| "worker disconnected")?;
                y[range.clone()].copy_from_slice(buf);
            }
            emit(&y)?;
        }
        // Drop senders before joining, including on error (scope cleanup).
        drop(peers);
        for h in handles {
            h.join().map_err(|_| "worker panicked")?;
        }
        Ok(())
    })
}

fn fixed(
    mode: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    acts: &[u8],
    workers: usize,
    mut emit: impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    shape(rows, cols, acts, workers)?;
    let mut y = vec![0; rows];
    for a in acts.chunks_exact(cols) {
        parallel::run(mode, w, a, &mut y, workers, 1)?;
        emit(&y)?;
    }
    Ok(())
}

pub(super) fn cli(
    kind: &str,
    buf: Vec<u8>,
    rows: usize,
    cols: usize,
    tokens: usize,
    requested: usize,
    cap: usize,
    mut emit: impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    if !(1..=MAX_TOKENS).contains(&tokens)
        || !(1..=8192).contains(&cols)
        || buf.len() < tokens * cols
    {
        return Err("invalid input");
    }
    let (acts, w) = buf.split_at(tokens * cols);
    shape(rows, cols, acts, requested)?;
    let workers = requested
        .min(thread::available_parallelism().map_or(1, |n| n.get()))
        .min(rows);
    if kind != "auto" {
        let (baseline, mode) = if let Some(m) = kind.strip_prefix("fixed-") {
            (true, m)
        } else {
            (false, kind)
        };
        if cap != 0 && w.len() > cap {
            return Err("weight budget exceeded");
        }
        let t = Instant::now();
        if baseline {
            fixed(mode, w, rows, cols, acts, workers, &mut emit)?;
        } else {
            stream(mode, w, rows, cols, acts, workers, &mut emit)?;
        }
        eprintln!(
            "selected_mode={mode} workers={workers} weight_bytes={} calibration_ns=0 execution_ns={}",
            w.len(),
            t.elapsed().as_nanos()
        );
        return Ok(());
    }
    let t = Instant::now();
    let stride = cols.div_ceil(5);
    if w.len() != rows * stride || w.iter().any(|&x| x >= 243) {
        return Err("invalid pack5 input");
    }
    let group_bytes = tune::group_bytes(w, stride);
    let plans = tune::candidate_plans(w.len(), group_bytes, workers, cap, supported);
    if plans.is_empty() {
        return Err("no supported plan fits budget");
    }
    // Only encode once, even when testing many worker counts.
    let compressed = if plans.iter().any(|c| c.mode == "groups") {
        let encoded = tune::groups(w, stride);
        if encoded.len() != group_bytes {
            return Err("group encoding size mismatch");
        }
        encoded
    } else {
        Vec::new()
    };
    // Unlike AI7, calibrate on the full working set with changing activations.
    // Bound the number of candidate sessions and reference tokens.
    let sample = &acts[..tokens.min(3) * cols];
    let mut expected = Vec::new();
    stream("scalar", w, rows, cols, sample, 1, |y| {
        expected.extend_from_slice(y);
        Ok(())
    })?;
    let mut timings = vec![[0u128; 3]; plans.len()];
    for trial in 0..3 {
        for i in 0..plans.len() {
            let idx = (i + trial * plans.len().div_ceil(3)) % plans.len();
            let c = plans[idx];
            let weights = if c.mode == "groups" { &compressed } else { w };
            let mut offset = 0;
            let start = Instant::now();
            stream(c.mode, weights, rows, cols, sample, c.workers, |y| {
                if expected.get(offset..offset + y.len()) != Some(y) {
                    return Err("calibration mismatch");
                }
                offset += y.len();
                Ok(())
            })?;
            if offset != expected.len() {
                return Err("incomplete calibration");
            }
            timings[idx][trial] = start.elapsed().as_nanos();
        }
    }
    let scores: Vec<_> = plans
        .iter()
        .zip(timings.iter_mut())
        .map(|(&c, times)| {
            times.sort_unstable();
            (c, times[1])
        })
        .collect();
    let choice = tune::choose(&scores, cap).ok_or("no eligible candidate")?;
    let calibration_ns = t.elapsed().as_nanos();
    let start = Instant::now();
    if choice.mode == "groups" {
        let owned_acts = acts.to_vec();
        drop(buf);
        stream(
            choice.mode,
            &compressed,
            rows,
            cols,
            &owned_acts,
            choice.workers,
            &mut emit,
        )?;
    } else {
        drop(compressed);
        stream(choice.mode, w, rows, cols, acts, choice.workers, &mut emit)?;
    }
    eprintln!(
        "selected_mode={} workers={} weight_bytes={} calibration_ns={} execution_ns={}",
        choice.mode,
        choice.workers,
        choice.bytes,
        calibration_ns,
        start.elapsed().as_nanos()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode_groups, pack5};
    #[test]
    fn changing_vectors_exact_and_ordered() {
        for cols in [1usize, 65, 129, 8192] {
            let rows = 9;
            let acts: Vec<u8> = (0..cols * 5)
                .map(|i| ((i * 17 + i / cols * 29) % 256) as u8)
                .collect();
            let mut packed = Vec::new();
            let mut groups = Vec::new();
            let weights: Vec<_> = (0..rows)
                .map(|r| (0..cols).map(|c| ((r + c) % 3) as u8).collect::<Vec<_>>())
                .collect();
            for row in &weights {
                let p = pack5(row);
                encode_groups(&p, &mut groups);
                packed.extend(p);
            }
            let expected: Vec<i32> = acts
                .chunks_exact(cols)
                .flat_map(|a| {
                    weights.iter().map(move |w| {
                        w.iter()
                            .zip(a)
                            .map(|(&w, &x)| (i32::from(w) - 1) * i32::from(x as i8))
                            .sum::<i32>()
                    })
                })
                .collect();
            for mode in [
                "scalar", "avx2", "vnni", "vbmi", "packed1", "packed2", "packed4", "groups",
            ] {
                if mode != "scalar" && !supported(mode) {
                    continue;
                }
                let w = if mode == "groups" { &groups } else { &packed };
                for n in [1, 2, 4, 8] {
                    let mut actual = Vec::new();
                    stream(mode, w, rows, cols, &acts, n, |y| {
                        actual.extend_from_slice(y);
                        Ok(())
                    })
                    .unwrap();
                    assert_eq!(actual, expected, "{mode} {n} {cols}");
                }
            }
        }
    }
    #[test]
    fn rejects_shape_corruption_and_sink_failure() {
        let w = vec![121; 9 * 26];
        let a = vec![0; 129 * 3];
        assert!(stream("scalar", &w[..w.len() - 1], 9, 129, &a, 4, |_| Ok(())).is_err());
        assert!(stream("scalar", &w, 9, 129, &a[..a.len() - 1], 4, |_| Ok(())).is_err());
        assert!(stream("scalar", &w, 9, 129, &a, 0, |_| Ok(())).is_err());
        assert_eq!(
            stream("scalar", &w, 9, 129, &a, 4, |_| Err("sink failed")),
            Err("sink failed")
        );
    }
    #[test]
    fn auto_checks_full_vectors_and_budget() {
        let cols = 129;
        let rows = 9;
        let tokens = 3;
        let mut buf = vec![1; cols * tokens];
        buf.extend(vec![121; rows * cols.div_ceil(5)]);
        let mut got = Vec::new();
        cli("auto", buf.clone(), rows, cols, tokens, 4, 0, |y| {
            got.extend_from_slice(y);
            Ok(())
        })
        .unwrap();
        assert_eq!(got, vec![0; rows * tokens]);
        if supported("groups") {
            let cap = rows * 8;
            let mut capped = Vec::new();
            cli("auto", buf.clone(), rows, cols, tokens, 4, cap, |y| {
                capped.extend_from_slice(y);
                Ok(())
            })
            .unwrap();
            assert_eq!(capped, got);
        }
        assert!(cli("auto", buf, rows, cols, tokens, 4, 1, |_| Ok(())).is_err());
    }
}
