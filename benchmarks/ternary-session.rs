// AI8 experimental persistent row workers; no new unsafe code.
#![forbid(unsafe_code)]
use super::{parallel, supported, tune, validate_pack5_dense};
use std::{
    ops::Range,
    sync::{
        Arc,
        mpsc::{Receiver, SyncSender, sync_channel},
    },
    thread::{self, Scope, ScopedJoinHandle},
    time::Instant,
};

// Maximum number of persistent worker threads permitted for a streaming session.
// Topic: ternary matvec session
const MAX_WORKERS: usize = 8;
// Maximum number of activation vectors permitted in a single streaming session call.
// Topic: ternary matvec session
const MAX_TOKENS: usize = 128;

// Holds the bounded request/result channels and reusable buffer for one row-shard worker.
// Topic: ternary matvec session
struct StreamPeer {
    tx: SyncSender<(Arc<parallel::Prepared>, Vec<i32>)>,
    rx: Receiver<Result<(Vec<i32>, u128), &'static str>>,
    buf: Vec<i32>,
    rows: Range<usize>,
}

// Validates matrix dimensions, activation token count/alignment, and worker budget.
// Topic: ternary matvec session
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

// Spawns one persistent scoped worker per row shard with capacity-one backpressure channels.
// Topic: ternary matvec session
fn spawn_stream_peers<'scope, 'env>(
    scope: &'scope Scope<'scope, 'env>,
    w: &'env [u8],
    shards: Vec<parallel::Shard>,
) -> Result<(Vec<ScopedJoinHandle<'scope, ()>>, Vec<StreamPeer>), &'static str> {
    let mut handles = Vec::with_capacity(shards.len());
    let mut peers = Vec::with_capacity(shards.len());
    for shard in shards {
        let ws = &w[shard.bytes];
        let n = shard.rows.len();
        let (tx, rx) = sync_channel::<(Arc<parallel::Prepared>, Vec<i32>)>(1);
        let (done, result) = sync_channel::<Result<(Vec<i32>, u128), &'static str>>(1);
        let h = thread::Builder::new()
            .stack_size(parallel::STACK)
            .spawn_scoped(scope, move || {
                while let Ok((p, mut buffer)) = rx.recv() {
                    let wt = Instant::now();
                    let out = p.eval(ws, &mut buffer).map(|()| (buffer, wt.elapsed().as_nanos()));
                    let failed = out.is_err();
                    if done.send(out).is_err() || failed {
                        break;
                    }
                }
            })
            .map_err(|_| "worker spawn failed")?;
        handles.push(h);
        peers.push(StreamPeer {
            tx,
            rx: result,
            buf: vec![0; n],
            rows: shard.rows,
        });
    }
    Ok((handles, peers))
}

// Dispatches each activation vector to all shard workers in order and returns `(decode_ns, compute_ns, barrier_ns)`.
// Topic: ternary matvec session
fn dispatch_stream_tokens(
    mode: &str,
    cols: usize,
    acts: &[u8],
    peers: &mut [StreamPeer],
    y: &mut [i32],
    emit: &mut impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(u128, u128, u128), &'static str> {
    let (mut decode_ns, mut compute_ns, mut barrier_ns) = (0u128, 0u128, 0u128);
    for a in acts.chunks_exact(cols) {
        let t_dec = Instant::now();
        let p = Arc::new(parallel::Prepared::new(mode, a)?);
        decode_ns = decode_ns.saturating_add(t_dec.elapsed().as_nanos());
        let t_tok = Instant::now();
        for peer in peers.iter_mut() {
            peer.tx
                .send((Arc::clone(&p), std::mem::take(&mut peer.buf)))
                .map_err(|_| "worker disconnected")?;
        }
        let mut max_worker_ns = 0u128;
        for peer in peers.iter_mut() {
            let (buf, worker_ns) = peer.rx.recv().map_err(|_| "worker disconnected")??;
            peer.buf = buf;
            max_worker_ns = max_worker_ns.max(worker_ns);
            y[peer.rows.clone()].copy_from_slice(&peer.buf);
        }
        let tok_wall = t_tok.elapsed().as_nanos();
        let tok_compute = max_worker_ns.min(tok_wall);
        compute_ns = compute_ns.saturating_add(tok_compute);
        barrier_ns = barrier_ns.saturating_add(tok_wall.saturating_sub(tok_compute));
        emit(y)?;
    }
    Ok((decode_ns, compute_ns, barrier_ns))
}

// Joins all scoped workers and preserves the first execution or worker-panic error.
// Topic: ternary matvec session
fn join_stream_workers<T>(
    handles: Vec<ScopedJoinHandle<'_, ()>>,
    loop_res: Result<T, &'static str>,
) -> Result<T, &'static str> {
    let mut join_err = None;
    for h in handles {
        if h.join().is_err() && join_err.is_none() {
            join_err = Some("worker panicked");
        }
    }
    loop_res.and_then(|val| match join_err {
        Some(e) => Err(e),
        None => Ok(val),
    })
}

// Weight bytes are validated and partitioned once. Each worker owns a
// reusable result buffer. Capacity-one channels provide backpressure;
// the coordinator joins every row shard before issuing another token.
// Returns separated `setup_ns`, `decode_ns`, `compute_ns`, and `barrier_ns` phase timings.
// Topic: ternary matvec session
fn stream_timed(
    mode: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    acts: &[u8],
    workers: usize,
    mut emit: impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<parallel::RunMetrics, &'static str> {
    let t_setup = Instant::now();
    shape(rows, cols, acts, workers)?;
    let shards = parallel::plan(mode, w, rows, cols, workers)?;
    if mode != "scalar" && !supported(mode) {
        return Err("CPU feature unavailable");
    }
    let mut y = vec![0; rows];
    if shards.len() == 1 {
        let setup_ns = t_setup.elapsed().as_nanos();
        let (mut decode_ns, mut compute_ns) = (0u128, 0u128);
        for a in acts.chunks_exact(cols) {
            let t_dec = Instant::now();
            let p = parallel::Prepared::new(mode, a)?;
            decode_ns = decode_ns.saturating_add(t_dec.elapsed().as_nanos());
            let t_cmp = Instant::now();
            p.eval(w, &mut y)?;
            compute_ns = compute_ns.saturating_add(t_cmp.elapsed().as_nanos());
            emit(&y)?;
        }
        return Ok(parallel::RunMetrics {
            setup_ns,
            decode_ns,
            compute_ns,
            barrier_ns: 0,
        });
    }
    thread::scope(|scope| {
        let (handles, mut peers) = spawn_stream_peers(scope, w, shards)?;
        let setup_ns = t_setup.elapsed().as_nanos();
        let loop_res = dispatch_stream_tokens(mode, cols, acts, &mut peers, &mut y, &mut emit);
        // Drop senders before joining, including on error (scope cleanup).
        let t_join = Instant::now();
        drop(peers);
        let (decode_ns, compute_ns, barrier_ns) = join_stream_workers(handles, loop_res)?;
        let join_ns = t_join.elapsed().as_nanos();
        Ok(parallel::RunMetrics {
            setup_ns,
            decode_ns,
            compute_ns,
            barrier_ns: barrier_ns.saturating_add(join_ns),
        })
    })
}

// Persistent row-worker streaming session delegating to `stream_timed`.
// Topic: ternary matvec session
#[cfg(test)]
fn stream(
    mode: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    acts: &[u8],
    workers: usize,
    emit: impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    stream_timed(mode, w, rows, cols, acts, workers, emit).map(|_| ())
}

// Runs the per-token fork/join baseline via `parallel::run_timed` and accumulates phase timings.
// Topic: ternary matvec session
fn fixed_timed(
    mode: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    acts: &[u8],
    workers: usize,
    mut emit: impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<parallel::RunMetrics, &'static str> {
    shape(rows, cols, acts, workers)?;
    let mut y = vec![0; rows];
    let mut total = parallel::RunMetrics::default();
    for a in acts.chunks_exact(cols) {
        let m = parallel::run_timed(mode, w, a, &mut y, workers, 1)?;
        total.setup_ns = total.setup_ns.saturating_add(m.setup_ns);
        total.decode_ns = total.decode_ns.saturating_add(m.decode_ns);
        total.compute_ns = total.compute_ns.saturating_add(m.compute_ns);
        total.barrier_ns = total.barrier_ns.saturating_add(m.barrier_ns);
        emit(&y)?;
    }
    Ok(total)
}

// Per-token fork/join baseline delegating to `fixed_timed`.
// Topic: ternary matvec session
#[cfg(test)]
fn fixed(
    mode: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    acts: &[u8],
    workers: usize,
    emit: impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    fixed_timed(mode, w, rows, cols, acts, workers, emit).map(|_| ())
}

// Executes an explicit non-auto CLI session mode (`fixed-<mode>` or persistent `<mode>`).
// Topic: ternary matvec session
fn cli_explicit(
    kind: &str,
    w: &[u8],
    rows: usize,
    cols: usize,
    acts: &[u8],
    workers: usize,
    cap: usize,
    emit: &mut impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    let (baseline, mode) = if let Some(m) = kind.strip_prefix("fixed-") {
        (true, m)
    } else {
        (false, kind)
    };
    if cap != 0 && w.len() > cap {
        return Err("weight budget exceeded");
    }
    let t = Instant::now();
    let metrics = if baseline {
        fixed_timed(mode, w, rows, cols, acts, workers, emit)?
    } else {
        stream_timed(mode, w, rows, cols, acts, workers, emit)?
    };
    eprintln!(
        "selected_mode={mode} workers={workers} weight_bytes={} calibration_ns=0 setup_ns={} decode_ns={} compute_ns={} barrier_ns={} execution_ns={}",
        w.len(),
        metrics.setup_ns,
        metrics.decode_ns,
        metrics.compute_ns,
        metrics.barrier_ns,
        t.elapsed().as_nanos()
    );
    Ok(())
}

// Encodes sparse group weights once when any candidate auto-tuning plan uses `groups`.
// Topic: ternary matvec session
fn prepare_auto_groups(
    plans: &[tune::Candidate],
    w: &[u8],
    stride: usize,
    group_bytes: usize,
) -> Result<Vec<u8>, &'static str> {
    if !plans.iter().any(|c| c.mode == "groups") {
        return Ok(Vec::new());
    }
    let encoded = tune::groups(w, stride);
    if encoded.len() != group_bytes {
        return Err("group encoding size mismatch");
    }
    Ok(encoded)
}

// Runs one candidate calibration trial and verifies exact parity against the scalar reference.
// Topic: ternary matvec session
fn time_auto_trial(
    candidate: tune::Candidate,
    weights: &[u8],
    rows: usize,
    cols: usize,
    sample: &[u8],
    expected: &[i32],
) -> Result<u128, &'static str> {
    let mut offset = 0usize;
    let start = Instant::now();
    stream_timed(
        candidate.mode,
        weights,
        rows,
        cols,
        sample,
        candidate.workers,
        |y| {
            let end = offset
                .checked_add(y.len())
                .ok_or("calibration offset overflow")?;
            if expected.get(offset..end) != Some(y) {
                return Err("calibration mismatch");
            }
            offset = end;
            Ok(())
        },
    )?;
    if offset != expected.len() {
        return Err("incomplete calibration");
    }
    Ok(start.elapsed().as_nanos())
}

// Calibrates eligible auto plans over three rotated trials and picks the winning median plan.
// Topic: ternary matvec session
fn select_auto_plan(
    plans: &[tune::Candidate],
    w: &[u8],
    compressed: &[u8],
    rows: usize,
    cols: usize,
    sample: &[u8],
    cap: usize,
) -> Result<tune::Candidate, &'static str> {
    let mut expected = Vec::new();
    stream_timed("scalar", w, rows, cols, sample, 1, |y| {
        expected.extend_from_slice(y);
        Ok(())
    })?;
    let mut timings = vec![[0u128; 3]; plans.len()];
    let stride = plans.len().div_ceil(3);
    for trial in 0..3 {
        for i in 0..plans.len() {
            let idx = (i + trial * stride) % plans.len();
            let c = plans[idx];
            let weights = if c.mode == "groups" { compressed } else { w };
            timings[idx][trial] = time_auto_trial(c, weights, rows, cols, sample, &expected)?;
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
    tune::choose(&scores, cap).ok_or("no eligible candidate")
}

// Validates pack5 weights, calibrates eligible plans within `cap`, and executes the winner.
// Topic: ternary matvec session
fn cli_auto(
    buf: Vec<u8>,
    act_len: usize,
    rows: usize,
    cols: usize,
    tokens: usize,
    workers: usize,
    cap: usize,
    emit: &mut impl FnMut(&[i32]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    let t = Instant::now();
    let (acts, w) = buf.split_at(act_len);
    let stride = cols.div_ceil(5);
    if !validate_pack5_dense(w, rows, cols) {
        return Err("invalid pack5 input");
    }
    let group_bytes = tune::group_bytes(w, stride);
    let plans = tune::candidate_plans(w.len(), group_bytes, workers, cap, supported);
    if plans.is_empty() {
        return Err("no supported plan fits budget");
    }
    // Only encode once, even when testing many worker counts.
    let compressed = prepare_auto_groups(&plans, w, stride, group_bytes)?;
    // Unlike AI7, calibrate on the full working set with changing activations.
    // Bound the number of candidate sessions and reference tokens.
    let sample_len = tokens
        .min(3)
        .checked_mul(cols)
        .ok_or("sample size overflow")?;
    let choice = select_auto_plan(&plans, w, &compressed, rows, cols, &acts[..sample_len], cap)?;
    let calibration_ns = t.elapsed().as_nanos();
    let start = Instant::now();
    let metrics = if choice.mode == "groups" {
        let owned_acts = acts.to_vec();
        drop(buf);
        stream_timed(choice.mode, &compressed, rows, cols, &owned_acts, choice.workers, emit)?
    } else {
        drop(compressed);
        stream_timed(choice.mode, w, rows, cols, acts, choice.workers, emit)?
    };
    eprintln!(
        "selected_mode={} workers={} weight_bytes={} calibration_ns={} setup_ns={} decode_ns={} compute_ns={} barrier_ns={} execution_ns={}",
        choice.mode,
        choice.workers,
        choice.bytes,
        calibration_ns,
        metrics.setup_ns,
        metrics.decode_ns,
        metrics.compute_ns,
        metrics.barrier_ns,
        start.elapsed().as_nanos()
    );
    Ok(())
}

// Dispatches CLI session modes (`auto`, `fixed-<mode>`, or persistent `<mode>`),
// using checked size calculations and failing closed on invalid inputs or budgets.
// Topic: ternary matvec session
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
    if !(1..=MAX_TOKENS).contains(&tokens) || !(1..=8192).contains(&cols) {
        return Err("invalid input");
    }
    let act_len = tokens.checked_mul(cols).ok_or("input size overflow")?;
    if buf.len() < act_len {
        return Err("invalid input");
    }
    let (acts, w) = buf.split_at(act_len);
    shape(rows, cols, acts, requested)?;
    let workers = requested
        .min(thread::available_parallelism().map_or(1, |n| n.get()))
        .min(rows);
    if kind != "auto" {
        return cli_explicit(kind, w, rows, cols, acts, workers, cap, &mut emit);
    }
    cli_auto(buf, act_len, rows, cols, tokens, workers, cap, &mut emit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode_groups, encode_signs, pack5};

    // Independent unpacked integer dot-product oracle using checked i32 arithmetic.
    // Rejects out-of-range trit codes (outside {0,1,2}) and dimension mismatches.
    // Topic: tests
    fn unpacked_dot_checked(trits: &[u8], acts: &[i32]) -> Result<i32, &'static str> {
        if trits.len() != acts.len() {
            return Err("oracle dimension mismatch");
        }
        let mut acc = 0i32;
        for (&raw_t, &x) in trits.iter().zip(acts) {
            if raw_t > 2 {
                return Err("oracle invalid trit");
            }
            let signed_w = i32::from(raw_t)
                .checked_sub(1)
                .ok_or("oracle trit overflow")?;
            let term = signed_w.checked_mul(x).ok_or("oracle multiply overflow")?;
            acc = acc.checked_add(term).ok_or("oracle add overflow")?;
        }
        Ok(acc)
    }

    // Independent unpacked integer matvec oracle for multi-token signed i8 activations.
    // Topic: tests
    fn unpacked_matvec_checked(
        weights: &[Vec<u8>],
        cols: usize,
        acts: &[u8],
    ) -> Result<Vec<i32>, &'static str> {
        if acts.is_empty() || acts.len() % cols != 0 {
            return Err("oracle activation shape mismatch");
        }
        let mut out = Vec::new();
        for tok in acts.chunks_exact(cols) {
            let tok_i32: Vec<i32> = tok.iter().map(|&b| i32::from(b as i8)).collect();
            for row in weights {
                out.push(unpacked_dot_checked(row, &tok_i32)?);
            }
        }
        Ok(out)
    }

    // Builds deterministic activations, encoded weight layouts, and oracle outputs for one shape.
    // Topic: tests
    fn build_session_fixture(
        rows: usize,
        cols: usize,
        tokens: usize,
    ) -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Vec<i32>) {
        let acts: Vec<u8> = (0..cols * tokens)
            .map(|i| {
                let t = i / cols;
                match t {
                    0 => [0x80u8, 0x7f, 0xff, 0x00, 0x01][i % 5],
                    1 => 0x80,
                    2 => 0x7f,
                    _ => ((i * 17 + t * 29) % 256) as u8,
                }
            })
            .collect();
        let mut packed = Vec::new();
        let mut groups = Vec::new();
        let mut signs = Vec::new();
        let weights: Vec<Vec<u8>> = (0..rows)
            .map(|r| {
                (0..cols)
                    .map(|c| match r {
                        0 => 1,           // all zeros
                        1 => 0,           // all -1
                        2 => 2,           // all +1
                        3 if c < 64 => 1, // leading zero tile
                        _ => ((r + c) % 3) as u8,
                    })
                    .collect()
            })
            .collect();
        for row in &weights {
            let p = pack5(row);
            encode_groups(&p, &mut groups);
            encode_signs(row, &mut signs);
            packed.extend(p);
        }
        let expected = unpacked_matvec_checked(&weights, cols, &acts).unwrap();
        (acts, packed, groups, signs, expected)
    }

    // Verifies both `stream` and `fixed` outputs match `expected` for one mode across worker counts.
    // Topic: tests
    fn assert_mode_matches_oracle(
        mode: &str,
        w: &[u8],
        rows: usize,
        cols: usize,
        acts: &[u8],
        expected: &[i32],
    ) {
        for n in [1, 2, 3, 4, 7, 8] {
            let mut streamed = Vec::new();
            stream(mode, w, rows, cols, acts, n, |y| {
                streamed.extend_from_slice(y);
                Ok(())
            })
            .unwrap();
            assert_eq!(streamed, expected, "stream {mode} {n} {cols}");

            let mut fixed_out = Vec::new();
            fixed(mode, w, rows, cols, acts, n, |y| {
                fixed_out.extend_from_slice(y);
                Ok(())
            })
            .unwrap();
            assert_eq!(fixed_out, expected, "fixed {mode} {n} {cols}");
        }
    }

    // Verifies persistent `stream` and per-token `fixed` modes against the independent
    // unpacked checked oracle across boundary shapes, edge patterns, and worker counts.
    // Topic: tests
    #[test]
    fn changing_vectors_exact_and_ordered() {
        for cols in [1usize, 5, 6, 63, 64, 65, 127, 128, 129, 319, 320, 321, 8192] {
            let rows = if cols == 8192 { 9 } else { 7 };
            let tokens = if cols == 8192 { 3 } else { 5 };
            let (acts, packed, groups, signs, expected) = build_session_fixture(rows, cols, tokens);
            for mode in [
                "scalar", "avx2", "vnni", "vbmi", "packed1", "packed2", "packed4", "groups",
                "signs",
            ] {
                if mode != "scalar" && !supported(mode) {
                    continue;
                }
                let w = match mode {
                    "groups" => &groups,
                    "signs" => &signs,
                    _ => &packed,
                };
                assert_mode_matches_oracle(mode, w, rows, cols, &acts, &expected);
            }
        }
    }

    // Confirms invalid shapes, malformed packed/sparse weights, fixed-auto, and sink errors fail closed.
    // Topic: tests
    #[test]
    fn rejects_shape_corruption_and_sink_failure() {
        let rows = 9usize;
        let cols = 129usize;
        let stride = cols.div_ceil(5);
        let w = vec![121; rows * stride];
        let a = vec![0; cols * 3];
        assert!(stream("scalar", &w[..w.len() - 1], rows, cols, &a, 4, |_| Ok(())).is_err());
        assert!(stream("scalar", &w, rows, cols, &a[..a.len() - 1], 4, |_| Ok(())).is_err());
        assert!(stream("scalar", &w, rows, cols, &a, 0, |_| Ok(())).is_err());
        assert!(stream("scalar", &w, rows, cols, &a, 9, |_| Ok(())).is_err());
        assert!(fixed("scalar", &w[..w.len() - 1], rows, cols, &a, 4, |_| Ok(())).is_err());
        assert!(fixed("scalar", &w, rows, cols, &a, 0, |_| Ok(())).is_err());

        // Malformed pack5 code (243..=255).
        for bad in 243u8..=255u8 {
            let mut bw = w.clone();
            bw[0] = bad;
            assert!(stream("scalar", &bw, rows, cols, &a, 4, |_| Ok(())).is_err());
            assert!(fixed("scalar", &bw, rows, cols, &a, 4, |_| Ok(())).is_err());
            let mut buf = a.clone();
            buf.extend_from_slice(&bw);
            assert!(cli("auto", buf, rows, cols, 3, 4, 0, |_| Ok(())).is_err());
        }

        // Non-canonical padding trit in partial final 5-trit byte (`cols = 129`, `cols % 5 = 4`).
        for bad_tail in [0u8, 242u8] {
            let mut bw = w.clone();
            bw[stride - 1] = bad_tail;
            assert!(stream("scalar", &bw, rows, cols, &a, 4, |_| Ok(())).is_err());
            assert!(fixed("scalar", &bw, rows, cols, &a, 4, |_| Ok(())).is_err());
            let mut buf = a.clone();
            buf.extend_from_slice(&bw);
            assert!(cli("auto", buf, rows, cols, 3, 4, 0, |_| Ok(())).is_err());
        }

        // Invalid `fixed-auto` mode must fail closed.
        let mut buf = a.clone();
        buf.extend_from_slice(&w);
        assert!(cli("fixed-auto", buf.clone(), rows, cols, 3, 4, 0, |_| Ok(())).is_err());
        assert!(cli("scalar", buf[..cols - 1].to_vec(), rows, cols, 1, 4, 0, |_| Ok(())).is_err());

        // Sink failure stops multi-worker session cleanly without hanging.
        assert_eq!(
            stream("scalar", &w, rows, cols, &a, 4, |_| Err("sink failed")),
            Err("sink failed")
        );
        assert_eq!(
            fixed("scalar", &w, rows, cols, &a, 4, |_| Err("sink failed")),
            Err("sink failed")
        );
    }

    // Verifies the independent oracle fails closed on invalid trits, dimension mismatch, and i32 overflow.
    // Topic: tests
    #[test]
    fn oracle_fails_closed_on_invalid_inputs_and_overflow() {
        assert_eq!(unpacked_dot_checked(&[0, 1, 2], &[10, 99, 10]).unwrap(), 0);
        assert!(unpacked_dot_checked(&[3], &[1]).is_err());
        assert!(unpacked_dot_checked(&[0], &[1, 2]).is_err());
        assert!(unpacked_dot_checked(&[2, 2], &[i32::MAX, 1]).is_err());
        assert!(unpacked_dot_checked(&[0, 0], &[i32::MAX, 2]).is_err());
        assert!(unpacked_dot_checked(&[0], &[i32::MIN]).is_err());
        assert!(unpacked_matvec_checked(&[vec![1, 1]], 2, &[1]).is_err());
    }

    // Verifies `cli` modes (`scalar`, `fixed-scalar`, `auto`) and weight-budget enforcement against the oracle.
    // Topic: tests
    #[test]
    fn auto_checks_full_vectors_and_budget() {
        let cols = 129;
        let rows = 9;
        let tokens = 3;
        let acts: Vec<u8> = (0..cols * tokens).map(|i| ((i * 37) % 256) as u8).collect();
        let weights: Vec<Vec<u8>> = (0..rows)
            .map(|r| (0..cols).map(|c| ((r * 2 + c) % 3) as u8).collect())
            .collect();
        let expected = unpacked_matvec_checked(&weights, cols, &acts).unwrap();
        let mut buf = acts;
        for row in &weights {
            buf.extend(pack5(row));
        }

        for kind in ["scalar", "fixed-scalar", "auto"] {
            let mut got = Vec::new();
            cli(kind, buf.clone(), rows, cols, tokens, 4, 0, |y| {
                got.extend_from_slice(y);
                Ok(())
            })
            .unwrap();
            assert_eq!(got, expected, "cli {kind}");
        }

        if supported("groups") {
            let mut zero_buf = vec![1; cols * tokens];
            zero_buf.extend(vec![121; rows * cols.div_ceil(5)]);
            let cap = rows * 8;
            let mut capped = Vec::new();
            cli("auto", zero_buf, rows, cols, tokens, 4, cap, |y| {
                capped.extend_from_slice(y);
                Ok(())
            })
            .unwrap();
            assert_eq!(capped, vec![0; rows * tokens]);
        }
        assert!(cli("auto", buf, rows, cols, tokens, 4, 1, |_| Ok(())).is_err());
    }
}
