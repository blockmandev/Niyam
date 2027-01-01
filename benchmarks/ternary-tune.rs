// AI7: bounded, hardware-gated experimental selection, not a verified compiler pass.
#![forbid(unsafe_code)]
use super::{encode_groups, parallel, supported, validate_pack5_dense};
use std::time::Instant;

// Maximum rows sampled during auto-tuning calibration.
// Topic: ternary matvec execution
const SAMPLE_ROWS: usize = 256;
// Number of rotated timing trials per candidate plan during calibration.
// Topic: ternary matvec execution
const TRIALS: usize = 3;
// Maximum worker threads evaluated by auto-tuning.
// Topic: ternary matvec execution
const MAX_WORKERS: usize = 8;
// Candidate dense SIMD kernel modes ordered for hardware feature filtering.
// Topic: ternary matvec execution
const DENSE: [&str; 6] = ["avx2", "vnni", "vbmi", "packed1", "packed2", "packed4"];

// Candidate kernel mode, worker count, and encoded weight byte footprint.
// Topic: ternary matvec execution
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Candidate {
    pub(super) mode: &'static str,
    pub(super) workers: usize,
    pub(super) bytes: usize,
}
// Computes the exact encoded byte length of `w` under sparse `groups` compression.
// Topic: ternary sparse encoding
pub(super) fn group_bytes(w: &[u8], stride: usize) -> usize {
    w.chunks_exact(stride)
        .map(|row| row.len().div_ceil(64) * 8 + row.iter().filter(|&&b| b != 121).count())
        .sum()
}
// Encodes all dense pack5 rows in `w` into sparse `groups` layout.
// Topic: ternary sparse encoding
pub(super) fn groups(w: &[u8], stride: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(group_bytes(w, stride));
    for row in w.chunks_exact(stride) {
        encode_groups(row, &mut out);
    }
    out
}
// Selects the fastest candidate fitting within `cap` (0 = uncapped) with deterministic tie breaking.
// Topic: ternary matvec execution
pub(super) fn choose(scores: &[(Candidate, u128)], cap: usize) -> Option<Candidate> {
    scores
        .iter()
        .filter(|(c, _)| cap == 0 || c.bytes <= cap)
        .min_by_key(|(c, ns)| (*ns, c.workers, c.bytes, c.mode))
        .map(|(c, _)| *c)
}
// Enumerates supported kernel and worker-count candidate plans fitting within `cap`.
// Topic: ternary matvec execution
pub(super) fn candidate_plans(
    dense: usize,
    sparse: usize,
    workers: usize,
    cap: usize,
    feature: impl Fn(&str) -> bool,
) -> Vec<Candidate> {
    let mut modes: Vec<_> = DENSE.into_iter().filter(|m| feature(m)).collect();
    if modes.is_empty() {
        modes.push("scalar");
    }
    if feature("groups") {
        modes.push("groups");
    }
    let mut plans = Vec::new();
    for mode in modes {
        let bytes = if mode == "groups" { sparse } else { dense };
        if cap != 0 && bytes > cap {
            continue;
        }
        for n in [1, 2, 4, 8].into_iter().filter(|&n| n <= workers) {
            plans.push(Candidate {
                mode,
                workers: n,
                bytes,
            });
        }
    }
    plans
}

// Calibrates eligible candidate plans on a sampled row subset and picks the median winner.
// Topic: ternary matvec execution
fn calibrate_sample(
    plans: &[Candidate],
    sample: &[u8],
    compressed: &[u8],
    a: &[u8],
    sample_rows: usize,
    reps: usize,
    cap: usize,
) -> Result<Candidate, &'static str> {
    let mut expected = vec![0; sample_rows];
    parallel::run("scalar", sample, a, &mut expected, 1, 1)?;
    let mut actual = vec![0; sample_rows];
    let mut timings = vec![[0u128; TRIALS]; plans.len()];
    for trial in 0..TRIALS {
        for i in 0..plans.len() {
            let idx = (i + trial * plans.len().div_ceil(TRIALS)) % plans.len();
            let c = plans[idx];
            let weights = if c.mode == "groups" { compressed } else { sample };
            let t = Instant::now();
            parallel::run(c.mode, weights, a, &mut actual, c.workers, reps.min(8))?;
            timings[idx][trial] = t.elapsed().as_nanos();
            if actual != expected {
                return Err("calibration output mismatch");
            }
        }
    }
    let scores: Vec<_> = plans
        .iter()
        .zip(timings.iter_mut())
        .map(|(&c, ts)| {
            ts.sort_unstable();
            (c, ts[TRIALS / 2])
        })
        .collect();
    choose(&scores, cap).ok_or("no eligible candidate")
}

// Executes the winning calibrated plan (`groups` or dense) and returns `(conversion_ns, execution_ns)`.
// Topic: ternary matvec execution
fn execute_selected_plan(
    selected: Candidate,
    buf: Vec<u8>,
    rows: usize,
    cols: usize,
    stride: usize,
    reps: usize,
) -> Result<(Vec<i32>, u128, u128), &'static str> {
    let convert = Instant::now();
    let mut y = vec![0; rows];
    let (a, w) = buf.split_at(cols);
    let (conversion_ns, execution_ns) = if selected.mode == "groups" {
        let weights = groups(w, stride);
        if weights.len() != selected.bytes {
            return Err("encoding size mismatch");
        }
        let activation = a.to_vec();
        drop(buf);
        let conversion_ns = convert.elapsed().as_nanos();
        let t = Instant::now();
        parallel::run(
            selected.mode,
            &weights,
            &activation,
            &mut y,
            selected.workers,
            reps,
        )?;
        (conversion_ns, t.elapsed().as_nanos())
    } else {
        let conversion_ns = convert.elapsed().as_nanos();
        let t = Instant::now();
        parallel::run(selected.mode, w, a, &mut y, selected.workers, reps)?;
        (conversion_ns, t.elapsed().as_nanos())
    };
    Ok((y, conversion_ns, execution_ns))
}

// Extracts `sample_rows` evenly spaced dense rows from `w` for calibration trials.
// Topic: ternary matvec execution
fn build_sample_rows(w: &[u8], rows: usize, stride: usize, sample_rows: usize) -> Vec<u8> {
    let mut sample = Vec::with_capacity(sample_rows * stride);
    for i in 0..sample_rows {
        let r = i * rows / sample_rows;
        sample.extend_from_slice(&w[r * stride..(r + 1) * stride]);
    }
    sample
}

// Validates pack5 weights (including canonical tail padding), calibrates plans, and evaluates `y`.
// Topic: ternary matvec execution
pub(super) fn run(
    buf: Vec<u8>,
    rows: usize,
    cols: usize,
    reps: usize,
    requested: usize,
    cap: usize,
) -> Result<Vec<i32>, &'static str> {
    let start = Instant::now();
    if !(1..=8192).contains(&rows)
        || !(1..=8192).contains(&cols)
        || !(1..=128).contains(&reps)
        || !(1..=MAX_WORKERS).contains(&requested)
    {
        return Err("invalid shape, repetitions or worker budget");
    }
    let stride = cols.div_ceil(5);
    let expected_w = rows.checked_mul(stride).ok_or("weight size overflow")?;
    if buf.len() != cols.checked_add(expected_w).ok_or("input size overflow")? {
        return Err("invalid dense length");
    }
    let (a, w) = buf.split_at(cols);
    if !validate_pack5_dense(w, rows, cols) {
        return Err("invalid dense code or tail padding");
    }
    let n = rows.min(SAMPLE_ROWS);
    let workers = requested
        .min(n)
        .min(std::thread::available_parallelism().map_or(1, |p| p.get()));
    let plans = candidate_plans(w.len(), group_bytes(w, stride), workers, cap, supported);
    if plans.is_empty() {
        return Err("no supported plan fits weight budget");
    }
    let sample = build_sample_rows(w, rows, stride, n);
    let compressed = if plans.iter().any(|c| c.mode == "groups") {
        groups(&sample, stride)
    } else {
        Vec::new()
    };
    let selected = calibrate_sample(&plans, &sample, &compressed, a, n, reps, cap)?;
    let dense_bytes = w.len();
    drop(sample);
    drop(compressed);
    let cal = start.elapsed().as_nanos();
    let (y, conversion_ns, execution_ns) =
        execute_selected_plan(selected, buf, rows, cols, stride, reps)?;
    eprintln!(
        "selected_mode={} workers={} dense_bytes={} selected_bytes={} calibration_ns={} conversion_ns={} execution_ns={} candidates={} sample_rows={}",
        selected.mode, selected.workers, dense_bytes, selected.bytes, cal,
        conversion_ns, execution_ns, plans.len(), n
    );
    Ok(y)
}

#[cfg(test)]
mod tests {
    use super::*;
    // Verifies budget caps and hardware feature gates filter candidate plans cleanly.
    // Topic: tests
    #[test]
    fn budget_and_feature_gates() {
        let p = candidate_plans(100, 20, 8, 30, |m| m == "groups");
        assert_eq!(p.len(), 4);
        assert!(p.iter().all(|c| c.mode == "groups" && c.bytes == 20));
        assert!(candidate_plans(100, 20, 8, 30, |_| false).is_empty());
        assert_eq!(candidate_plans(100, 20, 8, 0, |_| false)[0].mode, "scalar");
    }
    // Verifies `choose` picks the lowest-latency eligible candidate with deterministic tie breaking.
    // Topic: tests
    #[test]
    fn chooses_lowest_eligible_and_stable_ties() {
        let a = Candidate {
            mode: "packed1",
            workers: 4,
            bytes: 100,
        };
        let b = Candidate {
            mode: "groups",
            workers: 2,
            bytes: 20,
        };
        assert_eq!(choose(&[(a, 1), (b, 2)], 30), Some(b));
        assert_eq!(choose(&[(a, 1), (b, 1)], 0), Some(b));
        assert_eq!(choose(&[(a, 1)], 1), None);
    }
    // Verifies `tune::run` computes exact output and rejects budget, code-range, and padding violations.
    // Topic: tests
    #[test]
    fn output_and_rejection() {
        let rows = 9usize;
        let cols = 129usize;
        let stride = cols.div_ceil(5);
        let mut buf = vec![127; cols];
        buf.extend(vec![121; rows * stride]);
        assert_eq!(
            run(buf.clone(), rows, cols, 2, 4, 0).unwrap(),
            vec![0; rows]
        );
        assert!(run(buf.clone(), rows, cols, 1, 4, 1).is_err());
        let mut bad_pad = buf.clone();
        bad_pad[cols + stride - 1] = 0;
        assert!(run(bad_pad, rows, cols, 1, 1, 0).is_err());
        buf[cols] = 243;
        assert!(run(buf, rows, cols, 1, 1, 0).is_err());
    }
    // Verifies `group_bytes` predicts the exact encoded byte length of `groups`.
    // Topic: tests
    #[test]
    fn exact_group_size() {
        for stride in [1, 63, 64, 65, 1639] {
            let w: Vec<u8> = (0..stride * 3)
                .map(|i| if i % 3 == 0 { 121 } else { 0 })
                .collect();
            assert_eq!(group_bytes(&w, stride), groups(&w, stride).len());
        }
    }
}
