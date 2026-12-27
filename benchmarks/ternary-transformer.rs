// AI9: experimental one-block decoder, synthetic weights; not a .nym backend.
#![deny(unsafe_op_in_unsafe_fn)]
#![deny(unsafe_code)]
#[path = "transformer-cache.rs"]
mod cache;
#[path = "ternary-model.rs"]
mod model;
#[path = "transformer-reference.rs"]
mod reference;
#[allow(dead_code, unsafe_code)]
#[path = "pack5-simd.rs"]
mod simd;
use std::{
    env,
    hint::black_box,
    io::{self, Write},
    time::Instant,
};

const HEADS: usize = 4;
const MAX_DIM: usize = 1024;
const MAX_CTX: usize = 256;
const EPS: f32 = 1e-5;
const SEED: u64 = 0x12345678abcd9876;
fn shape(d: usize, ctx: usize) -> Result<(), &'static str> {
    if !(8..=MAX_DIM).contains(&d) || d % (2 * HEADS) != 0 || !(1..=MAX_CTX).contains(&ctx) {
        return Err("invalid dimension/context");
    }
    Ok(())
}
// Reproducible synthetic fixture only, not a model initializer or crypto RNG.
fn digit(s: &mut u64) -> u8 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
    ((*s >> 32) % 3) as u8
}
fn input(t: usize, x: &mut [f32]) {
    for (i, v) in x.iter_mut().enumerate() {
        *v = (((i * 37 + t * 53 + (i * t) % 31) % 129) as i32 - 64) as f32 / 64.0;
    }
}
struct Matrix {
    cols: usize,
    rows: usize,
    codes: Vec<u8>,
    gain: f32,
}
impl Matrix {
    fn new(rows: usize, cols: usize, seed: &mut u64) -> Self {
        let mut codes = Vec::with_capacity(rows * cols.div_ceil(5));
        for _ in 0..rows {
            for g in 0..cols.div_ceil(5) {
                let mut b = 0;
                let mut mul = 1;
                for i in 0..5 {
                    b += (if g * 5 + i < cols { digit(seed) } else { 1 }) * mul;
                    if i != 4 {
                        mul *= 3;
                    }
                }
                codes.push(b);
            }
        }
        Self {
            cols,
            rows,
            codes,
            gain: 1.0,
        }
    }
}
struct Projection {
    acts: Vec<[i16; 5]>,
    sums: Vec<i32>,
    layout: Option<simd::Prepared>,
    mode: &'static str,
}
impl Projection {
    fn new(d: usize, mode: &'static str) -> Self {
        Self::with_rows(d, mode, 4 * d)
    }
    fn with_rows(d: usize, mode: &'static str, rows: usize) -> Self {
        let acts = vec![[0; 5]; (2 * d).div_ceil(5)];
        let layout = if mode == "scalar" {
            None
        } else if matches!(mode, "avx2" | "vnni") {
            Some(simd::Prepared::new(&acts))
        } else {
            Some(simd::Prepared::planar_only(&acts))
        };
        Self {
            acts,
            sums: vec![0; rows],
            layout,
            mode,
        }
    }
    fn eval(&mut self, m: &Matrix, x: &[f32], y: &mut [f32]) {
        debug_assert_eq!(x.len(), m.cols);
        debug_assert_eq!(y.len(), m.rows);
        let peak = x.iter().fold(0.0f32, |a, b| a.max(b.abs()));
        let scale = if peak == 0.0 {
            1.0
        } else {
            (peak / 127.0).max(f32::MIN_POSITIVE)
        };
        let groups = m.cols.div_ceil(5);
        let acts = &mut self.acts[..groups];
        for (i, a) in acts.iter_mut().enumerate() {
            *a = std::array::from_fn(|j| {
                x.get(5 * i + j)
                    .map_or(0, |v| (v / scale).round().clamp(-127.0, 127.0) as i16)
            });
        }
        let sums = &mut self.sums[..m.rows];
        if let Some(p) = &mut self.layout {
            p.refresh(acts, matches!(self.mode, "avx2" | "vnni"));
            simd::evaluate(self.mode, &m.codes, acts, p, sums);
        } else {
            for (row, dst) in m.codes.chunks_exact(groups).zip(sums.iter_mut()) {
                *dst = row
                    .iter()
                    .zip(acts.iter())
                    .map(|(&b, a)| {
                        let mut q = b;
                        let mut acc = 0;
                        for &v in a {
                            acc += (i32::from(q % 3) - 1) * i32::from(v);
                            q /= 3;
                        }
                        acc
                    })
                    .sum();
            }
        }
        let factor = (scale / (m.cols as f32).sqrt()) * m.gain;
        for (dst, &s) in y.iter_mut().zip(sums.iter()) {
            *dst = s as f32 * factor;
        }
    }
    fn bytes(&self) -> usize {
        self.acts.capacity() * 10
            + self.sums.capacity() * 4
            + self.layout.as_ref().map_or(0, |p| p.reserved_bytes())
    }
}

struct Block {
    d: usize,
    ctx: usize,
    pos: usize,
    qkv: Matrix,
    o: Matrix,
    gate_up: Matrix,
    down: Matrix,
    project: Projection,
    cache: cache::Cache,
    rot: Vec<[f32; 2]>,
    norm: Vec<f32>,
    qkv_out: Vec<f32>,
    attn: Vec<f32>,
    residual: Vec<f32>,
    gate: Vec<f32>,
    ff: Vec<f32>,
    out: Vec<f32>,
    scores: Vec<f32>,
}
fn rms(x: &[f32], y: &mut [f32]) {
    let factor = (x.iter().map(|v| v * v).sum::<f32>() / x.len() as f32 + EPS)
        .sqrt()
        .recip();
    for (v, &a) in y.iter_mut().zip(x) {
        *v = a * factor;
    }
}
fn rotate(x: &mut [f32], table: &[[f32; 2]]) {
    for head in x.chunks_exact_mut(table.len() * 2) {
        for (pair, &[c, s]) in head.chunks_exact_mut(2).zip(table) {
            let (a, b) = (pair[0], pair[1]);
            pair[0] = a * c - b * s;
            pair[1] = a * s + b * c;
        }
    }
}
impl Block {
    fn new(d: usize, ctx: usize, mode: &'static str) -> Result<Self, &'static str> {
        shape(d, ctx)?;
        if mode != "scalar" && !simd::supported(mode) {
            return Err("CPU feature unavailable");
        }
        let mut seed = SEED;
        let matrices = [
            Matrix::new(3 * d, d, &mut seed),
            Matrix::new(d, d, &mut seed),
            Matrix::new(4 * d, d, &mut seed),
            Matrix::new(d, 2 * d, &mut seed),
        ];
        Self::from_matrices(d, ctx, mode, matrices, false)
    }
    fn from_matrices(
        d: usize,
        ctx: usize,
        mode: &'static str,
        matrices: [Matrix; 4],
        quantized: bool,
    ) -> Result<Self, &'static str> {
        shape(d, ctx)?;
        if mode != "scalar" && !simd::supported(mode) {
            return Err("CPU feature unavailable");
        }
        let [qkv, o, gate_up, down] = matrices;
        let h = d / HEADS;
        let rot = (0..ctx)
            .flat_map(|p| {
                (0..h / 2).map(move |i| {
                    let angle = p as f32 * 10000f32.powf(-((2 * i) as f32) / h as f32);
                    [angle.cos(), angle.sin()]
                })
            })
            .collect();
        Ok(Self {
            d,
            ctx,
            pos: 0,
            qkv,
            o,
            gate_up,
            down,
            project: Projection::new(d, mode),
            cache: cache::Cache::new(d, ctx, quantized),
            rot,
            norm: vec![0.0; d],
            qkv_out: vec![0.0; 3 * d],
            attn: vec![0.0; d],
            residual: vec![0.0; d],
            gate: vec![0.0; 4 * d],
            ff: vec![0.0; 2 * d],
            out: vec![0.0; d],
            scores: vec![0.0; ctx],
        })
    }
    fn step(&mut self, x: &[f32]) -> Result<&[f32], &'static str> {
        let d = self.d;
        let h = d / HEADS;
        let p = self.pos;
        if p == self.ctx {
            return Err("KV cache full");
        }
        if x.len() != d || x.iter().any(|v| !v.is_finite() || v.abs() > 1e6) {
            return Err("invalid activation");
        }
        rms(x, &mut self.norm);
        self.project.eval(&self.qkv, &self.norm, &mut self.qkv_out);
        let (q, kv) = self.qkv_out.split_at_mut(d);
        let (k, v) = kv.split_at_mut(d);
        let table = &self.rot[p * h / 2..(p + 1) * h / 2];
        rotate(q, table);
        rotate(k, table);
        self.cache.write(p, k, v)?;
        for head in 0..HEADS {
            let r = head * h..(head + 1) * h;
            let scores = &mut self.scores[..=p];
            for (t, s) in scores.iter_mut().enumerate() {
                *s = self.cache.dot(t, r.start, &q[r.clone()]) / (h as f32).sqrt();
            }
            let max = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let mut z = 0.0;
            for s in scores.iter_mut() {
                *s = (*s - max).exp();
                z += *s;
            }
            for i in r {
                self.attn[i] = self.cache.value_sum(i, scores, z);
            }
        }
        self.project.eval(&self.o, &self.attn, &mut self.residual);
        for (v, &a) in self.residual.iter_mut().zip(x) {
            *v += a;
        }
        rms(&self.residual, &mut self.norm);
        self.project.eval(&self.gate_up, &self.norm, &mut self.gate);
        for i in 0..2 * d {
            let g = self.gate[i];
            self.ff[i] = (g / (1.0 + (-g).exp())) * self.gate[2 * d + i];
        }
        self.project.eval(&self.down, &self.ff, &mut self.out);
        for (v, &a) in self.out.iter_mut().zip(&self.residual) {
            *v += a;
        }
        if self.out.iter().any(|v| !v.is_finite()) {
            return Err("nonfinite output");
        }
        self.pos += 1;
        Ok(&self.out)
    }
    fn weight_bytes(&self) -> usize {
        [&self.qkv, &self.o, &self.gate_up, &self.down]
            .iter()
            .map(|m| m.codes.capacity())
            .sum()
    }
    fn cache_bytes(&self) -> usize {
        self.cache.bytes()
    }
    fn scratch_bytes(&self) -> usize {
        [
            &self.norm,
            &self.qkv_out,
            &self.attn,
            &self.residual,
            &self.gate,
            &self.ff,
            &self.out,
            &self.scores,
        ]
        .iter()
        .map(|v| v.capacity() * 4)
        .sum::<usize>()
            + self.rot.capacity() * 8
            + self.project.bytes()
    }
}
fn auto() -> &'static str {
    ["packed2", "vnni", "avx2"]
        .into_iter()
        .find(|m| simd::supported(m))
        .unwrap_or("scalar")
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().collect();
    if args.get(1).map(String::as_str) == Some("model") {
        return model::cli(&args[2..]);
    }
    if args.len() != 4 {
        return Err("usage: transformer scalar|auto|reference DIM CONTEXT".into());
    }
    let d = args[2].parse()?;
    let ctx = args[3].parse()?;
    shape(d, ctx)?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut x = vec![0.0; d];
    if args[1] == "reference" {
        // Slow independent no-cache oracle limited to small fixtures.
        if d > 128 || ctx > 32 {
            return Err("reference fixture bound exceeded".into());
        }
        let model = reference::Model::new(d);
        for t in 0..ctx {
            let y = model.step(t);
            for f in y {
                out.write_all(&f.to_le_bytes())?;
            }
        }
    } else {
        let mode = match args[1].as_str() {
            "scalar" => "scalar",
            "auto" => auto(),
            _ => return Err("invalid mode".into()),
        };
        let mut b = Block::new(d, ctx, mode)?;
        let start = Instant::now();
        for t in 0..ctx {
            input(t, &mut x);
            let y = b.step(black_box(&x))?;
            for &v in black_box(y) {
                out.write_all(&v.to_le_bytes())?;
            }
        }
        out.flush()?;
        eprintln!(
            "mode={mode} weight_bytes={} kv_bytes={} scratch_bytes={} execution_ns={}",
            b.weight_bytes(),
            b.cache_bytes(),
            b.scratch_bytes(),
            start.elapsed().as_nanos()
        );
        if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
            if let Some(line) = status.lines().find(|s| s.starts_with("VmHWM:")) {
                if let Some(kib) = line.split_whitespace().nth(1) {
                    eprintln!("peak_rss_kib={kib}");
                }
            }
        }
    }
    out.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn independent_prefix_reference_and_capacity() {
        for d in [8, 24, 64, 128] {
            let ctx = 9;
            let model = reference::Model::new(d);
            for m in [
                "scalar", "avx2", "vnni", "vbmi", "packed1", "packed2", "packed4",
            ] {
                if m != "scalar" && !simd::supported(m) {
                    continue;
                }
                let mut b = Block::new(d, ctx, m).unwrap();
                let bytes = (b.weight_bytes(), b.cache_bytes(), b.scratch_bytes());
                let mut x = vec![0.0; d];
                for t in 0..ctx {
                    input(t, &mut x);
                    let expected = model.step(t);
                    let actual = b.step(&x).unwrap();
                    assert!(
                        actual
                            .iter()
                            .zip(expected)
                            .all(|(a, b)| (a - b).abs() <= 1e-5),
                        "d={d} t={t} m={m}"
                    );
                    assert_eq!(
                        bytes,
                        (b.weight_bytes(), b.cache_bytes(), b.scratch_bytes())
                    );
                }
                assert!(b.step(&x).is_err());
            }
        }
    }
    #[test]
    fn rejects_invalid_input_and_preserves_position() {
        assert!(Block::new(7, 1, "scalar").is_err());
        assert!(Block::new(8, 257, "scalar").is_err());
        let mut b = Block::new(8, 1, "scalar").unwrap();
        assert!(b.step(&[0.; 7]).is_err());
        assert!(b.step(&[f32::NAN; 8]).is_err());
        assert!(b.step(&[f32::INFINITY; 8]).is_err());
        assert!(b.step(&[2e6; 8]).is_err());
        assert_eq!(b.pos, 0);
        assert_eq!(b.step(&[0.; 8]).unwrap(), &[0.; 8]);
        assert_eq!(b.pos, 1);
    }
    #[test]
    fn subnormal_and_max_admitted_inputs() {
        for mode in ["scalar", auto()] {
            let mut b = Block::new(32, 2, mode).unwrap();
            let tiny = [f32::from_bits(1); 32];
            assert!(b.step(&tiny).unwrap().iter().all(|v| v.is_finite()));
            let max = std::array::from_fn::<_, 32, _>(|i| if i % 2 == 0 { 1e6 } else { -1e6 });
            assert!(b.step(&max).unwrap().iter().all(|v| v.is_finite()));
        }
    }
    #[test]
    fn cache_prefix_unchanged_and_future_causal() {
        let mut a = Block::new(32, 4, "scalar").unwrap();
        let mut b = Block::new(32, 2, "scalar").unwrap();
        let x = [0.25; 32];
        for _ in 0..2 {
            assert_eq!(a.step(&x).unwrap(), b.step(&x).unwrap());
        }
        let (old, oldv) = a.cache.float_prefix(64);
        a.step(&[-0.4; 32]).unwrap();
        assert_eq!((old, oldv), a.cache.float_prefix(64));
    }
}
