// Independent unpacked reference, recomputes every prior K/V from synthetic
// inputs. No pack5 decoding, SIMD, reusable scratch, or KV cache.
#![forbid(unsafe_code)]
use super::{EPS, HEADS, SEED};
struct Dense {
    rows: usize,
    cols: usize,
    weights: Vec<i8>,
}
impl Dense {
    fn new(rows: usize, cols: usize, seed: &mut u64) -> Self {
        let weights = (0..rows * cols)
            .map(|_| {
                *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                (((*seed >> 32) % 3) as i8) - 1
            })
            .collect();
        Self {
            rows,
            cols,
            weights,
        }
    }
    fn project(&self, x: &[f32]) -> Vec<f32> {
        let max = x.iter().map(|v| v.abs()).fold(0., f32::max);
        let step = if max == 0. {
            1.
        } else {
            (max / 127.).max(f32::MIN_POSITIVE)
        };
        let quant: Vec<i32> = x
            .iter()
            .map(|v| (v / step).round().clamp(-127., 127.) as i32)
            .collect();
        let factor = step / (self.cols as f32).sqrt();
        (0..self.rows)
            .map(|r| {
                let mut dot = 0i32;
                for (j, &q) in quant.iter().enumerate() {
                    dot += i32::from(self.weights[r * self.cols + j]) * q;
                }
                dot as f32 * factor
            })
            .collect()
    }
}
fn norm(x: &[f32]) -> Vec<f32> {
    let mut sum = 0.;
    for &v in x {
        sum += v * v;
    }
    let scale = (sum / x.len() as f32 + EPS).sqrt().recip();
    x.iter().map(|v| v * scale).collect()
}
fn rotate(x: &mut [f32], p: usize) {
    let h = x.len() / HEADS;
    for head in 0..HEADS {
        for i in 0..h / 2 {
            let angle = p as f32 * 10000f32.powf(-((2 * i) as f32) / h as f32);
            let c = angle.cos();
            let s = angle.sin();
            let j = head * h + 2 * i;
            let a = x[j];
            let b = x[j + 1];
            x[j] = a * c - b * s;
            x[j + 1] = a * s + b * c;
        }
    }
}
pub(super) struct Model {
    d: usize,
    qkv: Dense,
    o: Dense,
    gate: Dense,
    down: Dense,
}
impl Model {
    pub(super) fn new(d: usize) -> Self {
        let mut s = SEED;
        Self {
            d,
            qkv: Dense::new(3 * d, d, &mut s),
            o: Dense::new(d, d, &mut s),
            gate: Dense::new(4 * d, d, &mut s),
            down: Dense::new(d, 2 * d, &mut s),
        }
    }
    pub(super) fn step(&self, t: usize) -> Vec<f32> {
        let d = self.d;
        let h = d / HEADS;
        let mut keys = Vec::new();
        let mut values = Vec::new();
        let mut query = Vec::new();
        let mut current = Vec::new();
        for p in 0..=t {
            let x: Vec<_> = (0..d)
                .map(|i| (((i * 37 + p * 53 + (i * p) % 31) % 129) as i32 - 64) as f32 / 64.0)
                .collect();
            let v = self.qkv.project(&norm(&x));
            let mut k = v[d..2 * d].to_vec();
            rotate(&mut k, p);
            keys.push(k);
            values.push(v[2 * d..].to_vec());
            if p == t {
                query = v[..d].to_vec();
                rotate(&mut query, p);
                current = x;
            }
        }
        let mut attn = vec![0.; d];
        for head in 0..HEADS {
            let start = head * h;
            let end = start + h;
            let mut scores = Vec::new();
            for k in &keys {
                let mut sum = 0.;
                for i in start..end {
                    sum += query[i] * k[i];
                }
                scores.push(sum / (h as f32).sqrt());
            }
            let max = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let exp: Vec<_> = scores.iter().map(|s| (s - max).exp()).collect();
            let denom = exp.iter().sum::<f32>();
            for i in start..end {
                let mut sum = 0.;
                for p in 0..=t {
                    sum += (exp[p] / denom) * values[p][i];
                }
                attn[i] = sum;
            }
        }
        let out = self.o.project(&attn);
        let residual: Vec<_> = out.iter().zip(&current).map(|(a, b)| a + b).collect();
        let g = self.gate.project(&norm(&residual));
        let ff: Vec<_> = (0..2 * d)
            .map(|i| g[i] / (1. + (-g[i]).exp()) * g[2 * d + i])
            .collect();
        self.down
            .project(&ff)
            .iter()
            .zip(residual)
            .map(|(a, b)| a + b)
            .collect()
    }
}
