// AI10 bounded KV storage. Both formats have fixed capacity; quantization
// is explicitly lossy and checked against the float path in experiments.
#![forbid(unsafe_code)]
// Fixed-capacity per-layer key/value cache supporting baseline `f32` and lossy `i8` storage.
// Topic: ternary model inference
pub(super) enum Cache {
    Float {
        d: usize,
        k: Vec<f32>,
        v: Vec<f32>,
    },
    I8 {
        d: usize,
        k: Vec<i8>,
        v: Vec<i8>,
        ks: Vec<f32>,
        vs: Vec<f32>,
    },
}
// Symmetrically quantizes a float vector into `[-127, 127]` signed bytes and returns its scale.
// Topic: ternary model inference
fn quant(x: &[f32], out: &mut [i8]) -> f32 {
    let peak = x.iter().map(|v| v.abs()).fold(0., f32::max);
    let s = if peak == 0. {
        1.
    } else {
        (peak / 127.).max(f32::MIN_POSITIVE)
    };
    for (q, &v) in out.iter_mut().zip(x) {
        *q = (v / s).round().clamp(-127., 127.) as i8;
    }
    s
}
impl Cache {
    // Allocates fixed-capacity KV buffers for `ctx` positions of width `d`.
    // Topic: ternary model inference
    pub(super) fn new(d: usize, ctx: usize, i8_cache: bool) -> Self {
        if i8_cache {
            Self::I8 {
                d,
                k: vec![0; d * ctx],
                v: vec![0; d * ctx],
                ks: vec![1.; ctx],
                vs: vec![1.; ctx],
            }
        } else {
            Self::Float {
                d,
                k: vec![0.; d * ctx],
                v: vec![0.; d * ctx],
            }
        }
    }
    // Resets cached K/V slots in place without reallocating so repeated warm benchmarks reuse buffers.
    // Topic: ternary model inference
    pub(super) fn reset(&mut self) {
        match self {
            Self::Float { k, v, .. } => {
                k.fill(0.);
                v.fill(0.);
            }
            Self::I8 { k, v, ks, vs, .. } => {
                k.fill(0);
                v.fill(0);
                ks.fill(1.);
                vs.fill(1.);
            }
        }
    }
    // Validates finiteness and bounds before writing key/value vectors at position `p`.
    // Topic: ternary model inference
    pub(super) fn write(
        &mut self,
        p: usize,
        key: &[f32],
        value: &[f32],
    ) -> Result<(), &'static str> {
        if key.iter().chain(value).any(|v| !v.is_finite()) {
            return Err("nonfinite KV");
        }
        match self {
            Self::Float { d, k, v } => {
                if key.len() != *d || value.len() != *d || p >= k.len() / *d {
                    return Err("KV bounds");
                }
                k[p * *d..(p + 1) * *d].copy_from_slice(key);
                v[p * *d..(p + 1) * *d].copy_from_slice(value);
            }
            Self::I8 { d, k, v, ks, vs } => {
                if key.len() != *d || value.len() != *d || p >= ks.len() {
                    return Err("KV bounds");
                }
                ks[p] = quant(key, &mut k[p * *d..(p + 1) * *d]);
                vs[p] = quant(value, &mut v[p * *d..(p + 1) * *d]);
            }
        }
        Ok(())
    }
    // Computes the head-sliced dot product between query `q` and cached key at position `t`.
    // Topic: ternary model inference
    pub(super) fn dot(&self, t: usize, start: usize, q: &[f32]) -> f32 {
        match self {
            Self::Float { d, k, .. } => q
                .iter()
                .zip(&k[t * *d + start..t * *d + start + q.len()])
                .map(|(a, b)| a * b)
                .sum(),
            Self::I8 { d, k, ks, .. } => q
                .iter()
                .zip(&k[t * *d + start..t * *d + start + q.len()])
                .map(|(a, b)| a * (f32::from(*b) * ks[t]))
                .sum(),
        }
    }
    // Accumulates the normalized attention-weighted sum for value coordinate `i`.
    // Topic: ternary model inference
    pub(super) fn value_sum(&self, i: usize, scores: &[f32], z: f32) -> f32 {
        match self {
            Self::Float { d, v, .. } => scores
                .iter()
                .enumerate()
                .map(|(t, s)| (*s / z) * v[t * *d + i])
                .sum(),
            Self::I8 { d, v, vs, .. } => scores
                .iter()
                .enumerate()
                .map(|(t, s)| (*s / z) * (f32::from(v[t * *d + i]) * vs[t]))
                .sum(),
        }
    }
    // Reports exact allocated byte capacity of the KV payload and scale metadata.
    // Topic: ternary model inference
    pub(super) fn bytes(&self) -> usize {
        match self {
            Self::Float { k, v, .. } => (k.capacity() + v.capacity()) * 4,
            Self::I8 { k, v, ks, vs, .. } => {
                k.capacity() + v.capacity() + (ks.capacity() + vs.capacity()) * 4
            }
        }
    }
    // Extracts the first `n` cached float K/V elements for causal-prefix invariance tests.
    // Topic: tests
    #[cfg(test)]
    pub(super) fn float_prefix(&self, n: usize) -> (Vec<f32>, Vec<f32>) {
        match self {
            Self::Float { k, v, .. } => (k[..n].to_vec(), v[..n].to_vec()),
            _ => panic!("test requires float cache"),
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    // Verifies I8 vs f32 payload bytes, bounded quantization error, reset reuse, and bounds rejection.
    // Topic: tests
    #[test]
    fn quantization_and_capacity() {
        let mut a = Cache::new(64, 8, true);
        let mut b = Cache::new(64, 8, false);
        assert_eq!(a.bytes(), 1088);
        assert_eq!(b.bytes(), 4096);
        let x: Vec<_> = (0..64).map(|i| (i as f32 - 31.) / 31.).collect();
        a.write(0, &x, &x).unwrap();
        b.write(0, &x, &x).unwrap();
        let q = vec![1.; 64];
        assert!((a.dot(0, 0, &q) - b.dot(0, 0, &q)).abs() < 64. * 1.04 / 254.);
        for (i, &v) in x.iter().enumerate() {
            assert!((a.value_sum(i, &[1.], 1.) - v).abs() <= 1.04 / 254. + 1e-7);
        }
        assert!(a.write(8, &x, &x).is_err());
        assert!(a.write(0, &x[..63], &x).is_err());
        assert!(a.write(1, &[f32::NAN; 64], &x).is_err());
        a.reset();
        b.reset();
        assert_eq!(a.bytes(), 1088);
        assert_eq!(b.bytes(), 4096);
        assert_eq!(b.dot(0, 0, &q), 0.);
    }
}
