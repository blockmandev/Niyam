// AI10 native experimental checkpoint and multi-layer inference.
// No external formats or real checkpoint compatibility is claimed.
#![forbid(unsafe_code)]
use super::{Block, Matrix, Projection, SEED, auto, digit, rms, shape};
use std::{
    fs::File,
    io::{self, BufReader, BufWriter, Read, Write},
    time::Instant,
};

const MAGIC: &[u8; 8] = b"NYMMDL01";
const VOCAB: usize = 258;
const BOS: usize = 256;
const EOS: usize = 257;
const MAX_LAYERS: usize = 8;
const MAX_FILE: usize = 32 * 1024 * 1024;
#[derive(Clone, Copy)]
struct Config {
    d: usize,
    ctx: usize,
    layers: usize,
}
impl Config {
    fn validate(self) -> Result<Self, &'static str> {
        shape(self.d, self.ctx)?;
        if !(1..=MAX_LAYERS).contains(&self.layers) {
            return Err("invalid layer count");
        }
        if self.file_bytes() > MAX_FILE {
            return Err("checkpoint exceeds budget");
        }
        Ok(self)
    }
    fn file_bytes(self) -> usize {
        let d = self.d;
        // Header + embedding + four gains per layer + all pack5 rows + final gain.
        24 + VOCAB * d * 4
            + self.layers * (16 + 8 * d * d.div_ceil(5) + d * (2 * d).div_ceil(5))
            + 4
            + VOCAB * d.div_ceil(5)
    }
}
fn word(r: &mut impl Read) -> Result<u32, Box<dyn std::error::Error>> {
    let mut b = [0; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}
fn header(r: &mut impl Read) -> Result<Config, Box<dyn std::error::Error>> {
    let mut magic = [0; 8];
    r.read_exact(&mut magic)?;
    if &magic != MAGIC {
        return Err("invalid checkpoint magic/version".into());
    }
    let c = Config {
        d: word(r)? as usize,
        ctx: word(r)? as usize,
        layers: word(r)? as usize,
    };
    if word(r)? as usize != VOCAB {
        return Err("invalid vocabulary".into());
    }
    Ok(c.validate()?)
}
fn validate_codes(codes: &[u8], rows: usize, cols: usize) -> bool {
    let stride = cols.div_ceil(5);
    codes.len() == rows * stride
        && codes.chunks_exact(stride).all(|row| {
            if row.iter().any(|&c| c >= 243) {
                return false;
            }
            let n = cols % 5;
            if n == 0 {
                return true;
            }
            let mut q = row[stride - 1];
            for _ in 0..n {
                q /= 3;
            }
            for _ in n..5 {
                if q % 3 != 1 {
                    return false;
                }
                q /= 3;
            }
            true
        })
}
fn matrix(
    r: &mut impl Read,
    rows: usize,
    cols: usize,
) -> Result<Matrix, Box<dyn std::error::Error>> {
    let gain = f32::from_bits(word(r)?);
    if !gain.is_finite() || gain <= 0. || gain > 4. {
        return Err("invalid matrix gain".into());
    }
    let mut codes = vec![0; rows * cols.div_ceil(5)];
    r.read_exact(&mut codes)?;
    if !validate_codes(&codes, rows, cols) {
        return Err("invalid ternary code/padding".into());
    }
    Ok(Matrix {
        rows,
        cols,
        codes,
        gain,
    })
}
fn write_matrix(w: &mut impl Write, m: &Matrix) -> io::Result<()> {
    w.write_all(&m.gain.to_le_bytes())?;
    w.write_all(&m.codes)
}
// Deterministic untrained fixture; serializes real numeric tensors, not a seed-only format.
fn fixture(mut w: impl Write, c: Config) -> Result<(), Box<dyn std::error::Error>> {
    let c = c.validate()?;
    let d = c.d;
    w.write_all(MAGIC)?;
    for n in [d, c.ctx, c.layers, VOCAB] {
        w.write_all(&(n as u32).to_le_bytes())?;
    }
    let mut seed = SEED;
    for _ in 0..VOCAB * d {
        // Mixed signed f32 embeddings, deliberately untrained.
        let x = (i32::from(digit(&mut seed)) - 1) as f32 * 0.5;
        w.write_all(&x.to_le_bytes())?;
    }
    for _ in 0..c.layers {
        for (rows, cols) in [(3 * d, d), (d, d), (4 * d, d), (d, 2 * d)] {
            write_matrix(&mut w, &Matrix::new(rows, cols, &mut seed))?;
        }
    }
    write_matrix(&mut w, &Matrix::new(VOCAB, d, &mut seed))?;
    w.flush()?;
    Ok(())
}
struct Model {
    c: Config,
    pos: usize,
    poisoned: bool,
    embeddings: Vec<f32>,
    layers: Vec<Block>,
    output: Matrix,
    project: Projection,
    norm: Vec<f32>,
    logits: Vec<f32>,
}
impl Model {
    fn load(
        mut r: impl Read,
        mode: &'static str,
        i8_cache: bool,
    ) -> Result<Self, Box<dyn std::error::Error>> {
        let c = header(&mut r)?;
        let d = c.d;
        let mut embeddings = Vec::with_capacity(VOCAB * d);
        for _ in 0..VOCAB * d {
            let x = f32::from_bits(word(&mut r)?);
            if !x.is_finite() || x.abs() > 1000. {
                return Err("invalid embedding".into());
            }
            embeddings.push(x);
        }
        let mut layers = Vec::with_capacity(c.layers);
        for _ in 0..c.layers {
            let m = [
                matrix(&mut r, 3 * d, d)?,
                matrix(&mut r, d, d)?,
                matrix(&mut r, 4 * d, d)?,
                matrix(&mut r, d, 2 * d)?,
            ];
            layers.push(Block::from_matrices(d, c.ctx, mode, m, i8_cache)?);
        }
        let output = matrix(&mut r, VOCAB, d)?;
        let mut extra = [0; 1];
        if r.read(&mut extra)? != 0 {
            return Err("trailing checkpoint data".into());
        }
        Ok(Self {
            c,
            pos: 0,
            poisoned: false,
            embeddings,
            layers,
            output,
            project: Projection::with_rows(d, mode, VOCAB),
            norm: vec![0.; d],
            logits: vec![0.; VOCAB],
        })
    }
    fn step(&mut self, token: usize) -> Result<&[f32], &'static str> {
        if self.poisoned {
            return Err("model session poisoned");
        }
        if self.pos >= self.c.ctx || token >= VOCAB {
            return Err("invalid token or exhausted context");
        }
        // A downstream numerical failure could leave some layer caches ahead.
        // Mark the session unusable until the whole step succeeds.
        self.poisoned = true;
        let mut x = &self.embeddings[token * self.c.d..(token + 1) * self.c.d];
        for layer in &mut self.layers {
            x = layer.step(x)?;
        }
        rms(x, &mut self.norm);
        self.project
            .eval(&self.output, &self.norm, &mut self.logits);
        if self.logits.iter().any(|v| !v.is_finite()) {
            return Err("nonfinite logits");
        }
        self.pos += 1;
        self.poisoned = false;
        Ok(&self.logits)
    }
    fn greedy(y: &[f32]) -> usize {
        // Stable lowest-id tie break, no BOS generation.
        let mut best = 0;
        for i in 1..VOCAB {
            if i != BOS && y[i] > y[best] {
                best = i;
            }
        }
        best
    }
    fn generate(
        &mut self,
        prompt: &str,
        count: usize,
        mut sink: impl Write,
    ) -> Result<usize, Box<dyn std::error::Error>> {
        // UTF-8 byte tokenizer with explicit BOS and EOS. Generation returns
        // raw bytes; they may not form valid UTF-8.
        if self.pos != 0
            || count == 0
            || prompt
                .len()
                .checked_add(count)
                .is_none_or(|n| n > self.c.ctx)
        {
            return Err("prompt + generation exceeds context or invalid session".into());
        }
        let mut token = Self::greedy(self.step(BOS)?);
        for b in prompt.bytes() {
            token = Self::greedy(self.step(b as usize)?);
        }
        let mut generated = 0;
        for i in 0..count {
            if token == EOS {
                break;
            }
            sink.write_all(&[token as u8])?;
            generated += 1;
            if i + 1 < count {
                token = Self::greedy(self.step(token)?);
            }
        }
        sink.flush()?;
        Ok(generated)
    }
    fn bytes(&self) -> (usize, usize, usize) {
        let weights = self.embeddings.capacity() * 4
            + self.output.codes.capacity()
            + self.layers.iter().map(|b| b.weight_bytes()).sum::<usize>();
        let kv = self.layers.iter().map(|b| b.cache_bytes()).sum();
        let scratch = self.layers.iter().map(|b| b.scratch_bytes()).sum::<usize>()
            + self.project.bytes()
            + (self.norm.capacity() + self.logits.capacity()) * 4;
        (weights, kv, scratch)
    }
}
pub(super) fn cli(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    if args.first().map(String::as_str) == Some("make") && args.len() == 5 {
        let c = Config {
            d: args[2].parse()?,
            ctx: args[3].parse()?,
            layers: args[4].parse()?,
        }
        .validate()?;
        fixture(BufWriter::new(File::create(&args[1])?), c)?;
        eprintln!("checkpoint_bytes={}", c.file_bytes());
        return Ok(());
    }
    if args.len() < 5 {
        return Err("model make FILE DIM CONTEXT LAYERS | score FILE scalar|auto f32|i8 STEPS | generate FILE scalar|auto f32|i8 PROMPT COUNT".into());
    }
    let mode = match args[2].as_str() {
        "scalar" => "scalar",
        "auto" => auto(),
        _ => return Err("invalid mode".into()),
    };
    let quant = match args[3].as_str() {
        "f32" => false,
        "i8" => true,
        _ => return Err("invalid cache format".into()),
    };
    let f = File::open(&args[1])?;
    if f.metadata()?.len() > MAX_FILE as u64 {
        return Err("checkpoint exceeds budget".into());
    }
    let mut m = Model::load(BufReader::new(f), mode, quant)?;
    let mut out = BufWriter::new(io::stdout().lock());
    let start = Instant::now();
    let actual = match args[0].as_str() {
        "score" if args.len() == 5 => {
            let n: usize = args[4].parse()?;
            if !(1..=m.c.ctx).contains(&n) {
                return Err("invalid score steps".into());
            }
            for i in 0..n {
                let id = if i == 0 { BOS } else { (i * 37 + 17) % 256 };
                for &y in m.step(id)? {
                    out.write_all(&y.to_le_bytes())?;
                }
            }
            out.flush()?;
            n
        }
        "generate" if args.len() == 6 => m.generate(&args[4], args[5].parse()?, &mut out)?,
        _ => return Err("invalid model command".into()),
    };
    let (weights, kv, scratch) = m.bytes();
    eprintln!(
        "mode={mode} cache={} steps={} generated_or_scored={} weight_bytes={weights} kv_bytes={kv} scratch_bytes={scratch} execution_ns={}",
        args[3],
        m.pos,
        actual,
        start.elapsed().as_nanos()
    );
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        if let Some(line) = status.lines().find(|s| s.starts_with("VmHWM:")) {
            if let Some(kib) = line.split_whitespace().nth(1) {
                eprintln!("peak_rss_kib={kib}");
            }
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    fn data(c: Config) -> Vec<u8> {
        let mut b = Vec::new();
        fixture(&mut b, c).unwrap();
        assert_eq!(b.len(), c.file_bytes());
        b
    }
    #[test]
    fn checkpoint_and_float_simd_match() {
        let c = Config {
            d: 64,
            ctx: 12,
            layers: 3,
        };
        let bytes = data(c);
        let mut a = Model::load(bytes.as_slice(), "scalar", false).unwrap();
        let mut b = Model::load(bytes.as_slice(), auto(), false).unwrap();
        let caps = b.bytes();
        for i in 0..12 {
            let id = (i * 17) % VOCAB;
            assert_eq!(a.step(id).unwrap(), b.step(id).unwrap());
            assert_eq!(caps, b.bytes());
        }
        assert!(a.step(0).is_err());
        assert_eq!(a.pos, 12);
    }
    #[test]
    fn malformed_checkpoint_rejected() {
        let c = Config {
            d: 8,
            ctx: 2,
            layers: 1,
        };
        let good = data(c);
        for n in 0..good.len() {
            assert!(Model::load(&good[..n], "scalar", false).is_err());
        }
        for (idx, val) in [
            (0, 0),
            (8, 255),
            (13, 255),
            (16, 9),
            (20, 0),
            (24 + VOCAB * 8 * 4 + 4, 243),
        ] {
            let mut bad = good.clone();
            bad[idx] = val;
            assert!(
                Model::load(bad.as_slice(), "scalar", false).is_err(),
                "idx={idx}"
            );
        }
        let mut bad = good.clone();
        bad[24..28].copy_from_slice(&f32::NAN.to_le_bytes());
        assert!(Model::load(bad.as_slice(), "scalar", false).is_err());
        let first = 24 + VOCAB * 8 * 4;
        let mut bad = good.clone();
        bad[first..first + 4].copy_from_slice(&0f32.to_le_bytes());
        assert!(Model::load(bad.as_slice(), "scalar", false).is_err());
        let mut bad = good.clone();
        bad[first + 5] = 0;
        assert!(Model::load(bad.as_slice(), "scalar", false).is_err());
        let mut bad = good;
        bad.push(0);
        assert!(Model::load(bad.as_slice(), "scalar", false).is_err());
    }
    #[test]
    fn constructive_identity_layers_and_readout_oracle() {
        // Manually serialized checkpoint: zero projections make two decoder
        // layers identity; the final head has +1 and -1 rows.
        let c = Config {
            d: 8,
            ctx: 4,
            layers: 2,
        };
        let mut raw = MAGIC.to_vec();
        for n in [8u32, 4, 2, VOCAB as u32] {
            raw.extend(n.to_le_bytes());
        }
        for id in 0..VOCAB {
            for _ in 0..8 {
                let x = if id == BOS || id == 0 {
                    0.5f32
                } else {
                    -0.5f32
                };
                raw.extend(x.to_le_bytes());
            }
        }
        for _ in 0..2 {
            for (rows, cols) in [(24usize, 8usize), (8, 8), (32, 8), (8, 16)] {
                raw.extend(1f32.to_le_bytes());
                raw.extend(vec![121; rows * cols.div_ceil(5)]);
            }
        }
        raw.extend(1f32.to_le_bytes());
        raw.extend([242, 134, 0, 108]);
        raw.extend(vec![121; (VOCAB - 2) * 2]);
        assert_eq!(raw.len(), c.file_bytes());
        let mut m = Model::load(raw.as_slice(), "scalar", false).unwrap();
        let expected = 8f32.sqrt() * (0.5f32 / (0.25f32 + 1e-5).sqrt());
        let logits = m.step(BOS).unwrap();
        assert!((logits[0] - expected).abs() < 1e-5);
        assert!((logits[1] + expected).abs() < 1e-5);
        assert!(logits[2..].iter().all(|&v| v == 0.));
        assert_eq!(Model::greedy(logits), 0);
        assert_eq!(Model::greedy(m.step(1).unwrap()), 1);
        let mut m = Model::load(raw.as_slice(), auto(), false).unwrap();
        let mut bytes = Vec::new();
        assert_eq!(m.generate("A", 3, &mut bytes).unwrap(), 3);
        assert_eq!(bytes, [1, 1, 1]);
    }
    #[test]
    fn deterministic_generation_and_context() {
        let c = Config {
            d: 32,
            ctx: 16,
            layers: 2,
        };
        let bytes = data(c);
        let mut a = Model::load(bytes.as_slice(), "scalar", false).unwrap();
        let mut b = Model::load(bytes.as_slice(), auto(), false).unwrap();
        let mut x = Vec::new();
        let mut y = Vec::new();
        assert!(a.generate("1234567890123456", 1, &mut x).is_err());
        assert_eq!(a.pos, 0);
        assert_eq!(
            a.generate("hi", 8, &mut x).unwrap(),
            b.generate("hi", 8, &mut y).unwrap()
        );
        assert_eq!(x, y);
        assert!(!x.is_empty());
    }
    #[test]
    fn i8_cache_payload_and_finite_results() {
        let c = Config {
            d: 64,
            ctx: 8,
            layers: 2,
        };
        let bytes = data(c);
        let mut a = Model::load(bytes.as_slice(), "scalar", true).unwrap();
        let mut b = Model::load(bytes.as_slice(), auto(), true).unwrap();
        assert_eq!(a.bytes().1, 2 * 8 * (2 * 64 + 8));
        for t in 0..8 {
            assert_eq!(a.step(t).unwrap(), b.step(t).unwrap());
        }
        let mut m = Model::load(bytes.as_slice(), "scalar", false).unwrap();
        assert!(m.step(VOCAB).is_err());
        assert_eq!(m.pos, 0);
        // Poisoning prevents reuse if a hypothetical layer error causes skew.
        m.layers[1].pos = m.c.ctx;
        assert!(m.step(1).is_err());
        assert!(m.poisoned);
        assert!(m.step(1).is_err());
    }
}
