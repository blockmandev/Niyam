// AI10 native experimental checkpoint and multi-layer inference.
// No external formats or real checkpoint compatibility is claimed.
#![forbid(unsafe_code)]
use super::{Block, EPS, HEADS, Matrix, Projection, SEED, auto, digit, report_peak_rss, rms, shape};
use std::{
    fs::File,
    io::{self, BufReader, BufWriter, Read, Write},
    time::Instant,
};

// Fixed 8-byte binary header signature for synthetic v1 checkpoints.
// Topic: ternary model inference
const MAGIC: &[u8; 8] = b"NYMMDL01";
// Byte-level vocabulary size: 0..=255 raw bytes plus BOS (256) and EOS (257).
// Topic: ternary model inference
const VOCAB: usize = 258;
// Beginning-of-sequence token ID excluded from greedy emission.
// Topic: ternary model inference
const BOS: usize = 256;
// End-of-sequence token ID terminating greedy generation.
// Topic: ternary model inference
const EOS: usize = 257;
// Maximum admitted decoder block layers per synthetic checkpoint.
// Topic: ternary model inference
const MAX_LAYERS: usize = 8;
// Maximum admitted checkpoint byte length enforced before full deserialization.
// Topic: ternary model inference
const MAX_FILE: usize = 32 * 1024 * 1024;
// Upper bound on warm benchmark warmup iterations for bounded CLI execution.
// Topic: ternary model inference
const MAX_BENCH_WARMUP: usize = 32;
// Upper bound on warm benchmark timed samples for bounded CLI execution.
// Topic: ternary model inference
const MAX_BENCH_SAMPLES: usize = 1000;

// Validated checkpoint header dimensions (`d`, `ctx`, `layers`).
// Topic: ternary model inference
#[derive(Clone, Copy)]
struct Config {
    d: usize,
    ctx: usize,
    layers: usize,
}
impl Config {
    // Validates dimension, context, layer count, and exact serialized file-size budget.
    // Topic: ternary model inference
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
    // Computes the exact serialized byte length of a `NYMMDL01` checkpoint for this config.
    // Topic: ternary model inference
    fn file_bytes(self) -> usize {
        let d = self.d;
        // Header + embedding + four gains per layer + all pack5 rows + final gain.
        24 + VOCAB * d * 4
            + self.layers * (16 + 8 * d * d.div_ceil(5) + d * (2 * d).div_ceil(5))
            + 4
            + VOCAB * d.div_ceil(5)
    }
}
// Reads one little-endian 32-bit unsigned word from a checkpoint stream.
// Topic: ternary model inference
fn word(r: &mut impl Read) -> Result<u32, Box<dyn std::error::Error>> {
    let mut b = [0; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}
// Reads and validates the 24-byte `NYMMDL01` checkpoint header and vocabulary bound.
// Topic: ternary model inference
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
// Validates dense pack5 code ranges (`0..242`) and canonical zero (trit `1`) tail padding.
// Topic: ternary model inference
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
// Reads and validates one matrix gain (`0 < gain <= 4.0`, finite) and its packed 5-trit payload.
// Topic: ternary model inference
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
// Serializes one matrix gain and packed 5-trit weight payload to `w`.
// Topic: ternary model inference
fn write_matrix(w: &mut impl Write, m: &Matrix) -> io::Result<()> {
    w.write_all(&m.gain.to_le_bytes())?;
    w.write_all(&m.codes)
}
// Deterministic untrained fixture; serializes real numeric tensors, not a seed-only format.
// Topic: ternary model inference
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
// Returns the deterministic token ID evaluated at step index `i` during checkpoint scoring.
// Topic: ternary model inference
fn score_token(i: usize) -> usize {
    if i == 0 { BOS } else { (i * 37 + 17) % 256 }
}
// Computes a 64-bit FNV-1a digest over little-endian `f32` logit bytes for bitwise parity checks.
// Topic: ternary model inference
fn fnv1a_f32_slice(vals: &[f32]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &v in vals {
        for b in v.to_le_bytes() {
            hash ^= u64::from(b);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    hash
}
// Reads validated finite bounded embeddings (`|x| <= 1000.0`) from a checkpoint stream.
// Topic: ternary model inference
fn read_embeddings(
    r: &mut impl Read,
    d: usize,
) -> Result<Vec<f32>, Box<dyn std::error::Error>> {
    let mut embeddings = Vec::with_capacity(VOCAB * d);
    for _ in 0..VOCAB * d {
        let x = f32::from_bits(word(r)?);
        if !x.is_finite() || x.abs() > 1000. {
            return Err("invalid embedding".into());
        }
        embeddings.push(x);
    }
    Ok(embeddings)
}
// Loaded multi-layer synthetic ternary decoder session with strict layer-position alignment.
// Topic: ternary model inference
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
    // Deserializes and validates a full `NYMMDL01` checkpoint, rejecting trailing bytes.
    // Topic: ternary model inference
    fn load(
        mut r: impl Read,
        mode: &'static str,
        i8_cache: bool,
    ) -> Result<Self, Box<dyn std::error::Error>> {
        let c = header(&mut r)?;
        let d = c.d;
        let embeddings = read_embeddings(&mut r, d)?;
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
    // Resets session position, poison flag, KV caches, and decode timers without reallocating.
    // Topic: ternary model inference
    fn reset(&mut self) {
        self.pos = 0;
        self.poisoned = false;
        self.project.reset_timings();
        for layer in &mut self.layers {
            layer.reset();
        }
    }
    // Sums cumulative activation-quantization and layout-refresh nanoseconds across all projections.
    // Topic: ternary model inference
    fn decode_ns(&self) -> u128 {
        self.layers
            .iter()
            .fold(self.project.decode_ns, |acc, b| acc.saturating_add(b.decode_ns()))
    }
    // Advances the session by one token; fails closed and poisons the session on any skew or error.
    // Topic: ternary model inference
    fn step(&mut self, token: usize) -> Result<&[f32], &'static str> {
        if self.poisoned {
            return Err("model session poisoned");
        }
        if self.pos >= self.c.ctx || token >= VOCAB {
            return Err("invalid token or exhausted context");
        }
        // A downstream numerical failure or skewed layer leaves caches misaligned.
        // Mark the session poisoned until every layer and the readout succeed.
        self.poisoned = true;
        let expected_pos = self.pos;
        let mut x = &self.embeddings[token * self.c.d..(token + 1) * self.c.d];
        for layer in &mut self.layers {
            if layer.pos != expected_pos {
                return Err("layer position skew");
            }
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
    // Picks the highest-scoring non-BOS token ID using stable lowest-ID tie breaking.
    // Topic: ternary model inference
    fn greedy(y: &[f32]) -> usize {
        let mut best = 0;
        for i in 1..VOCAB {
            if i != BOS && y[i] > y[best] {
                best = i;
            }
        }
        best
    }
    // Runs deterministic greedy byte generation starting from BOS + UTF-8 prompt bytes.
    // Topic: ternary model inference
    fn generate(
        &mut self,
        prompt: &str,
        count: usize,
        mut sink: impl Write,
    ) -> Result<usize, Box<dyn std::error::Error>> {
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
    // Reports `(weight_bytes, kv_bytes, scratch_bytes)` allocated across embeddings, layers, and head.
    // Topic: ternary model inference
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

// Explicit unpacked `{-1, 0, +1}` integer weight matrix used by the independent checkpoint oracle.
// Topic: ternary model oracle
struct UnpackedMatrix {
    rows: usize,
    cols: usize,
    weights: Vec<i8>,
    gain: f32,
}
impl UnpackedMatrix {
    // Unpacks a validated packed 5-trit matrix into explicit `{-1, 0, +1}` `i8` entries.
    // Topic: ternary model oracle
    fn from_packed(m: &Matrix) -> Result<Self, &'static str> {
        if !validate_codes(&m.codes, m.rows, m.cols) {
            return Err("oracle invalid pack5 codes or padding");
        }
        let stride = m.cols.div_ceil(5);
        let mut weights = Vec::with_capacity(m.rows * m.cols);
        for row in m.codes.chunks_exact(stride) {
            for col in 0..m.cols {
                let mut q = row[col / 5];
                for _ in 0..(col % 5) {
                    q /= 3;
                }
                weights.push((q % 3) as i8 - 1);
            }
        }
        Ok(Self {
            rows: m.rows,
            cols: m.cols,
            weights,
            gain: m.gain,
        })
    }
    // Evaluates quantized activation matvec with checked `i32` arithmetic over unpacked `{-1, 0, +1}` weights.
    // Topic: ternary model oracle
    fn project(&self, x: &[f32]) -> Result<Vec<f32>, &'static str> {
        if x.len() != self.cols {
            return Err("oracle activation width mismatch");
        }
        let peak = x.iter().map(|v| v.abs()).fold(0.0f32, f32::max);
        let scale = if peak == 0.0 {
            1.0
        } else {
            (peak / 127.0).max(f32::MIN_POSITIVE)
        };
        let quant: Vec<i32> = x
            .iter()
            .map(|v| (v / scale).round().clamp(-127.0, 127.0) as i32)
            .collect();
        let factor = (scale / (self.cols as f32).sqrt()) * self.gain;
        let mut out = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            let mut acc = 0i32;
            let row = &self.weights[r * self.cols..(r + 1) * self.cols];
            for (&w, &q) in row.iter().zip(&quant) {
                let term = i32::from(w).checked_mul(q).ok_or("oracle mul overflow")?;
                acc = acc.checked_add(term).ok_or("oracle add overflow")?;
            }
            out.push(acc as f32 * factor);
        }
        Ok(out)
    }
}
// Unpacked four-projection decoder block for the independent no-cache checkpoint oracle.
// Topic: ternary model oracle
struct UnpackedLayer {
    qkv: UnpackedMatrix,
    o: UnpackedMatrix,
    gate_up: UnpackedMatrix,
    down: UnpackedMatrix,
}
// Independent RMSNorm helper for the no-cache multi-layer checkpoint oracle.
// Topic: ternary model oracle
fn oracle_rms(x: &[f32]) -> Vec<f32> {
    let sum: f32 = x.iter().map(|&v| v * v).sum();
    let scale = (sum / x.len() as f32 + EPS).sqrt().recip();
    x.iter().map(|&v| v * scale).collect()
}
// Independent RoPE helper applying trigonometric rotation pairs directly at position `p`.
// Topic: ternary model oracle
fn oracle_rotate(x: &mut [f32], p: usize) {
    let h = x.len() / HEADS;
    for head in 0..HEADS {
        for i in 0..h / 2 {
            let angle = p as f32 * 10000f32.powf(-((2 * i) as f32) / h as f32);
            let (c, s) = (angle.cos(), angle.sin());
            let j = head * h + 2 * i;
            let (a, b) = (x[j], x[j + 1]);
            x[j] = a * c - b * s;
            x[j + 1] = a * s + b * c;
        }
    }
}
// Computes causal multi-head attention output for position `p` from recomputed prefix keys/values.
// Topic: ternary model oracle
fn oracle_attend(d: usize, p: usize, q: &[f32], keys: &[Vec<f32>], vals: &[Vec<f32>]) -> Vec<f32> {
    let h = d / HEADS;
    let mut attn = vec![0.0f32; d];
    for head in 0..HEADS {
        let start = head * h;
        let end = start + h;
        let mut scores = Vec::with_capacity(p + 1);
        for k in &keys[..=p] {
            let sum: f32 = (start..end).map(|i| q[i] * k[i]).sum();
            scores.push(sum / (h as f32).sqrt());
        }
        let max = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exp: Vec<f32> = scores.iter().map(|&s| (s - max).exp()).collect();
        let denom: f32 = exp.iter().sum();
        for i in start..end {
            attn[i] = (0..=p).map(|t| (exp[t] / denom) * vals[t][i]).sum();
        }
    }
    attn
}
// Independent no-cache multi-layer checkpoint oracle using unpacked `{-1, 0, +1}` integer matvec.
// Topic: ternary model oracle
struct UnpackedModel {
    c: Config,
    embeddings: Vec<f32>,
    layers: Vec<UnpackedLayer>,
    output: UnpackedMatrix,
}
impl UnpackedModel {
    // Loads a `NYMMDL01` checkpoint and unpacks every matrix into explicit `{-1, 0, +1}` weights.
    // Topic: ternary model oracle
    fn load(mut r: impl Read) -> Result<Self, Box<dyn std::error::Error>> {
        let c = header(&mut r)?;
        let d = c.d;
        let embeddings = read_embeddings(&mut r, d)?;
        let mut layers = Vec::with_capacity(c.layers);
        for _ in 0..c.layers {
            layers.push(UnpackedLayer {
                qkv: UnpackedMatrix::from_packed(&matrix(&mut r, 3 * d, d)?)?,
                o: UnpackedMatrix::from_packed(&matrix(&mut r, d, d)?)?,
                gate_up: UnpackedMatrix::from_packed(&matrix(&mut r, 4 * d, d)?)?,
                down: UnpackedMatrix::from_packed(&matrix(&mut r, d, 2 * d)?)?,
            });
        }
        let output = UnpackedMatrix::from_packed(&matrix(&mut r, VOCAB, d)?)?;
        let mut extra = [0; 1];
        if r.read(&mut extra)? != 0 {
            return Err("trailing checkpoint data".into());
        }
        Ok(Self {
            c,
            embeddings,
            layers,
            output,
        })
    }
    // Evaluates one prefix `tokens[0..=t]` from scratch without persistent KV cache and returns final logits.
    // Topic: ternary model oracle
    fn eval_prefix(&self, tokens: &[usize]) -> Result<Vec<f32>, &'static str> {
        let d = self.c.d;
        if tokens.is_empty() || tokens.len() > self.c.ctx {
            return Err("oracle invalid prefix length");
        }
        let mut hidden: Vec<Vec<f32>> = tokens
            .iter()
            .map(|&tok| {
                if tok >= VOCAB {
                    return Err("oracle invalid token");
                }
                Ok(self.embeddings[tok * d..(tok + 1) * d].to_vec())
            })
            .collect::<Result<_, _>>()?;
        for layer in &self.layers {
            let mut qs = Vec::with_capacity(hidden.len());
            let mut ks = Vec::with_capacity(hidden.len());
            let mut vs = Vec::with_capacity(hidden.len());
            for (p, x) in hidden.iter().enumerate() {
                let qkv = layer.qkv.project(&oracle_rms(x))?;
                let mut q = qkv[..d].to_vec();
                let mut k = qkv[d..2 * d].to_vec();
                oracle_rotate(&mut q, p);
                oracle_rotate(&mut k, p);
                qs.push(q);
                ks.push(k);
                vs.push(qkv[2 * d..].to_vec());
            }
            let mut next_hidden = Vec::with_capacity(hidden.len());
            for (p, x) in hidden.iter().enumerate() {
                let attn = oracle_attend(d, p, &qs[p], &ks, &vs);
                let out = layer.o.project(&attn)?;
                let residual: Vec<f32> = out.iter().zip(x).map(|(&a, &b)| a + b).collect();
                let gate = layer.gate_up.project(&oracle_rms(&residual))?;
                let ff: Vec<f32> = (0..2 * d)
                    .map(|i| (gate[i] / (1.0 + (-gate[i]).exp())) * gate[2 * d + i])
                    .collect();
                let down = layer.down.project(&ff)?;
                let y: Vec<f32> = down.iter().zip(&residual).map(|(&a, &b)| a + b).collect();
                if y.iter().any(|v| !v.is_finite()) {
                    return Err("oracle nonfinite hidden state");
                }
                next_hidden.push(y);
            }
            hidden = next_hidden;
        }
        let last = hidden.last().ok_or("empty oracle prefix")?;
        let logits = self.output.project(&oracle_rms(last))?;
        if logits.iter().any(|v| !v.is_finite()) {
            return Err("oracle nonfinite logits");
        }
        Ok(logits)
    }
}

// Opens a checkpoint file and rejects oversized OS metadata lengths before reading any bytes.
// Topic: ternary model inference
fn open_validated_file(path: &str) -> Result<File, Box<dyn std::error::Error>> {
    let f = File::open(path)?;
    if f.metadata()?.len() > MAX_FILE as u64 {
        return Err("checkpoint exceeds budget".into());
    }
    Ok(f)
}
// Parses CLI kernel mode (`scalar` or `auto`) and KV cache format (`f32` or `i8`).
// Topic: ternary model inference
fn parse_mode_and_cache(
    mode_arg: &str,
    cache_arg: &str,
) -> Result<(&'static str, bool), Box<dyn std::error::Error>> {
    let mode = match mode_arg {
        "scalar" => "scalar",
        "auto" => auto(),
        _ => return Err("invalid mode".into()),
    };
    let quant = match cache_arg {
        "f32" => false,
        "i8" => true,
        _ => return Err("invalid cache format".into()),
    };
    Ok((mode, quant))
}
// Handles `model make FILE DIM CONTEXT LAYERS` to write a deterministic synthetic checkpoint.
// Topic: ternary model inference
fn run_make(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    let c = Config {
        d: args[2].parse()?,
        ctx: args[3].parse()?,
        layers: args[4].parse()?,
    }
    .validate()?;
    fixture(BufWriter::new(File::create(&args[1])?), c)?;
    eprintln!("checkpoint_bytes={}", c.file_bytes());
    Ok(())
}
// Handles `model reference FILE STEPS` using the independent unpacked no-cache oracle.
// Topic: ternary model oracle
fn run_reference(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    if args.len() != 3 {
        return Err("usage: model reference FILE STEPS".into());
    }
    let steps: usize = args[2].parse()?;
    let f = open_validated_file(&args[1])?;
    let m = UnpackedModel::load(BufReader::new(f))?;
    if !(1..=m.c.ctx).contains(&steps) || m.c.d > 128 || steps > 32 {
        return Err("reference fixture bound exceeded".into());
    }
    let mut out = BufWriter::new(io::stdout().lock());
    let mut tokens = Vec::with_capacity(steps);
    let mut all_logits = Vec::with_capacity(steps * VOCAB);
    for i in 0..steps {
        tokens.push(score_token(i));
        let logits = m.eval_prefix(&tokens)?;
        all_logits.extend_from_slice(&logits);
        for &y in &logits {
            out.write_all(&y.to_le_bytes())?;
        }
    }
    out.flush()?;
    eprintln!(
        "mode=unpacked_reference steps={steps} logits_fnv1a64={:016x}",
        fnv1a_f32_slice(&all_logits)
    );
    Ok(())
}
// Runs `samples` timed warm passes, enforces bitwise logit determinism, and writes TSV rows.
// Topic: ternary model inference
fn run_bench_samples(
    m: &mut Model,
    steps: usize,
    samples: usize,
) -> Result<u64, Box<dyn std::error::Error>> {
    let mut cur_logits = Vec::with_capacity(steps * VOCAB);
    let mut ref_logits = Vec::new();
    let mut ref_digest = 0u64;
    let mut out = BufWriter::new(io::stdout().lock());
    writeln!(
        out,
        "sample\tsetup_ns\tdecode_ns\tcompute_ns\tbarrier_ns\texecution_ns\tlogits_fnv1a64"
    )?;
    for s in 1..=samples {
        let t_setup = Instant::now();
        m.reset();
        let setup_ns = t_setup.elapsed().as_nanos();
        cur_logits.clear();
        let t_fwd = Instant::now();
        for i in 0..steps {
            cur_logits.extend_from_slice(m.step(score_token(i))?);
        }
        let execution_ns = t_fwd.elapsed().as_nanos();
        let decode_ns = m.decode_ns().min(execution_ns);
        let compute_ns = execution_ns.saturating_sub(decode_ns);
        let digest = fnv1a_f32_slice(&cur_logits);
        if s == 1 {
            ref_logits.extend_from_slice(&cur_logits);
            ref_digest = digest;
        } else if cur_logits != ref_logits {
            return Err("non-deterministic sample logits".into());
        }
        writeln!(
            out,
            "{s}\t{setup_ns}\t{decode_ns}\t{compute_ns}\t0\t{execution_ns}\t{digest:016x}"
        )?;
    }
    out.flush()?;
    Ok(ref_digest)
}
// Handles `model bench FILE scalar|auto f32|i8 STEPS WARMUP SAMPLES` with phase separation and parity checks.
// Topic: ternary model inference
fn run_bench(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    if args.len() != 7 {
        return Err("usage: model bench FILE scalar|auto f32|i8 STEPS WARMUP SAMPLES".into());
    }
    let (mode, quant) = parse_mode_and_cache(&args[2], &args[3])?;
    let steps: usize = args[4].parse()?;
    let warmup: usize = args[5].parse()?;
    let samples: usize = args[6].parse()?;
    if warmup > MAX_BENCH_WARMUP || !(1..=MAX_BENCH_SAMPLES).contains(&samples) {
        return Err("invalid warmup or sample count".into());
    }
    let t_load = Instant::now();
    let f = open_validated_file(&args[1])?;
    let mut m = Model::load(BufReader::new(f), mode, quant)?;
    let cold_setup_ns = t_load.elapsed().as_nanos();
    if !(1..=m.c.ctx).contains(&steps) {
        return Err("invalid score steps".into());
    }
    for _ in 0..warmup {
        m.reset();
        for i in 0..steps {
            let _ = m.step(score_token(i))?;
        }
    }
    let ref_digest = run_bench_samples(&mut m, steps, samples)?;
    let (weights, kv, scratch) = m.bytes();
    eprintln!(
        "mode={mode} cache={} steps={steps} warmup={warmup} samples={samples} cold_setup_ns={cold_setup_ns} weight_bytes={weights} kv_bytes={kv} scratch_bytes={scratch} logits_fnv1a64={ref_digest:016x}",
        args[3]
    );
    report_peak_rss();
    Ok(())
}
// Handles `model score` and `model generate` CLI invocations with separated phase metrics and RSS.
// Topic: ternary model inference
fn run_score_or_generate(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    if args.len() < 5 {
        return Err("model make FILE DIM CONTEXT LAYERS | score FILE scalar|auto f32|i8 STEPS | generate FILE scalar|auto f32|i8 PROMPT COUNT | reference FILE STEPS | bench FILE scalar|auto f32|i8 STEPS WARMUP SAMPLES".into());
    }
    let (mode, quant) = parse_mode_and_cache(&args[2], &args[3])?;
    let t_setup = Instant::now();
    let f = open_validated_file(&args[1])?;
    let mut m = Model::load(BufReader::new(f), mode, quant)?;
    let setup_ns = t_setup.elapsed().as_nanos();
    let mut out = BufWriter::new(io::stdout().lock());
    let mut digest_hex = String::from("0000000000000000");
    let start = Instant::now();
    let actual = match args[0].as_str() {
        "score" if args.len() == 5 => {
            let n: usize = args[4].parse()?;
            if !(1..=m.c.ctx).contains(&n) {
                return Err("invalid score steps".into());
            }
            let mut all_logits = Vec::with_capacity(n * VOCAB);
            for i in 0..n {
                let y = m.step(score_token(i))?;
                all_logits.extend_from_slice(y);
                for &v in y {
                    out.write_all(&v.to_le_bytes())?;
                }
            }
            out.flush()?;
            digest_hex = format!("{:016x}", fnv1a_f32_slice(&all_logits));
            n
        }
        "generate" if args.len() == 6 => m.generate(&args[4], args[5].parse()?, &mut out)?,
        _ => return Err("invalid model command".into()),
    };
    let execution_ns = start.elapsed().as_nanos();
    let decode_ns = m.decode_ns().min(execution_ns);
    let compute_ns = execution_ns.saturating_sub(decode_ns);
    let (weights, kv, scratch) = m.bytes();
    eprintln!(
        "mode={mode} cache={} steps={} generated_or_scored={actual} weight_bytes={weights} kv_bytes={kv} scratch_bytes={scratch} setup_ns={setup_ns} decode_ns={decode_ns} compute_ns={compute_ns} barrier_ns=0 execution_ns={execution_ns} logits_fnv1a64={digest_hex}",
        args[3],
        m.pos
    );
    report_peak_rss();
    Ok(())
}
// Dispatches `model` CLI subcommands (`make`, `reference`, `bench`, `score`, `generate`).
// Topic: ternary model inference
pub(super) fn cli(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    match args.first().map(String::as_str) {
        Some("make") if args.len() == 5 => run_make(args),
        Some("reference") => run_reference(args),
        Some("bench") => run_bench(args),
        _ => run_score_or_generate(args),
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    // Serializes an in-memory synthetic checkpoint fixture and checks exact byte length.
    // Topic: tests
    fn data(c: Config) -> Vec<u8> {
        let mut b = Vec::new();
        fixture(&mut b, c).unwrap();
        assert_eq!(b.len(), c.file_bytes());
        b
    }
    // Verifies scalar and auto SIMD float scoring match bitwise with fixed capacity and reject context overflow.
    // Topic: tests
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
    // Verifies truncated prefixes, bad header/magic/shape/vocab, NaN embeddings, invalid gains/codes/padding, and trailing data fail closed.
    // Topic: tests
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
    // Verifies a constructive two-layer identity checkpoint with known +1/-1 readout rows matches analytic logits.
    // Topic: tests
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
    // Verifies deterministic greedy generation parity between scalar and auto and context overflow rejection.
    // Topic: tests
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
    // Verifies I8 cache payload bounds, scalar/auto exact equality, and invalid token rejection.
    // Topic: tests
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
    }
    // Verifies both mid-context and full-context layer-position skew fail closed and poison the session.
    // Topic: tests
    #[test]
    fn layer_position_skew_poisons_session() {
        let c = Config {
            d: 32,
            ctx: 8,
            layers: 2,
        };
        let bytes = data(c);
        for i8_cache in [false, true] {
            for skewed_pos in [1usize, c.ctx] {
                let mut m = Model::load(bytes.as_slice(), "scalar", i8_cache).unwrap();
                m.layers[1].pos = skewed_pos;
                assert_eq!(m.step(1), Err("layer position skew"));
                assert!(m.poisoned);
                assert_eq!(m.step(0), Err("model session poisoned"));
            }
        }
    }
    // Verifies the independent unpacked no-cache multi-layer oracle matches cached scalar and auto scoring.
    // Topic: tests
    #[test]
    fn unpacked_reference_matches_scalar_and_auto() {
        for (d, ctx, layers) in [(8usize, 4usize, 2usize), (24, 4, 2)] {
            let bytes = data(Config { d, ctx, layers });
            let oracle = UnpackedModel::load(bytes.as_slice()).unwrap();
            let mut scalar = Model::load(bytes.as_slice(), "scalar", false).unwrap();
            let mut simd = Model::load(bytes.as_slice(), auto(), false).unwrap();
            let mut tokens = Vec::new();
            for i in 0..ctx {
                let tok = score_token(i);
                tokens.push(tok);
                let expected = oracle.eval_prefix(&tokens).unwrap();
                let got_scalar = scalar.step(tok).unwrap();
                let got_simd = simd.step(tok).unwrap();
                assert_eq!(got_scalar, got_simd);
                assert!(
                    got_scalar
                        .iter()
                        .zip(&expected)
                        .all(|(a, b)| (a - b).abs() <= 1e-5),
                    "d={d} step={i}"
                );
            }
            scalar.reset();
            let rerun = scalar.step(score_token(0)).unwrap().to_vec();
            simd.reset();
            assert_eq!(rerun, simd.step(score_token(0)).unwrap());
        }
    }
    // Verifies all invalid 5-trit codes (243..=255), invalid gains, and nonzero padding trits fail closed.
    // Topic: tests
    #[test]
    fn rejects_all_invalid_pack5_codes_gains_and_padding() {
        let c = Config {
            d: 8,
            ctx: 2,
            layers: 1,
        };
        let good = data(c);
        let first_gain = 24 + VOCAB * 8 * 4;
        for bad_gain in [
            0.0f32,
            -0.0,
            -1.0,
            f32::NAN,
            f32::INFINITY,
            f32::NEG_INFINITY,
            4.0001,
        ] {
            let mut bad = good.clone();
            bad[first_gain..first_gain + 4].copy_from_slice(&bad_gain.to_le_bytes());
            assert!(Model::load(bad.as_slice(), "scalar", false).is_err());
        }
        for bad_code in 243u8..=255u8 {
            let mut bad = good.clone();
            bad[first_gain + 4] = bad_code;
            assert!(Model::load(bad.as_slice(), "scalar", false).is_err());
        }
        // `d = 8` (`8 % 5 = 3`): byte `first_gain + 5` holds trits 5..7 plus padding trits 3 and 4.
        for bad_tail in [0u8, 242u8, 121u8 - 27, 121u8 + 27, 121u8 - 81, 121u8 + 81] {
            let mut bad = good.clone();
            bad[first_gain + 5] = bad_tail;
            assert!(Model::load(bad.as_slice(), "scalar", false).is_err());
        }
    }
}
