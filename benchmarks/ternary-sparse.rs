// AI5 standalone lossless sparse ternary research. Linux x86-64 benchmark.
#![deny(unsafe_op_in_unsafe_fn)]
#[path = "ternary-parallel.rs"]
mod parallel;
#[path = "ternary-session.rs"]
mod session;
#[cfg(target_arch = "x86_64")]
#[allow(dead_code)]
#[path = "pack5-simd.rs"]
mod simd;
#[path = "ternary-tune.rs"]
mod tune;
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;
#[cfg(target_arch = "x86_64")]
use std::hint::black_box;
use std::{
    env, fs,
    io::{self, Read, Write},
    path::Path,
};

// Base-3 place values used to pack five ternary weights ({0, 1, 2}) into one byte.
// Topic: ternary sparse encoding
const POW: [u8; 5] = [1, 3, 9, 27, 81];
// Packed byte value representing five zero weights (1*1 + 1*3 + 1*9 + 1*27 + 1*81).
// Topic: ternary sparse encoding
const ZERO: u8 = 121;
// Builds the 128-entry split lookup table expanding packed base-3 codes to 2-bit lanes.
// Topic: ternary sparse encoding
#[cfg(target_arch = "x86_64")]
const fn table() -> [[u8; 64]; 2] {
    let mut t = [[0; 64]; 2];
    let mut b = 0;
    while b < 128 {
        let mut q = b;
        let mut d = 0;
        while d < 4 {
            t[b / 64][b % 64] |= ((q % 3) as u8) << (2 * d);
            q /= 3;
            d += 1;
        }
        b += 1;
    }
    t
}
// Precomputed split lookup table consumed by `group_eval` via AVX-512 `permutex2var`.
// Topic: ternary sparse encoding
#[cfg(target_arch = "x86_64")]
static PACKED: [[u8; 64]; 2] = table();

// Deterministic 64-bit LCG step returning the high 32 bits for synthetic fixture generation.
// Topic: ternary matvec cli
fn next(s: &mut u64) -> u32 {
    *s = s
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*s >> 32) as u32
}
// Packs a ternary row ({0, 1, 2}) into base-3 bytes of five weights each, zero-padding the tail.
// Topic: ternary sparse encoding
fn pack5(row: &[u8]) -> Vec<u8> {
    row.chunks(5)
        .map(|g| {
            POW.iter()
                .enumerate()
                .map(|(i, p)| g.get(i).copied().unwrap_or(1) * p)
                .sum()
        })
        .collect()
}
// Encodes packed base-3 groups in 64-byte tiles with a presence mask followed by non-zero bytes.
// Topic: ternary sparse encoding
fn encode_groups(row: &[u8], out: &mut Vec<u8>) {
    for g in row.chunks(64) {
        let mut mask = 0u64;
        for (i, &b) in g.iter().enumerate() {
            if b != ZERO {
                mask |= 1 << i
            }
        }
        out.extend(mask.to_le_bytes());
        out.extend(g.iter().copied().filter(|&b| b != ZERO));
    }
}
// Encodes ternary weights in 64-element tiles with a non-zero mask followed by packed sign bits.
// Topic: ternary sparse encoding
fn encode_signs(row: &[u8], out: &mut Vec<u8>) {
    for g in row.chunks(64) {
        let (mut mask, mut signs, mut n) = (0u64, 0u64, 0);
        for (i, &b) in g.iter().enumerate() {
            if b != 1 {
                mask |= 1 << i;
                signs |= u64::from(b == 2) << n;
                n += 1;
            }
        }
        out.extend(mask.to_le_bytes());
        out.extend(&signs.to_le_bytes()[..(n as usize).div_ceil(8)]);
    }
}
// Generates deterministic pack2, pack5, groups, signs, and expected output fixtures on disk.
// Topic: ternary matvec cli
fn make(rows: usize, cols: usize, zero: u32, cluster: bool, dir: &Path) {
    assert!(zero <= 100);
    let mut s = 0x4bc73b48b4ba1e87;
    let a: Vec<u8> = (0..cols).map(|_| next(&mut s) as u8).collect();
    let (mut p2, mut p5, mut sg, mut gm) = (a.clone(), a.clone(), a.clone(), a.clone());
    let mut expected = Vec::with_capacity(rows * 4);
    let mut nz = 0usize;
    let mut row = vec![1; cols];
    for _ in 0..rows {
        for tile in row.chunks_mut(64) {
            let z = cluster && next(&mut s) % 100 < zero;
            for b in tile {
                *b = if z || (!cluster && next(&mut s) % 100 < zero) {
                    1
                } else if next(&mut s) & 1 == 0 {
                    0
                } else {
                    2
                };
                nz += usize::from(*b != 1);
            }
        }
        for block in row.chunks_exact(128) {
            for j in 0..32 {
                p2.push(block[j] | block[j + 32] << 2 | block[j + 64] << 4 | block[j + 96] << 6);
            }
        }
        let packed = pack5(&row);
        p5.extend(&packed);
        encode_groups(&packed, &mut gm);
        encode_signs(&row, &mut sg);
        let y: i32 = row
            .iter()
            .zip(&a)
            .map(|(&w, &x)| (i32::from(w) - 1) * i32::from(x as i8))
            .sum();
        expected.extend(y.to_le_bytes());
    }
    for (name, b) in [
        ("pack2", p2),
        ("pack5", p5),
        ("groups", gm),
        ("signs", sg),
        ("expected", expected),
    ] {
        fs::write(dir.join(format!("{name}.bin")), b).unwrap();
    }
    println!("{nz}");
}

// Returns a bitmask with the lowest `n` bits set (handling `n == 64` without shift overflow).
// Topic: ternary sparse encoding
fn low_mask(n: usize) -> u64 {
    if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
}
// Consumes and returns exactly `n` bytes from the front of `data`, or `None` if truncated.
// Topic: ternary sparse encoding
fn take<'a>(data: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, tail) = data.split_at_checked(n)?;
    *data = tail;
    Some(head)
}
// Reads the next little-endian 64-bit tile mask from `data`, advancing the slice.
// Topic: ternary sparse encoding
fn mask(data: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take(data, 8)?.try_into().ok()?))
}
// Checks that a packed base-3 byte is in `0..243` and trailing padding trits past `rem` equal `1` (zero).
// Topic: ternary sparse encoding
pub(crate) fn is_canonical_pack5_tail(code: u8, rem: usize) -> bool {
    if code >= 243 {
        return false;
    }
    if rem == 0 || rem >= 5 {
        return true;
    }
    let mut q = code;
    for _ in 0..rem {
        q /= 3;
    }
    for _ in rem..5 {
        if q % 3 != 1 {
            return false;
        }
        q /= 3;
    }
    true
}
// Validates dense pack5 weight length, code range (`0..242`), and canonical zero padding in partial final bytes.
// Topic: ternary sparse encoding
pub(crate) fn validate_pack5_dense(w: &[u8], rows: usize, cols: usize) -> bool {
    if rows == 0 || cols == 0 {
        return false;
    }
    let stride = cols.div_ceil(5);
    let Some(expected) = rows.checked_mul(stride) else {
        return false;
    };
    if w.len() != expected {
        return false;
    }
    let rem = cols % 5;
    w.chunks_exact(stride).all(|row| {
        row.iter().all(|&b| b < 243) && (rem == 0 || is_canonical_pack5_tail(row[stride - 1], rem))
    })
}
// Validates `rows` encoded sparse tiles (`groups` or `signs`) with canonical tail-padding enforcement.
// Topic: ternary sparse encoding
fn validate_prefix(mut data: &[u8], rows: usize, cols: usize, signs: bool) -> Option<&[u8]> {
    let units = if signs { cols } else { cols.div_ceil(5) };
    let tail_rem = if signs { 0 } else { cols % 5 };
    for _ in 0..rows {
        for start in (0..units).step_by(64) {
            let tile_len = (units - start).min(64);
            let m = mask(&mut data)?;
            if m & !low_mask(tile_len) != 0 {
                return None;
            }
            let n = m.count_ones() as usize;
            let p = take(&mut data, if signs { n.div_ceil(8) } else { n })?;
            if signs {
                if n % 8 != 0 && p.last().copied()? & !(low_mask(n % 8) as u8) != 0 {
                    return None;
                }
            } else {
                if p.iter().any(|&b| b >= 243 || b == ZERO) {
                    return None;
                }
                if tail_rem != 0
                    && start + tile_len == units
                    && (m & (1u64 << (tile_len - 1))) != 0
                    && !is_canonical_pack5_tail(p.last().copied()?, tail_rem)
                {
                    return None;
                }
            }
        }
    }
    Some(data)
}
// Validates that `data` contains exactly `rows` encoded sparse tiles with no trailing bytes.
// Topic: ternary sparse encoding
#[cfg(any(target_arch = "x86_64", test))]
fn validate(data: &[u8], rows: usize, cols: usize, signs: bool) -> Option<()> {
    validate_prefix(data, rows, cols, signs)?
        .is_empty()
        .then_some(())
}

// Transposes activation bytes into 64-group AVX-512 tiles and precomputes each tile's signed sum.
// Topic: ternary matvec execution
#[cfg(target_arch = "x86_64")]
fn prepare_groups(a: &[u8]) -> Vec<([[i8; 64]; 5], i32)> {
    let groups = a.len().div_ceil(5);
    (0..groups)
        .step_by(64)
        .map(|start| {
            let t = std::array::from_fn(|d| {
                std::array::from_fn(|i| a.get((start + i) * 5 + d).copied().unwrap_or(0) as i8)
            });
            let sum = t.iter().flatten().map(|&x| i32::from(x)).sum();
            (t, sum)
        })
        .collect()
}
// Evaluates validated sparse base-3 group weights using AVX-512 expand-load and VNNI dot products.
// Topic: ternary matvec execution
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,avx512vnni,avx512vbmi,avx512vbmi2")]
unsafe fn group_eval(mut weights: &[u8], tiles: &[([[i8; 64]; 5], i32)], y: &mut [i32]) {
    // Validated masks/payload; expand-load accesses exactly popcount(mask)
    // bytes. Inactive packed groups expand to 121 (five zero weights).
    unsafe {
        let lo = _mm512_loadu_si512(PACKED[0].as_ptr().cast());
        let hi = _mm512_loadu_si512(PACKED[1].as_ptr().cast());
        let zero = _mm512_set1_epi8(ZERO as i8);
        let c122 = _mm512_set1_epi8(122);
        let c242 = _mm512_set1_epi8(242u8 as i8);
        let c170 = _mm512_set1_epi8(170u8 as i8);
        let c80 = _mm512_set1_epi8(80);
        let c161 = _mm512_set1_epi8(161u8 as i8);
        let three = _mm512_set1_epi8(3);
        let one = _mm512_set1_epi8(1);
        for out in y {
            let mut acc = _mm512_setzero_si512();
            let mut correction = 0;
            for (t, sum) in tiles {
                let m = mask(&mut weights).unwrap();
                if m == 0 {
                    continue;
                }
                let b = take(&mut weights, m.count_ones() as usize).unwrap();
                let bytes = _mm512_mask_expandloadu_epi8(zero, m, b.as_ptr().cast());
                let r = _mm512_cmpgt_epu8_mask(bytes, c122);
                let ix = _mm512_mask_sub_epi8(bytes, r, c242, bytes);
                let pack = _mm512_permutex2var_epi8(lo, ix, hi);
                let pack = _mm512_mask_sub_epi8(pack, r, c170, pack);
                macro_rules! digit {
                    ($d:literal,$code:expr) => {{
                        let a = _mm512_loadu_si512(t[$d].as_ptr().cast());
                        acc = _mm512_dpbusd_epi32(acc, $code, a);
                    }};
                }
                digit!(0, _mm512_and_si512(pack, three));
                digit!(1, _mm512_and_si512(_mm512_srli_epi16::<2>(pack), three));
                digit!(2, _mm512_and_si512(_mm512_srli_epi16::<4>(pack), three));
                digit!(3, _mm512_and_si512(_mm512_srli_epi16::<6>(pack), three));
                let fifth = _mm512_add_epi8(
                    _mm512_maskz_mov_epi8(_mm512_cmpgt_epu8_mask(bytes, c80), one),
                    _mm512_maskz_mov_epi8(_mm512_cmpgt_epu8_mask(bytes, c161), one),
                );
                digit!(4, fifth);
                correction += sum;
            }
            *out = _mm512_reduce_add_epi32(acc) - correction;
        }
        debug_assert!(weights.is_empty());
    }
}

// Packs activation bytes into zero-padded 64-byte tiles for AVX-512 sign-mask evaluation.
// Topic: ternary matvec execution
#[cfg(target_arch = "x86_64")]
fn prepare_signs(a: &[u8]) -> Vec<[u8; 64]> {
    a.chunks(64)
        .map(|g| std::array::from_fn(|i| g.get(i).copied().unwrap_or(0)))
        .collect()
}
// Evaluates validated sparse sign-encoded weights using BMI2 `pdep` and AVX-512 VNNI dot products.
// Topic: ternary matvec execution
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,avx512vnni,bmi2")]
unsafe fn sign_eval(mut weights: &[u8], tiles: &[[u8; 64]], y: &mut [i32]) {
    // Popcount determines length; PDEP maps sign bits to nonzero locations.
    // Separate positive and negative dot sums avoid negating signed i8 -128.
    unsafe {
        let zero = _mm512_setzero_si512();
        let one = _mm512_set1_epi8(1);
        for out in y {
            let mut positive = zero;
            let mut negative = zero;
            for t in tiles {
                let m = mask(&mut weights).unwrap();
                if m == 0 {
                    continue;
                }
                let bytes = take(&mut weights, (m.count_ones() as usize).div_ceil(8)).unwrap();
                let mut packed = [0; 8];
                packed[..bytes.len()].copy_from_slice(bytes);
                let p = _pdep_u64(u64::from_le_bytes(packed), m);
                let n = m ^ p;
                let a = _mm512_loadu_si512(t.as_ptr().cast());
                positive = _mm512_dpbusd_epi32(positive, _mm512_maskz_mov_epi8(p, one), a);
                negative = _mm512_dpbusd_epi32(negative, _mm512_maskz_mov_epi8(n, one), a);
            }
            *out = _mm512_reduce_add_epi32(_mm512_sub_epi32(positive, negative));
        }
        debug_assert!(weights.is_empty());
    }
}
// Reports runtime SIMD kernel availability on x86_64; always false on other targets.
// Topic: ternary matvec execution
#[cfg(target_arch = "x86_64")]
fn supported(mode: &str) -> bool {
    match mode {
        "groups" => simd::supported("packed1") && is_x86_feature_detected!("avx512vbmi2"),
        "signs" => simd::supported("vnni") && is_x86_feature_detected!("bmi2"),
        "avx2" | "vnni" | "vbmi" | "packed1" | "packed2" | "packed4" => simd::supported(mode),
        _ => false,
    }
}
// Non-x86_64 fallback reporting no SIMD kernel availability so callers stay on safe scalar paths.
// Topic: ternary matvec execution
#[cfg(not(target_arch = "x86_64"))]
fn supported(_mode: &str) -> bool {
    false
}
// Parses a required CLI argument as `usize` without panicking on missing or malformed input.
// Topic: ternary matvec cli
fn parse_usize_arg(args: &[String], index: usize, name: &'static str) -> Result<usize, &'static str> {
    args.get(index)
        .ok_or(name)?
        .parse::<usize>()
        .map_err(|_| name)
}
// Computes the conservative upper bound on stdin bytes for `stream-*` using checked arithmetic.
// Topic: ternary matvec cli
fn stream_max_bytes(rows: usize, cols: usize, tokens: usize) -> Option<usize> {
    let act_bytes = tokens.checked_mul(cols)?;
    let sign_row = cols.div_ceil(64).checked_mul(16)?;
    let group_row = cols.div_ceil(5).div_ceil(64).checked_mul(72)?;
    let row_max = sign_row.checked_add(group_row)?;
    let weight_bytes = rows.checked_mul(row_max)?;
    act_bytes.checked_add(weight_bytes)
}
// Reads stdin bounded by `max_bytes + 1` and fails closed if outside `[min_bytes, max_bytes]`.
// Topic: ternary matvec cli
fn read_bounded_stdin(min_bytes: usize, max_bytes: usize) -> Result<Vec<u8>, &'static str> {
    let limit = max_bytes.checked_add(1).ok_or("input limit overflow")?;
    let mut buf = Vec::new();
    io::stdin()
        .lock()
        .take(limit as u64)
        .read_to_end(&mut buf)
        .map_err(|_| "stdin read failed")?;
    if buf.len() < min_bytes || buf.len() > max_bytes {
        return Err("invalid input length");
    }
    Ok(buf)
}
// Emits Linux peak RSS from `/proc/self/status` when available, or `unavailable` on other OSes.
// Topic: ternary matvec cli
fn report_peak_rss() {
    if let Ok(status) = fs::read_to_string("/proc/self/status") {
        if let Some(line) = status.lines().find(|s| s.starts_with("VmHWM:")) {
            if let Some(kib) = line.split_whitespace().nth(1) {
                eprintln!("peak_rss_kib={kib}");
                return;
            }
        }
    }
    eprintln!("peak_rss_kib=unavailable");
}
// Validates `stream-*` CLI arguments, reads bounded stdin, and dispatches `session::cli`.
// Accepts any `rows` and `cols` in `1..=8192` so boundary non-128 shapes run end-to-end.
// Topic: ternary matvec cli
fn run_stream_cli(kind: &str, args: &[String]) -> Result<(), &'static str> {
    if !(6..=7).contains(&args.len()) {
        return Err("usage: stream-<mode> <rows> <cols> <tokens> <workers|auto> [cap]");
    }
    let rows = parse_usize_arg(args, 2, "invalid rows")?;
    let cols = parse_usize_arg(args, 3, "invalid cols")?;
    let tokens = parse_usize_arg(args, 4, "invalid tokens")?;
    if !(1..=8192).contains(&rows) || !(1..=8192).contains(&cols) || !(1..=128).contains(&tokens) {
        return Err("invalid stream shape");
    }
    let workers = if args[5] == "auto" {
        8
    } else {
        parse_usize_arg(args, 5, "invalid workers")?
    };
    let cap = if args.len() == 7 {
        parse_usize_arg(args, 6, "invalid cap")?
    } else {
        0
    };
    let min_bytes = tokens.checked_mul(cols).ok_or("input size overflow")?;
    let max_bytes = stream_max_bytes(rows, cols, tokens).ok_or("input limit overflow")?;
    let buf = read_bounded_stdin(min_bytes, max_bytes)?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    session::cli(kind, buf, rows, cols, tokens, workers, cap, |ys| {
        for &v in ys {
            out.write_all(&v.to_le_bytes())
                .map_err(|_| "output write failed")?;
        }
        Ok(())
    })?;
    out.flush().map_err(|_| "output flush failed")?;
    report_peak_rss();
    Ok(())
}
// Fails closed with an error line on stderr and exit code 1.
// Topic: ternary matvec cli
fn fail(prefix: &str, msg: &str) -> ! {
    eprintln!("{prefix}: {msg}");
    std::process::exit(1)
}
// Writes little-endian i32 results to stdout and optionally flushes.
// Topic: ternary matvec cli
fn write_i32_le_stdout(values: &[i32], flush: bool) -> Result<(), &'static str> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for &v in values {
        out.write_all(&v.to_le_bytes())
            .map_err(|_| "output write failed")?;
    }
    if flush {
        out.flush().map_err(|_| "output flush failed")?;
    }
    Ok(())
}
// Handles the `supported <mode>` CLI query by exiting 0 when supported and 1 otherwise.
// Topic: ternary matvec cli
fn run_supported_cli(args: &[String]) -> ! {
    let query = match args.get(2) {
        Some(q) if args.len() == 3 => q.as_str(),
        _ => fail("E_CLI", "usage: supported <mode>"),
    };
    std::process::exit(if supported(query) { 0 } else { 1 })
}
// Parses and validates `<rows>` and `<cols>` CLI arguments for fixed or flexible column layouts.
// Topic: ternary matvec cli
fn parse_shape_args(args: &[String], flexible_cols: bool) -> Result<(usize, usize), &'static str> {
    let rows = parse_usize_arg(args, 2, "invalid rows")?;
    let cols = parse_usize_arg(args, 3, "invalid cols")?;
    let valid_cols = if flexible_cols {
        (1..=8192).contains(&cols)
    } else {
        (128..=8192).contains(&cols) && cols % 128 == 0
    };
    if !(1..=8192).contains(&rows) || !valid_cols {
        return Err("invalid rows or cols");
    }
    Ok((rows, cols))
}
// Validates and executes the `make` fixture-generation CLI subcommand.
// Topic: ternary matvec cli
fn run_make_cli(args: &[String], rows: usize, cols: usize) -> Result<(), &'static str> {
    if args.len() != 7 {
        return Err("usage: make <rows> <cols> <zero_pct> <random|cluster> <dir>");
    }
    let zero: u32 = args[4].parse().map_err(|_| "invalid zero percentage")?;
    if zero > 100 {
        return Err("invalid zero percentage");
    }
    make(rows, cols, zero, args[5] == "cluster", Path::new(&args[6]));
    Ok(())
}
// Rejects unsupported non-`make`/non-`stream` CLI modes before reading stdin.
// Topic: ternary matvec cli
fn validate_cli_mode(mode: &str, is_parallel: bool) -> Result<(), &'static str> {
    let ok = mode == "tune"
        || (is_parallel && (mode == "scalar" || supported(mode)))
        || (matches!(mode, "packed1" | "groups" | "signs") && supported(mode));
    if !ok {
        return Err("unsupported mode");
    }
    Ok(())
}
// Parses worker/cap arguments, invokes `tune::run`, and writes little-endian results to stdout.
// Topic: ternary matvec cli
fn run_tune_cli(
    args: &[String],
    buf: Vec<u8>,
    rows: usize,
    cols: usize,
    reps: usize,
) -> Result<(), &'static str> {
    let workers = match args.get(5) {
        Some(s) if s == "auto" => 8,
        Some(_) => parse_usize_arg(args, 5, "invalid workers")?,
        None => return Err("missing workers"),
    };
    let cap = if args.len() >= 7 {
        parse_usize_arg(args, 6, "invalid cap")?
    } else {
        0
    };
    let result = tune::run(buf, rows, cols, reps, workers, cap)?;
    write_i32_le_stdout(&result, false)
}
// Parses worker count, runs `parallel::run_timed`, writes results to stdout, and reports phase timings and RSS.
// Topic: ternary matvec cli
fn run_parallel_cli(
    mode: &str,
    args: &[String],
    w: &[u8],
    a: &[u8],
    rows: usize,
    reps: usize,
) -> Result<(), &'static str> {
    let workers = match args.get(5) {
        Some(s) if s == "auto" => std::thread::available_parallelism()
            .map_or(1, |n| n.get())
            .min(64),
        Some(_) => parse_usize_arg(args, 5, "invalid workers")?,
        None => return Err("missing workers"),
    };
    let mut y = vec![0; rows];
    let metrics = parallel::run_timed(mode, w, a, &mut y, workers, reps)?;
    write_i32_le_stdout(&y, true)?;
    let execution_ns = metrics
        .setup_ns
        .saturating_add(metrics.decode_ns)
        .saturating_add(metrics.compute_ns)
        .saturating_add(metrics.barrier_ns);
    eprintln!(
        "selected_mode={mode} workers={workers} weight_bytes={} setup_ns={} decode_ns={} compute_ns={} barrier_ns={} execution_ns={execution_ns}",
        w.len(),
        metrics.setup_ns,
        metrics.decode_ns,
        metrics.compute_ns,
        metrics.barrier_ns
    );
    report_peak_rss();
    Ok(())
}
// Validates and executes direct single-threaded x86_64 SIMD modes (`packed1`, `groups`, `signs`).
// Topic: ternary matvec cli
#[cfg(target_arch = "x86_64")]
fn run_direct_simd_cli(
    mode: &str,
    w: &[u8],
    a: &[u8],
    rows: usize,
    cols: usize,
    reps: usize,
) -> Result<(), &'static str> {
    if mode == "packed1" {
        if !validate_pack5_dense(w, rows, cols) {
            return Err("invalid packed1 input");
        }
    } else if validate(w, rows, cols, mode == "signs").is_none() {
        return Err("invalid sparse input");
    }
    let acts: Vec<[i16; 5]> = a
        .chunks(5)
        .map(|g| std::array::from_fn(|i| i16::from(g.get(i).copied().unwrap_or(0) as i8)))
        .collect();
    let mut y = vec![0; rows];
    for _ in 0..reps {
        match mode {
            "packed1" => simd::evaluate(
                mode,
                black_box(w),
                black_box(&acts),
                black_box(&simd::Prepared::planar_only(&acts)),
                black_box(&mut y),
            ),
            "groups" => unsafe {
                group_eval(
                    black_box(w),
                    black_box(&prepare_groups(a)),
                    black_box(&mut y),
                )
            },
            "signs" => unsafe {
                sign_eval(
                    black_box(w),
                    black_box(&prepare_signs(a)),
                    black_box(&mut y),
                )
            },
            _ => return Err("unsupported mode"),
        }
        black_box(&y);
    }
    write_i32_le_stdout(&y, false)
}
// Non-x86_64 fallback rejecting direct SIMD modes cleanly.
// Topic: ternary matvec cli
#[cfg(not(target_arch = "x86_64"))]
fn run_direct_simd_cli(
    _mode: &str,
    _w: &[u8],
    _a: &[u8],
    _rows: usize,
    _cols: usize,
    _reps: usize,
) -> Result<(), &'static str> {
    Err("unsupported mode")
}
// Entry point dispatching `supported`, `make`, `stream-*`, `tune`, `parallel-*`, and direct SIMD modes.
// Topic: ternary matvec cli
fn main() {
    let args: Vec<String> = env::args().collect();
    let raw_mode = args.get(1).map_or_else(|| fail("E_CLI", "missing mode argument"), String::as_str);
    let parallel_mode = raw_mode.strip_prefix("parallel-");
    let mode = parallel_mode.unwrap_or(raw_mode);
    if mode == "supported" {
        run_supported_cli(&args);
    }
    if let Some(kind) = mode.strip_prefix("stream-") {
        if let Err(e) = run_stream_cli(kind, &args) {
            fail("E_STREAM", e);
        }
        return;
    }
    let flexible_cols = mode == "tune" || parallel_mode.is_some();
    let (rows, cols) = parse_shape_args(&args, flexible_cols).unwrap_or_else(|e| fail("E_CLI", e));
    if mode == "make" {
        run_make_cli(&args, rows, cols).unwrap_or_else(|e| fail("E_CLI", e));
        return;
    }
    validate_cli_mode(mode, parallel_mode.is_some()).unwrap_or_else(|e| fail("E_CLI", e));
    let reps = match parse_usize_arg(&args, 4, "invalid reps") {
        Ok(v) if (1..=128).contains(&v) => v,
        _ => fail("E_CLI", "invalid reps"),
    };
    // All encodings fit <= 2 bits per actual weight plus conservative tile/header overhead.
    let max = stream_max_bytes(rows, cols, 1).unwrap_or_else(|| fail("E_CLI", "input limit overflow"));
    let buf = read_bounded_stdin(cols, max).unwrap_or_else(|e| fail("E_CLI", e));
    if mode == "tune" {
        run_tune_cli(&args, buf, rows, cols, reps).unwrap_or_else(|e| fail("E_TUNE", e));
        return;
    }
    let (a, w) = buf.split_at(cols);
    let res = if parallel_mode.is_some() {
        run_parallel_cli(mode, &args, w, a, rows, reps)
    } else {
        run_direct_simd_cli(mode, w, a, rows, cols, reps)
    };
    res.unwrap_or_else(|e| fail("E_CLI", e));
}

#[cfg(test)]
mod tests {
    use super::*;
    // Verifies every base-3 group code and sign pattern round-trips losslessly through sparse encoding.
    // Topic: tests
    #[test]
    fn exhaustive_code_roundtrip() {
        // Exercise every base-3 group code, including zero 121 and a partial
        // tile, and independently reconstruct the actual encoded bytes.
        let codes: Vec<u8> = (0..243).collect();
        let mut compressed = Vec::new();
        encode_groups(&codes, &mut compressed);
        assert!(validate(&compressed, 1, codes.len() * 5, false).is_some());
        let mut stream = compressed.as_slice();
        let mut decoded = Vec::new();
        for tile in codes.chunks(64) {
            let m = mask(&mut stream).unwrap();
            for lane in 0..tile.len() {
                decoded.push(if m & (1 << lane) == 0 {
                    ZERO
                } else {
                    take(&mut stream, 1).unwrap()[0]
                });
            }
        }
        assert!(stream.is_empty());
        assert_eq!(decoded, codes);
        // Reconstruct sign bits independently, testing every ternary pattern.
        for b in 0..243u8 {
            let mut q = b;
            let row: Vec<u8> = (0..5)
                .map(|_| {
                    let t = q % 3;
                    q /= 3;
                    t
                })
                .collect();
            let mut compressed = Vec::new();
            encode_signs(&row, &mut compressed);
            let mut stream = compressed.as_slice();
            let m = mask(&mut stream).unwrap();
            let mut sign_idx = 0;
            let decoded: Vec<u8> = (0..5)
                .map(|lane| {
                    if m & (1 << lane) == 0 {
                        1
                    } else {
                        let s = (stream[sign_idx / 8] >> (sign_idx % 8)) & 1;
                        sign_idx += 1;
                        2 * s
                    }
                })
                .collect();
            assert_eq!(decoded, row);
        }
    }

    // Verifies sparse `groups` and `signs` decoders match exact reference across boundary shapes and densities.
    // Topic: tests
    #[test]
    fn signs_and_groups_match_reference() {
        for cols in [1, 5, 63, 64, 65, 319, 320, 321, 8192] {
            let a: Vec<u8> = (0..cols).map(|i| [128, 127, 0, 1, 255][i % 5]).collect();
            for density in [0, 1, 7, 64, 100] {
                let mut row: Vec<u8> = (0..cols)
                    .map(|i| {
                        if i % 100 < density {
                            if i % 2 == 0 { 0 } else { 2 }
                        } else {
                            1
                        }
                    })
                    .collect();
                // Force a fully zero tile surrounded by surviving tiles.
                if cols > 640 {
                    row[320..640].fill(1)
                }
                let ref_y: i32 = row
                    .iter()
                    .zip(&a)
                    .map(|(&w, &x)| (i32::from(w) - 1) * i32::from(x as i8))
                    .sum();
                let mut gm = Vec::new();
                encode_groups(&pack5(&row), &mut gm);
                assert!(validate(&gm, 1, cols, false).is_some());
                let mut sg = Vec::new();
                encode_signs(&row, &mut sg);
                assert!(validate(&sg, 1, cols, true).is_some());
                #[cfg(target_arch = "x86_64")]
                {
                    let mut y = [0];
                    if supported("groups") {
                        unsafe { group_eval(&gm, &prepare_groups(&a), &mut y) };
                        assert_eq!(y, [ref_y]);
                    }
                    if supported("signs") {
                        unsafe { sign_eval(&sg, &prepare_signs(&a), &mut y) };
                        assert_eq!(y, [ref_y]);
                    }
                }
                for (data, signs) in [(&gm, false), (&sg, true)] {
                    assert!(validate(&data[..data.len() - 1], 1, cols, signs).is_none());
                    let mut extra = data.clone();
                    extra.push(0);
                    assert!(validate(&extra, 1, cols, signs).is_none());
                }
            }
        }
    }
    // Rejects invalid tile masks, out-of-range pack5 codes, non-zero sign padding, and non-canonical pack5 tails.
    // Topic: tests
    #[test]
    fn reject_bad_masks_codes_sign_padding() {
        let mut invalid = 2u64.to_le_bytes().to_vec();
        invalid.push(1);
        assert!(validate(&invalid, 1, 1, true).is_none());
        let mut bad = 1u64.to_le_bytes().to_vec();
        bad.push(128);
        assert!(validate(&bad, 1, 1, true).is_none());
        for code in [121, 243, 255] {
            let mut b = 1u64.to_le_bytes().to_vec();
            b.push(code);
            assert!(validate(&b, 1, 5, false).is_none());
        }
        // Partial final 5-trit tails must carry canonical zero (trit 1) padding in dense and groups modes.
        for cols in [1usize, 2, 3, 4, 6, 129] {
            let rem = cols % 5;
            let row = vec![2u8; cols];
            let valid_dense = pack5(&row);
            assert!(validate_pack5_dense(&valid_dense, 1, cols));
            for bad_code in [0u8, 242u8] {
                let mut dense_bad = valid_dense.clone();
                *dense_bad.last_mut().unwrap() = bad_code;
                assert!(!validate_pack5_dense(&dense_bad, 1, cols));
                let mut groups_bad = Vec::new();
                encode_groups(&dense_bad, &mut groups_bad);
                assert!(validate(&groups_bad, 1, cols, false).is_none());
            }
            assert!(!is_canonical_pack5_tail(243, rem));
            assert!(is_canonical_pack5_tail(121, rem));
        }
    }

    // Verifies `stream_max_bytes` overflow checks and `run_stream_cli` argument validation.
    // Topic: tests
    #[test]
    fn stream_cli_arg_validation_and_bounds() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        assert!(stream_max_bytes(1, 1, 1).is_some());
        assert!(stream_max_bytes(8192, 8192, 128).is_some());
        assert!(stream_max_bytes(usize::MAX, 2, 1).is_none());
        assert!(run_stream_cli("scalar", &s(&["bin", "stream-scalar", "1", "1"])).is_err());
        assert!(
            run_stream_cli("scalar", &s(&["bin", "stream-scalar", "1", "1", "1", "1", "0", "x"]))
                .is_err()
        );
        assert!(
            run_stream_cli("scalar", &s(&["bin", "stream-scalar", "0", "1", "1", "1"])).is_err()
        );
        assert!(
            run_stream_cli("scalar", &s(&["bin", "stream-scalar", "1", "8193", "1", "1"])).is_err()
        );
        assert!(
            run_stream_cli("scalar", &s(&["bin", "stream-scalar", "1", "1", "129", "1"])).is_err()
        );
        assert!(
            run_stream_cli("scalar", &s(&["bin", "stream-scalar", "1", "1", "1", "bad"])).is_err()
        );
        assert!(
            run_stream_cli("scalar", &s(&["bin", "stream-scalar", "1", "1", "1", "1", "bad"]))
                .is_err()
        );
        assert_eq!(
            parse_usize_arg(&s(&["a", "42"]), 1, "bad"),
            Ok(42)
        );
        assert_eq!(
            parse_usize_arg(&s(&["a"]), 1, "bad"),
            Err("bad")
        );
    }
}
