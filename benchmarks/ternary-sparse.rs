// AI5 standalone lossless sparse ternary research. Linux x86-64 benchmark.
#![deny(unsafe_op_in_unsafe_fn)]
#[path = "ternary-parallel.rs"]
mod parallel;
#[path = "ternary-session.rs"]
mod session;
#[allow(dead_code)]
#[path = "pack5-simd.rs"]
mod simd;
#[path = "ternary-tune.rs"]
mod tune;
use std::{
    arch::x86_64::*,
    env, fs,
    hint::black_box,
    io::{self, Read, Write},
    path::Path,
};

const POW: [u8; 5] = [1, 3, 9, 27, 81];
const ZERO: u8 = 121;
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
static PACKED: [[u8; 64]; 2] = table();

fn next(s: &mut u64) -> u32 {
    *s = s
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*s >> 32) as u32
}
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

fn low_mask(n: usize) -> u64 {
    if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
}
fn take<'a>(data: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, tail) = data.split_at_checked(n)?;
    *data = tail;
    Some(head)
}
fn mask(data: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take(data, 8)?.try_into().ok()?))
}
fn validate_prefix(mut data: &[u8], rows: usize, units: usize, signs: bool) -> Option<&[u8]> {
    for _ in 0..rows {
        for start in (0..units).step_by(64) {
            let m = mask(&mut data)?;
            if m & !low_mask((units - start).min(64)) != 0 {
                return None;
            }
            let n = m.count_ones() as usize;
            let p = take(&mut data, if signs { n.div_ceil(8) } else { n })?;
            if signs {
                if n % 8 != 0 && p.last().copied()? & !(low_mask(n % 8) as u8) != 0 {
                    return None;
                }
            } else if p.iter().any(|&b| b >= 243 || b == ZERO) {
                return None;
            }
        }
    }
    Some(data)
}
fn validate(data: &[u8], rows: usize, units: usize, signs: bool) -> Option<()> {
    validate_prefix(data, rows, units, signs)?
        .is_empty()
        .then_some(())
}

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

fn prepare_signs(a: &[u8]) -> Vec<[u8; 64]> {
    a.chunks(64)
        .map(|g| std::array::from_fn(|i| g.get(i).copied().unwrap_or(0)))
        .collect()
}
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
fn supported(mode: &str) -> bool {
    match mode {
        "groups" => simd::supported("packed1") && is_x86_feature_detected!("avx512vbmi2"),
        "signs" => simd::supported("vnni") && is_x86_feature_detected!("bmi2"),
        "avx2" | "vnni" | "vbmi" | "packed1" | "packed2" | "packed4" => simd::supported(mode),
        _ => false,
    }
}
fn main() {
    let args: Vec<String> = env::args().collect();
    let parallel_mode = args[1].strip_prefix("parallel-");
    let mode = parallel_mode.unwrap_or(&args[1]);
    if mode == "supported" {
        std::process::exit(if supported(&args[2]) { 0 } else { 1 })
    }
    let rows: usize = args[2].parse().unwrap();
    let cols: usize = args[3].parse().unwrap();
    assert!((1..=8192).contains(&rows) && (128..=8192).contains(&cols) && cols % 128 == 0);
    if mode == "make" {
        make(
            rows,
            cols,
            args[4].parse().unwrap(),
            args[5] == "cluster",
            Path::new(&args[6]),
        );
        return;
    }
    if let Some(kind) = mode.strip_prefix("stream-") {
        let tokens: usize = args[4].parse().unwrap();
        assert!((1..=128).contains(&tokens));
        let workers = if args[5] == "auto" {
            8
        } else {
            args[5].parse().unwrap()
        };
        let cap = args.get(6).map_or(0, |s| s.parse().unwrap());
        let max =
            tokens * cols + rows * (cols.div_ceil(64) * 16 + cols.div_ceil(5).div_ceil(64) * 72);
        let mut buf = Vec::new();
        io::stdin()
            .lock()
            .take((max + 1) as u64)
            .read_to_end(&mut buf)
            .unwrap();
        if buf.len() < tokens * cols || buf.len() > max {
            eprintln!("E_STREAM: invalid input length");
            std::process::exit(1);
        }
        let mut out = io::BufWriter::new(io::stdout().lock());
        session::cli(kind, buf, rows, cols, tokens, workers, cap, |ys| {
            for &v in ys {
                out.write_all(&v.to_le_bytes())
                    .map_err(|_| "output write failed")?;
            }
            Ok(())
        })
        .unwrap_or_else(|e| {
            eprintln!("E_STREAM: {e}");
            std::process::exit(1)
        });
        out.flush().unwrap();
        if let Ok(status) = fs::read_to_string("/proc/self/status") {
            if let Some(line) = status.lines().find(|s| s.starts_with("VmHWM:")) {
                if let Some(kib) = line.split_whitespace().nth(1) {
                    eprintln!("peak_rss_kib={kib}");
                }
            }
        }
        return;
    }
    assert!(
        mode == "tune"
            || (parallel_mode.is_some() && (mode == "scalar" || supported(mode)))
            || (matches!(mode, "packed1" | "groups" | "signs") && supported(mode))
    );
    let reps: usize = args[4].parse().unwrap();
    assert!((1..=128).contains(&reps));
    // All encodings fit <= 2 bits per actual weight plus conservative tile/header overhead.
    let max = cols + rows * (cols.div_ceil(64) * 16 + cols.div_ceil(5).div_ceil(64) * 72);
    let mut buf = Vec::new();
    io::stdin()
        .lock()
        .take((max + 1) as u64)
        .read_to_end(&mut buf)
        .unwrap();
    assert!(buf.len() >= cols && buf.len() <= max);
    if mode == "tune" {
        let workers = if args[5] == "auto" {
            8
        } else {
            args[5].parse().unwrap()
        };
        let cap = args.get(6).map_or(0, |s| s.parse().unwrap());
        let result = tune::run(buf, rows, cols, reps, workers, cap).unwrap_or_else(|e| {
            eprintln!("E_TUNE: {e}");
            std::process::exit(1)
        });
        let mut out = io::stdout().lock();
        for v in result {
            out.write_all(&v.to_le_bytes()).unwrap();
        }
        return;
    }
    let (a, w) = buf.split_at(cols);
    if parallel_mode.is_some() {
        let workers = if args[5] == "auto" {
            std::thread::available_parallelism()
                .map_or(1, |n| n.get())
                .min(64)
        } else {
            args[5].parse().unwrap()
        };
        let mut y = vec![0; rows];
        parallel::run(mode, w, a, &mut y, workers, reps).unwrap();
        let mut out = io::stdout().lock();
        for v in y {
            out.write_all(&v.to_le_bytes()).unwrap();
        }
        out.flush().unwrap();
        if let Ok(status) = fs::read_to_string("/proc/self/status") {
            if let Some(line) = status.lines().find(|s| s.starts_with("VmHWM:")) {
                if let Some(kib) = line.split_whitespace().nth(1) {
                    eprintln!("peak_rss_kib={kib}");
                }
            }
        }
        return;
    }
    let units = if mode == "signs" {
        cols
    } else {
        cols.div_ceil(5)
    };
    if mode == "packed1" {
        assert_eq!(w.len(), rows * units);
        assert!(w.iter().all(|&b| b < 243));
    } else {
        assert!(validate(w, rows, units, mode == "signs").is_some());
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
            _ => unreachable!(),
        }
        black_box(&y);
    }
    let mut out = io::stdout().lock();
    for v in y {
        out.write_all(&v.to_le_bytes()).unwrap()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exhaustive_code_roundtrip() {
        // Exercise every base-3 group code, including zero 121 and a partial
        // tile, and independently reconstruct the actual encoded bytes.
        let codes: Vec<u8> = (0..243).collect();
        let mut compressed = Vec::new();
        encode_groups(&codes, &mut compressed);
        assert!(validate(&compressed, 1, codes.len(), false).is_some());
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
                assert!(validate(&gm, 1, cols.div_ceil(5), false).is_some());
                let mut sg = Vec::new();
                encode_signs(&row, &mut sg);
                assert!(validate(&sg, 1, cols, true).is_some());
                let mut y = [0];
                if supported("groups") {
                    unsafe { group_eval(&gm, &prepare_groups(&a), &mut y) };
                    assert_eq!(y, [ref_y]);
                }
                if supported("signs") {
                    unsafe { sign_eval(&sg, &prepare_signs(&a), &mut y) };
                    assert_eq!(y, [ref_y]);
                }
                for (data, units, signs) in [(&gm, cols.div_ceil(5), false), (&sg, cols, true)] {
                    assert!(validate(&data[..data.len() - 1], 1, units, signs).is_none());
                    let mut extra = data.clone();
                    extra.push(0);
                    assert!(validate(&extra, 1, units, signs).is_none());
                }
            }
        }
    }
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
            assert!(validate(&b, 1, 1, false).is_none());
        }
    }
}
