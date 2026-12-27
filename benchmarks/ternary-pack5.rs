// Original experimental base-3 packed benchmark. Not a production Niyam kernel.
// rustc --edition=2024 -C opt-level=3 -C target-cpu=native ternary-pack5.rs -o pack5
#![deny(unsafe_op_in_unsafe_fn)]
#[path = "pack5-simd.rs"]
mod simd;
use std::{
    env, fs,
    hint::black_box,
    io::{self, Read, Write},
    path::Path,
};
const POW: [u16; 5] = [1, 3, 9, 27, 81];

fn next(state: &mut u64) -> u8 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*state >> 32) as u8
}
fn make(rows: usize, cols: usize, dir: &Path) {
    let mut state = 0x4bc73b48b4ba1e87u64;
    let a: Vec<u8> = (0..cols).map(|_| next(&mut state)).collect();
    let mut pack2 = a.clone();
    let mut pack5 = a.clone();
    let mut expected = Vec::with_capacity(rows * 4);
    let mut row = vec![1u8; cols];
    for _ in 0..rows {
        // Uniformish ternary, codes 0/1/2 -> -1/0/+1.
        for c in &mut row {
            *c = next(&mut state) % 3;
        }
        for block in row.chunks_exact(128) {
            for j in 0..32 {
                pack2.push(block[j] | block[j + 32] << 2 | block[j + 64] << 4 | block[j + 96] << 6);
            }
        }
        for group in row.chunks(5) {
            let mut byte = 0u16;
            for (i, pow) in POW.iter().copied().enumerate() {
                byte += u16::from(group.get(i).copied().unwrap_or(1)) * pow;
            }
            pack5.push(byte as u8);
        }
        let y: i32 = row
            .iter()
            .zip(&a)
            .map(|(&w, &x)| (i32::from(w) - 1) * i32::from(x as i8))
            .sum();
        expected.extend(y.to_le_bytes());
    }
    fs::write(dir.join("pack2.bin"), pack2).unwrap();
    fs::write(dir.join("pack5.bin"), pack5).unwrap();
    fs::write(dir.join("expected.bin"), expected).unwrap();
}

fn decode5(weights: &[u8], acts: &[[i16; 5]], y: &mut [i32]) {
    for (row, out) in weights.chunks_exact(acts.len()).zip(y) {
        *out = row
            .iter()
            .zip(acts)
            .map(|(&b, x)| {
                let mut v = b;
                let mut sum = 0i32;
                for &a in x {
                    sum += (i32::from(v % 3) - 1) * i32::from(a);
                    v /= 3;
                }
                sum
            })
            .sum();
    }
}

// Exact activation-specific LUT: each byte indexes the dot product of its five trits.
// Fill by recurrence (a new ternary digit adds -a, 0, or +a).
fn build_lut(acts: &[[i16; 5]], tables: &mut [[i16; 243]]) {
    for (a, t) in acts.iter().zip(tables) {
        t[0] = 0;
        let mut len = 1;
        for &x in a {
            for i in 0..len {
                let old = t[i];
                t[i + len] = old;
                t[i + 2 * len] = old + x;
                t[i] = old - x;
            }
            len *= 3;
        }
    }
}

fn lut5(weights: &[u8], tables: &[[i16; 243]], y: &mut [i32]) {
    for (row, out) in weights.chunks_exact(tables.len()).zip(y) {
        *out = row
            .iter()
            .zip(tables)
            .map(|(&b, t)| i32::from(t[b as usize]))
            .sum();
    }
}

// Factor b = lo + 9*hi: 9 two-trit and 27 three-trit entries.
type SplitTable = ([i16; 9], [i16; 27]);
fn split_tables(acts: &[[i16; 5]]) -> Vec<SplitTable> {
    fn dot(mut code: usize, a: &[i16]) -> i16 {
        a.iter()
            .map(|&x| {
                let v = (code % 3) as i16 - 1;
                code /= 3;
                v * x
            })
            .sum()
    }
    acts.iter()
        .map(|a| {
            (
                std::array::from_fn(|i| dot(i, &a[..2])),
                std::array::from_fn(|i| dot(i, &a[2..])),
            )
        })
        .collect()
}
fn split_eval(weights: &[u8], tables: &[SplitTable], y: &mut [i32]) {
    for (row, out) in weights.chunks_exact(tables.len()).zip(y) {
        *out = row
            .iter()
            .zip(tables)
            .map(|(&b, (lo, hi))| i32::from(lo[(b % 9) as usize]) + i32::from(hi[(b / 9) as usize]))
            .sum();
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = &args[1];
    if mode == "supported" {
        std::process::exit(if simd::supported(&args[2]) { 0 } else { 1 });
    }
    let rows: usize = args[2].parse().unwrap();
    let cols: usize = args[3].parse().unwrap();
    assert!((1..=8192).contains(&rows) && (128..=8192).contains(&cols) && cols % 128 == 0);
    if mode == "make" {
        make(rows, cols, Path::new(&args[4]));
        return;
    }
    let repeats: usize = args[4].parse().unwrap();
    assert!((1..=128).contains(&repeats));
    let groups = cols.div_ceil(5);
    let mut data = Vec::new();
    io::stdin()
        .lock()
        .take((cols + rows * groups + 1) as u64)
        .read_to_end(&mut data)
        .unwrap();
    assert_eq!(data.len(), cols + rows * groups);
    let (a, w) = data.split_at(cols);
    assert!(w.iter().all(|b| *b < 243));
    let acts: Vec<[i16; 5]> = a
        .chunks(5)
        .map(|g| std::array::from_fn(|i| i16::from(g.get(i).copied().unwrap_or(0) as i8)))
        .collect();
    let mut y = vec![0i32; rows];
    let mut tables = vec![[0i16; 243]; if mode == "lut" { groups } else { 0 }];
    for _ in 0..repeats {
        match mode.as_str() {
            "decode" => decode5(black_box(w), black_box(&acts), black_box(&mut y)),
            "lut" => {
                // Rebuild per evaluation even with the same vector, as a
                // real token usually has a different activation vector.
                build_lut(black_box(&acts), black_box(&mut tables));
                lut5(black_box(w), black_box(&tables), black_box(&mut y));
            }
            "split" => split_eval(
                black_box(w),
                black_box(&split_tables(&acts)),
                black_box(&mut y),
            ),
            "packed1" | "packed2" | "packed4" => simd::evaluate(
                mode,
                black_box(w),
                black_box(&acts),
                black_box(&simd::Prepared::planar_only(&acts)),
                black_box(&mut y),
            ),
            "avx2" | "vnni" | "vbmi" => simd::evaluate(
                mode,
                black_box(w),
                black_box(&acts),
                black_box(&simd::Prepared::new(&acts)),
                black_box(&mut y),
            ),
            _ => panic!("mode"),
        }
        black_box(&y);
    }
    let mut stdout = io::stdout().lock();
    for x in y {
        stdout.write_all(&x.to_le_bytes()).unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simd_all_codes_all_lanes_tails_and_extreme_activations() {
        for mode in ["avx2", "vnni", "vbmi", "packed1", "packed2", "packed4"] {
            if !simd::supported(mode) {
                continue;
            }
            for groups in [1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 1639] {
                let acts: Vec<[i16; 5]> = (0..groups)
                    .map(|i| std::array::from_fn(|j| [-128, 127, -1, 0, 1][(i + j) % 5]))
                    .collect();
                let p = if mode.starts_with("packed") {
                    simd::Prepared::planar_only(&acts)
                } else {
                    simd::Prepared::new(&acts)
                };
                let weights: Vec<u8> = (0..243 * groups)
                    .map(|i| ((i / groups + i % groups) % 243) as u8)
                    .collect();
                let mut expected = vec![0; 243];
                let mut actual = vec![0; 243];
                decode5(&weights, &acts, &mut expected);
                simd::evaluate(mode, &weights, &acts, &p, &mut actual);
                assert_eq!(actual, expected, "{mode}, {groups}");
            }
        }
    }

    #[test]
    fn blocked_rows_and_tail_match() {
        for mode in ["packed1", "packed2", "packed4"] {
            if !simd::supported(mode) {
                continue;
            }
            for groups in [1, 63, 64, 65, 1639] {
                let a = vec![[-128, 127, 0, 1, -1]; groups];
                let p = simd::Prepared::planar_only(&a);
                for rows in 1..=9 {
                    let w: Vec<u8> = (0..rows * groups)
                        .map(|i| ((i * 19 + 71) % 243) as u8)
                        .collect();
                    let mut expected = vec![0; rows];
                    let mut actual = vec![0; rows];
                    decode5(&w, &a, &mut expected);
                    simd::evaluate(mode, &w, &a, &p, &mut actual);
                    assert_eq!(expected, actual, "{mode} {rows} {groups}");
                }
            }
        }
    }

    #[test]
    fn every_code_and_signed_boundary_matches() {
        let acts = [[-128, 127, -1, 0, 1], [127, -128, 127, -128, 127]];
        let mut tables = [[0i16; 243]; 2];
        build_lut(&acts, &mut tables);
        for code in 0..243u8 {
            let mut decoded = [0i32; 1];
            let mut looked_up = [0i32; 1];
            let weights = [code, 242 - code];
            decode5(&weights, &acts, &mut decoded);
            lut5(&weights, &tables, &mut looked_up);
            assert_eq!(decoded, looked_up);
            split_eval(&weights, &split_tables(&acts), &mut looked_up);
            assert_eq!(decoded, looked_up);
        }
    }
}
