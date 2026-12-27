// Experimental register-only ternary decoder. No expanded weight matrix.
// Safety boundary: validated lengths/codes, runtime feature dispatch, exact
// tile bounds and fixed-size activation tiles. Intrinsic semantics are trusted.
use std::arch::x86_64::*;

const fn code_table() -> [i32; 256] {
    let mut t = [0; 256];
    let mut i = 0;
    while i < 243 {
        let mut b = i as i32;
        let mut j = 0;
        while j < 4 {
            t[i] |= (b % 3) << (8 * j);
            b /= 3;
            j += 1;
        }
        i += 1;
    }
    t
}
static CODES: [i32; 256] = code_table();

const fn trit_tables() -> [[[u8; 64]; 2]; 5] {
    let mut t = [[[0; 64]; 2]; 5];
    let mut d = 0;
    let mut pow = 1;
    while d < 5 {
        let mut b = 0;
        while b < 128 {
            t[d][b / 64][b % 64] = ((b / pow) % 3) as u8;
            b += 1;
        }
        pow *= 3;
        d += 1;
    }
    t
}
static TRITS: [[[u8; 64]; 2]; 5] = trit_tables();

struct Tile {
    first4: [i32; 16],
    fifth: [i32; 16],
}

pub struct Prepared {
    tiles: Vec<Tile>,
    planar: Vec<[[i8; 64]; 5]>,
    groups: usize,
    sum: i32,
}

impl Prepared {
    pub fn new(acts: &[[i16; 5]]) -> Self {
        assert!(acts.iter().flatten().all(|&x| (-128..=127).contains(&x)));
        let tiles = acts
            .chunks_exact(16)
            .map(|a| Tile {
                first4: std::array::from_fn(|i| {
                    i32::from_le_bytes(std::array::from_fn(|j| a[i][j] as i8 as u8))
                }),
                fifth: std::array::from_fn(|i| i32::from(a[i][4])),
            })
            .collect();
        let planar = acts
            .chunks(64)
            .map(|a| {
                std::array::from_fn(|d| std::array::from_fn(|i| a.get(i).map_or(0, |x| x[d] as i8)))
            })
            .collect();
        Self {
            tiles,
            planar,
            groups: acts.len(),
            sum: acts.iter().flatten().map(|&x| i32::from(x)).sum(),
        }
    }
}

fn raw_tail(w: &[u8], a: &[[i16; 5]]) -> i32 {
    w.iter()
        .zip(a)
        .map(|(&b, a)| {
            let mut code = b;
            a.iter()
                .map(|&x| {
                    let term = i32::from(code % 3) * i32::from(x);
                    code /= 3;
                    term
                })
                .sum::<i32>()
        })
        .sum()
}

#[target_feature(enable = "avx2")]
unsafe fn avx2_row(w: &[u8], p: &Prepared, acts: &[[i16; 5]]) -> i32 {
    // SAFETY: caller checks AVX2 and complete row shape. Each load spans
    // exactly 8 bytes/lanes in a full 16-group tile. Codes index 0..242.
    unsafe {
        let mut acc = _mm256_setzero_si256();
        let ones = _mm256_set1_epi16(1);
        let c80 = _mm256_set1_epi32(80);
        let c161 = _mm256_set1_epi32(161);
        for (b, t) in w.chunks_exact(16).zip(&p.tiles) {
            for half in [0, 8] {
                let ix = _mm256_cvtepu8_epi32(_mm_loadl_epi64(b.as_ptr().add(half).cast()));
                let codes = _mm256_i32gather_epi32(CODES.as_ptr(), ix, 4);
                let a = _mm256_loadu_si256(t.first4.as_ptr().add(half).cast());
                let fifth = _mm256_loadu_si256(t.fifth.as_ptr().add(half).cast());
                let pair = _mm256_maddubs_epi16(codes, a);
                acc = _mm256_add_epi32(acc, _mm256_madd_epi16(pair, ones));
                acc = _mm256_add_epi32(acc, _mm256_and_si256(fifth, _mm256_cmpgt_epi32(ix, c80)));
                acc = _mm256_add_epi32(acc, _mm256_and_si256(fifth, _mm256_cmpgt_epi32(ix, c161)));
            }
        }
        let mut lanes = [0i32; 8];
        _mm256_storeu_si256(lanes.as_mut_ptr().cast(), acc);
        let n = 16 * p.tiles.len();
        lanes.iter().sum::<i32>() + raw_tail(&w[n..], &acts[n..]) - p.sum
    }
}

#[target_feature(enable = "avx512f,avx512bw,avx512vnni")]
unsafe fn vnni_row(w: &[u8], p: &Prepared, acts: &[[i16; 5]]) -> i32 {
    // SAFETY: caller checks features (including OS context support) and
    // row shape. Full tiles contain 16 bytes and indices are <=242.
    unsafe {
        let mut acc = _mm512_setzero_si512();
        let c80 = _mm512_set1_epi32(80);
        let c161 = _mm512_set1_epi32(161);
        for (b, t) in w.chunks_exact(16).zip(&p.tiles) {
            let ix = _mm512_cvtepu8_epi32(_mm_loadu_si128(b.as_ptr().cast()));
            let codes = _mm512_i32gather_epi32(ix, CODES.as_ptr().cast(), 4);
            let a = _mm512_loadu_si512(t.first4.as_ptr().cast());
            let fifth = _mm512_loadu_si512(t.fifth.as_ptr().cast());
            acc = _mm512_dpbusd_epi32(acc, codes, a);
            acc = _mm512_mask_add_epi32(acc, _mm512_cmpgt_epi32_mask(ix, c80), acc, fifth);
            acc = _mm512_mask_add_epi32(acc, _mm512_cmpgt_epi32_mask(ix, c161), acc, fifth);
        }
        let n = 16 * p.tiles.len();
        _mm512_reduce_add_epi32(acc) + raw_tail(&w[n..], &acts[n..]) - p.sum
    }
}

#[target_feature(enable = "avx512f,avx512bw,avx512vnni,avx512vbmi")]
unsafe fn vbmi_row(w: &[u8], p: &Prepared, _acts: &[[i16; 5]]) -> i32 {
    // Reflection: 242-b has digit 2-c at every position. Fold 243
    // valid codes into 123, then select between just two 64-byte tables.
    unsafe {
        let mut acc = _mm512_setzero_si512();
        let c122 = _mm512_set1_epi8(122);
        let c242 = _mm512_set1_epi8(242u8 as i8);
        let two = _mm512_set1_epi8(2);
        let tables: [[__m512i; 2]; 5] = std::array::from_fn(|d| {
            [
                _mm512_loadu_si512(TRITS[d][0].as_ptr().cast()),
                _mm512_loadu_si512(TRITS[d][1].as_ptr().cast()),
            ]
        });
        for (b, t) in w.chunks(64).zip(&p.planar) {
            let bytes = if b.len() == 64 {
                _mm512_loadu_si512(b.as_ptr().cast())
            } else {
                _mm512_maskz_loadu_epi8((1u64 << b.len()) - 1, b.as_ptr().cast())
            };
            let reflect = _mm512_cmpgt_epu8_mask(bytes, c122);
            let ix = _mm512_mask_sub_epi8(bytes, reflect, c242, bytes);
            // Unroll the five positions to let the compiler retain tables
            // in ZMM registers, rather than use index-dependent memory.
            macro_rules! digit {
                ($d:literal) => {{
                    let trit = _mm512_permutex2var_epi8(tables[$d][0], ix, tables[$d][1]);
                    let codes = _mm512_mask_sub_epi8(trit, reflect, two, trit);
                    let a = _mm512_loadu_si512(t[$d].as_ptr().cast());
                    acc = _mm512_dpbusd_epi32(acc, codes, a);
                }};
            }
            digit!(0);
            digit!(1);
            digit!(2);
            digit!(3);
            digit!(4);
        }
        _mm512_reduce_add_epi32(acc) - p.sum
    }
}

// Internal API: packed weights have already been validated exactly once
// by the caller. All gather indices are bounded even for invalid u8 codes
// because CODES has 256 slots; invalid codes would give wrong arithmetic,
// not an out-of-bounds read.
pub fn evaluate(mode: &str, weights: &[u8], acts: &[[i16; 5]], p: &Prepared, y: &mut [i32]) {
    assert!(p.groups > 0 && p.groups <= 8192usize.div_ceil(5));
    assert_eq!(p.groups, acts.len());
    assert_eq!(weights.len(), p.groups * y.len());
    match mode {
        "avx2" => {
            assert!(is_x86_feature_detected!("avx2"));
            for (w, out) in weights.chunks_exact(p.groups).zip(y) {
                *out = unsafe { avx2_row(w, p, acts) };
            }
        }
        "vnni" => {
            assert!(
                is_x86_feature_detected!("avx512f")
                    && is_x86_feature_detected!("avx512bw")
                    && is_x86_feature_detected!("avx512vnni")
            );
            for (w, out) in weights.chunks_exact(p.groups).zip(y) {
                *out = unsafe { vnni_row(w, p, acts) };
            }
        }
        "vbmi" => {
            assert!(supported("vbmi"));
            for (w, out) in weights.chunks_exact(p.groups).zip(y) {
                *out = unsafe { vbmi_row(w, p, acts) };
            }
        }
        _ => panic!("unsupported SIMD mode"),
    }
}

pub fn supported(mode: &str) -> bool {
    match mode {
        "avx2" => is_x86_feature_detected!("avx2"),
        "vnni" => {
            is_x86_feature_detected!("avx512f")
                && is_x86_feature_detected!("avx512bw")
                && is_x86_feature_detected!("avx512vnni")
        }
        "vbmi" => supported("vnni") && is_x86_feature_detected!("avx512vbmi"),
        _ => false,
    }
}
