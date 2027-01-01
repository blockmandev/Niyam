//! Bounded arbitrary-precision natural numbers (`Nat`) in pure safe Rust for
//! mathematical contract evaluation matching `proofs/Core.lean`'s `specEval`.
use std::{cmp::Ordering, fmt};

/// Radix per limb (`10^9`), chosen so limb products fit cleanly in `u64`.
///
/// Topic: mathematical contract arithmetic
const BASE: u64 = 1_000_000_000;

/// Maximum number of base-`10^9` limbs (576 decimal digits) to bound host resource use.
///
/// Topic: mathematical contract arithmetic
const MAX_LIMBS: usize = 64;

/// Canonical non-negative mathematical integer represented in little-endian base `10^9`.
///
/// Invariant: no trailing zero limbs; zero is represented by an empty limb vector.
///
/// Topic: mathematical contract arithmetic
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigNat {
    limbs: Vec<u32>,
}

impl BigNat {
    /// Construct mathematical zero.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    /// Convert a `u64` value into an exact `BigNat`.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn from_u64(mut value: u64) -> Self {
        let mut limbs = Vec::new();
        while value > 0 {
            limbs.push((value % BASE) as u32);
            value /= BASE;
        }
        Self { limbs }
    }

    /// Parse an ASCII base-10 non-negative integer string into a bounded `BigNat`.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn parse_decimal(digits: &str) -> Result<Self, &'static str> {
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid decimal integer");
        }
        let trimmed = digits.trim_start_matches('0');
        if trimmed.is_empty() {
            return Ok(Self::zero());
        }
        let mut limbs = Vec::with_capacity(trimmed.len().div_ceil(9));
        let bytes = trimmed.as_bytes();
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let mut chunk: u32 = 0;
            for &b in &bytes[start..end] {
                chunk = chunk * 10 + u32::from(b - b'0');
            }
            limbs.push(chunk);
            if limbs.len() > MAX_LIMBS {
                return Err("contract integer exceeds magnitude limit");
            }
            end = start;
        }
        let mut out = Self { limbs };
        out.trim();
        Ok(out)
    }

    /// Strip trailing zero limbs to maintain the canonical representation invariant.
    ///
    /// Topic: mathematical contract arithmetic
    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    /// Return `true` iff this value equals mathematical zero.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    /// Exact natural-number addition, returning `None` only if `MAX_LIMBS` is exceeded.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn checked_add(&self, other: &Self) -> Option<Self> {
        let len = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry: u64 = 0;
        for i in 0..len {
            let a = u64::from(*self.limbs.get(i).unwrap_or(&0));
            let b = u64::from(*other.limbs.get(i).unwrap_or(&0));
            let sum = a + b + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        if out.len() > MAX_LIMBS {
            return None;
        }
        let mut res = Self { limbs: out };
        res.trim();
        Some(res)
    }

    /// Exact natural-number subtraction, returning `None` when `other > self`.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        if self < other {
            return None;
        }
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow: u64 = 0;
        for (i, &limb) in self.limbs.iter().enumerate() {
            let a = u64::from(limb);
            let b = u64::from(*other.limbs.get(i).unwrap_or(&0)) + borrow;
            if a >= b {
                out.push((a - b) as u32);
                borrow = 0;
            } else {
                out.push((a + BASE - b) as u32);
                borrow = 1;
            }
        }
        let mut res = Self { limbs: out };
        res.trim();
        Some(res)
    }

    /// Exact natural-number multiplication, returning `None` if `MAX_LIMBS` is exceeded.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn checked_mul(&self, other: &Self) -> Option<Self> {
        if self.is_zero() || other.is_zero() {
            return Some(Self::zero());
        }
        let total = self.limbs.len().checked_add(other.limbs.len())?;
        if total > MAX_LIMBS + 1 {
            return None;
        }
        let mut acc = vec![0u64; total];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &b) in other.limbs.iter().enumerate() {
                let prod = acc[i + j] + u64::from(a) * u64::from(b) + carry;
                acc[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            if carry > 0 {
                acc[i + other.limbs.len()] += carry;
            }
        }
        let mut out = Vec::with_capacity(acc.len());
        let mut carry: u64 = 0;
        for slot in acc {
            let sum = slot + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        while carry > 0 {
            out.push((carry % BASE) as u32);
            carry /= BASE;
        }
        let mut res = Self { limbs: out };
        res.trim();
        if res.limbs.len() > MAX_LIMBS {
            return None;
        }
        Some(res)
    }

    /// Multiply by a single base-`10^9` digit; called by `checked_div_rem`.
    ///
    /// Topic: mathematical contract arithmetic
    fn mul_small(&self, factor: u32) -> Self {
        if factor == 0 || self.is_zero() {
            return Self::zero();
        }
        let f = u64::from(factor);
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        for &limb in &self.limbs {
            let prod = u64::from(limb) * f + carry;
            out.push((prod % BASE) as u32);
            carry = prod / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    /// Exact Euclidean floor division and remainder, returning `None` if `divisor == 0`.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn checked_div_rem(&self, divisor: &Self) -> Option<(Self, Self)> {
        if divisor.is_zero() {
            return None;
        }
        if self < divisor {
            return Some((Self::zero(), self.clone()));
        }
        let mut q_limbs = vec![0u32; self.limbs.len()];
        let mut rem = Self::zero();
        for idx in (0..self.limbs.len()).rev() {
            // Shift remainder left by one base-10^9 limb and bring down the next limb.
            if !rem.is_zero() {
                rem.limbs.insert(0, self.limbs[idx]);
            } else if self.limbs[idx] != 0 {
                rem.limbs.push(self.limbs[idx]);
            }
            if rem < *divisor {
                q_limbs[idx] = 0;
                continue;
            }
            // Binary search for the unique exact quotient digit in [1, BASE - 1].
            let mut lo: u32 = 1;
            let mut hi: u32 = (BASE - 1) as u32;
            let mut best: u32 = 0;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let candidate = divisor.mul_small(mid);
                match candidate.cmp(&rem) {
                    Ordering::Less | Ordering::Equal => {
                        best = mid;
                        lo = mid + 1;
                    }
                    Ordering::Greater => {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
            q_limbs[idx] = best;
            let prod = divisor.mul_small(best);
            rem = rem.checked_sub(&prod)?;
        }
        let mut quotient = Self { limbs: q_limbs };
        quotient.trim();
        Some((quotient, rem))
    }
}

impl Ord for BigNat {
    /// Compare two canonical `BigNat` values mathematically.
    ///
    /// Topic: mathematical contract arithmetic
    fn cmp(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                    let ord = a.cmp(b);
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }
}

impl PartialOrd for BigNat {
    /// Delegate partial ordering to total `Ord::cmp`.
    ///
    /// Topic: mathematical contract arithmetic
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigNat {
    /// Format a `BigNat` as canonical base-10 ASCII digits with no leading zeros.
    ///
    /// Topic: mathematical contract arithmetic
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.limbs.is_empty() {
            return f.write_str("0");
        }
        let mut iter = self.limbs.iter().rev();
        if let Some(first) = iter.next() {
            write!(f, "{first}")?;
        }
        for limb in iter {
            write!(f, "{limb:09}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify `BigNat` arithmetic beyond `u64::MAX` matches exact mathematical Nat
    /// and rejects negative subtraction and zero division.
    ///
    /// Topic: tests
    #[test]
    fn bignat_exact_arithmetic_and_edges() {
        let max_u64 = BigNat::from_u64(u64::MAX);
        let one = BigNat::from_u64(1);
        let limit = max_u64.checked_add(&one).unwrap();
        assert_eq!(limit.to_string(), "18446744073709551616");
        assert_eq!(
            limit,
            BigNat::parse_decimal("18446744073709551616").unwrap()
        );
        assert_eq!(limit.checked_sub(&one).unwrap(), max_u64);
        assert!(BigNat::zero().checked_sub(&one).is_none());

        let sq = max_u64.checked_mul(&max_u64).unwrap();
        assert_eq!(sq.to_string(), "340282366920938463426481119284349108225");
        let (q, r) = sq.checked_div_rem(&max_u64).unwrap();
        assert_eq!(q, max_u64);
        assert_eq!(r, BigNat::zero());
        let (q2, r2) = sq.checked_div_rem(&limit).unwrap();
        assert_eq!(
            q2.checked_mul(&limit).unwrap().checked_add(&r2).unwrap(),
            sq
        );
        assert!(r2 < limit);
        assert!(sq.checked_div_rem(&BigNat::zero()).is_none());
    }
}
