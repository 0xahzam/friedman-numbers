use std::cmp::Ordering;
use std::collections::hash_map::Entry;
use std::mem::swap;

use rayon::prelude::*;
use rustc_hash::FxHashMap;

use crate::idx32;

/// Rules controlling rational interval generation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rules {
    pub fractional: bool,
    pub zero_to_zero: bool,
    pub leading_zero: bool,
}

impl Default for Rules {
    fn default() -> Self {
        Self {
            fractional: true,
            zero_to_zero: false,
            leading_zero: false,
        }
    }
}

/// Compact 64-bit unsigned reduced rational p/q >= 0 with gcd(p, q) = 1.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Frac64 {
    pub num: u64,
    pub den: u64,
}

impl Frac64 {
    #[inline]
    pub const fn to_frac(self) -> Frac {
        Frac {
            num: self.num as u128,
            den: self.den as u128,
        }
    }

    #[inline]
    const fn pack(self) -> u128 {
        ((self.num as u128) << 64) | (self.den as u128)
    }
}

/// Unsigned reduced rational p/q >= 0 with gcd(p, q) = 1 and p, q < 2^128.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Frac {
    pub num: u128,
    pub den: u128,
}

impl Default for Frac {
    #[inline]
    fn default() -> Self {
        Self::ZERO
    }
}

/// Split hash map storing 64-bit fractions compactly alongside 128-bit overflow entries.
pub struct FracMap<V> {
    pub small: FxHashMap<Frac64, V>,
    pub big: FxHashMap<Frac, V>,
}

impl<V> Default for FracMap<V> {
    fn default() -> Self {
        Self {
            small: FxHashMap::default(),
            big: FxHashMap::default(),
        }
    }
}

impl<V: Copy> FracMap<V> {
    pub fn reserve(&mut self, cap: usize) {
        self.small.reserve(cap);
    }

    #[inline]
    pub fn get(&self, f: Frac) -> Option<V> {
        if let Some(f64) = f.to_frac64() {
            self.small.get(&f64).copied()
        } else {
            self.big.get(&f).copied()
        }
    }

    #[inline]
    pub fn contains(&self, f: Frac) -> bool {
        if let Some(f64) = f.to_frac64() {
            self.small.contains_key(&f64)
        } else {
            self.big.contains_key(&f)
        }
    }

    #[inline]
    pub fn try_insert(&mut self, f: Frac, val: V) -> bool {
        if let Some(f64) = f.to_frac64() {
            match self.small.entry(f64) {
                Entry::Vacant(e) => {
                    e.insert(val);
                    true
                }
                Entry::Occupied(_) => false,
            }
        } else {
            match self.big.entry(f) {
                Entry::Vacant(e) => {
                    e.insert(val);
                    true
                }
                Entry::Occupied(_) => false,
            }
        }
    }
}

#[inline]
pub const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            let tmp = a;
            a = b;
            b = tmp;
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if let (Ok(x), Ok(y)) = (u64::try_from(a), u64::try_from(b)) {
        return u128::from(gcd_u64(x, y));
    }
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
        if let (Ok(x), Ok(y)) = (u64::try_from(a), u64::try_from(b)) {
            return u128::from(gcd_u64(x, y)) << shift;
        }
    }
}

#[inline]
pub fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let mask = u128::from(u64::MAX);
    let a0 = a & mask;
    let a1 = a >> 64;
    let b0 = b & mask;
    let b1 = b >> 64;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 & mask) + (p10 & mask);
    let lo = (p00 & mask) | (mid << 64);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}

#[inline]
pub fn add_u256(a: (u128, u128), b: (u128, u128)) -> (bool, u128, u128) {
    let (lo, c0) = a.1.overflowing_add(b.1);
    let (hi1, c1) = a.0.overflowing_add(b.0);
    let (hi, c2) = hi1.overflowing_add(u128::from(c0));
    (c1 || c2, hi, lo)
}

#[inline]
pub fn sub_u256_ge(a: (u128, u128), b: (u128, u128)) -> (u128, u128) {
    let (lo, b0) = a.1.overflowing_sub(b.1);
    let hi = a.0.wrapping_sub(b.0).wrapping_sub(u128::from(b0));
    (hi, lo)
}

/// Divides 257-bit `(top, hi, lo)` by nonzero `d`.
/// Returns `(Some(quotient), remainder)` if the quotient fits in `u128`, else `(None, remainder)`.
pub fn div_rem_u257_u128(top: bool, hi: u128, lo: u128, d: u128) -> (Option<u128>, u128) {
    debug_assert!(d != 0);
    if !top && hi == 0 {
        return (Some(lo / d), lo % d);
    }
    let mut rem = 0u128;
    let mut overflowed = false;
    let mut step = |bit: bool| -> bool {
        let carry = (rem >> 127) != 0;
        let shifted = (rem << 1) | u128::from(bit);
        if carry || shifted >= d {
            rem = shifted.wrapping_sub(d);
            true
        } else {
            rem = shifted;
            false
        }
    };
    if top && step(true) {
        overflowed = true;
    }
    if hi != 0 || top {
        for shift in (0..128).rev() {
            if step(((hi >> shift) & 1) != 0) {
                overflowed = true;
            }
        }
    }
    let mut q = 0u128;
    for shift in (0..128).rev() {
        if step(((lo >> shift) & 1) != 0) {
            q |= 1u128 << shift;
        }
    }
    let q_opt = if overflowed { None } else { Some(q) };
    (q_opt, rem)
}

/// Exact `(a * b) % m` for full 128-bit operands.
#[inline]
pub fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    let (hi, lo) = mul_u128_wide(a % m, b % m);
    if hi == 0 {
        return lo % m;
    }
    let (_, rem) = div_rem_u257_u128(false, hi, lo, m);
    rem
}

/// Reduces a 257-bit numerator and 256-bit denominator knowing `gcd(num, den) == gcd(num, g)`.
pub fn reduce_u257_frac(
    top: bool,
    n_hi: u128,
    n_lo: u128,
    d_hi: u128,
    d_lo: u128,
    g: u128,
) -> Option<Frac> {
    if !top && n_hi == 0 && n_lo == 0 {
        return Some(Frac::ZERO);
    }
    if g == 1 {
        return if !top && n_hi == 0 && d_hi == 0 {
            Some(Frac {
                num: n_lo,
                den: d_lo,
            })
        } else {
            None
        };
    }
    let (_, rem) = div_rem_u257_u128(top, n_hi, n_lo, g);
    let g2 = gcd_u128(rem, g);
    if g2 == 1 {
        return if !top && n_hi == 0 && d_hi == 0 {
            Some(Frac {
                num: n_lo,
                den: d_lo,
            })
        } else {
            None
        };
    }
    let (num_opt, _) = div_rem_u257_u128(top, n_hi, n_lo, g2);
    let (den_opt, _) = div_rem_u257_u128(false, d_hi, d_lo, g2);
    Some(Frac {
        num: num_opt?,
        den: den_opt?,
    })
}

/// Cold-path exact 257-bit addition and subtraction, returning `Some` whenever the reduced
/// result fits in 128 bits.
#[cold]
fn add_abs_diff_wide(a: Frac, b: Frac) -> (Option<Frac>, Option<(Frac, bool)>) {
    let g = gcd_u128(a.den, b.den);
    let da = a.den / g;
    let db = b.den / g;
    let t1 = mul_u128_wide(a.num, db);
    let t2 = mul_u128_wide(b.num, da);
    let den = mul_u128_wide(da, b.den);
    let (top, s_hi, s_lo) = add_u256(t1, t2);
    let sum = reduce_u257_frac(top, s_hi, s_lo, den.0, den.1, g);
    let diff = match t1.cmp(&t2) {
        Ordering::Equal => Some((Frac::ZERO, true)),
        Ordering::Greater => {
            let (d_hi, d_lo) = sub_u256_ge(t1, t2);
            reduce_u257_frac(false, d_hi, d_lo, den.0, den.1, g).map(|f| (f, true))
        }
        Ordering::Less => {
            let (d_hi, d_lo) = sub_u256_ge(t2, t1);
            reduce_u257_frac(false, d_hi, d_lo, den.0, den.1, g).map(|f| (f, false))
        }
    };
    (sum, diff)
}

#[inline]
fn gcd_u128_u64(a: u128, b: u64) -> u64 {
    if let Ok(a64) = u64::try_from(a) {
        return gcd_u64(a64, b);
    }
    if b == 1 {
        return 1;
    }
    let rem = a % u128::from(b);
    match u64::try_from(rem) {
        Ok(r64) => gcd_u64(r64, b),
        Err(_) => 1,
    }
}

#[inline]
fn reduce_by_u64(num: u128, den: u128, g: u64) -> Frac {
    let g2 = gcd_u128_u64(num, g);
    if g2 == 1 {
        return Frac { num, den };
    }
    if let (Ok(n64), Ok(d64)) = (u64::try_from(num), u64::try_from(den)) {
        Frac {
            num: u128::from(n64 / g2),
            den: u128::from(d64 / g2),
        }
    } else {
        let g2_128 = u128::from(g2);
        Frac {
            num: num / g2_128,
            den: den / g2_128,
        }
    }
}

#[inline]
fn reduce_by_u128(num: u128, den: u128, g: u128) -> Frac {
    let g2 = gcd_u128(num, g);
    if g2 == 1 {
        Frac { num, den }
    } else {
        Frac {
            num: num / g2,
            den: den / g2,
        }
    }
}

#[inline]
fn div_pair(a: u128, b: u128, g: u128) -> (u128, u128) {
    if g == 1 {
        return (a, b);
    }
    if let (Ok(a64), Ok(b64), Ok(g64)) = (u64::try_from(a), u64::try_from(b), u64::try_from(g)) {
        (u128::from(a64 / g64), u128::from(b64 / g64))
    } else {
        (a / g, b / g)
    }
}

impl Frac {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    #[inline]
    pub const fn from_u64(n: u64) -> Self {
        Self {
            num: n as u128,
            den: 1,
        }
    }

    #[inline]
    pub const fn from_u128(n: u128) -> Self {
        Self { num: n, den: 1 }
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    #[inline]
    pub const fn is_one(self) -> bool {
        self.num == 1 && self.den == 1
    }

    #[inline]
    pub fn to_frac64(self) -> Option<Frac64> {
        let num = u64::try_from(self.num).ok()?;
        let den = u64::try_from(self.den).ok()?;
        Some(Frac64 { num, den })
    }

    #[inline]
    pub const fn recip(self) -> Self {
        Self {
            num: self.den,
            den: self.num,
        }
    }

    #[inline]
    pub fn make(n: u128, d: u128) -> Self {
        debug_assert!(d != 0, "Frac::make called with zero denominator");
        if n == 0 {
            return Self::ZERO;
        }
        if d == 1 || n == 1 {
            return Self { num: n, den: d };
        }
        if let (Ok(n64), Ok(d64)) = (u64::try_from(n), u64::try_from(d)) {
            let g = gcd_u64(n64, d64);
            if g == 1 {
                return Self { num: n, den: d };
            }
            return Self {
                num: u128::from(n64 / g),
                den: u128::from(d64 / g),
            };
        }
        let g = gcd_u128(n, d);
        if g == 1 {
            Self { num: n, den: d }
        } else {
            Self {
                num: n / g,
                den: d / g,
            }
        }
    }

    /// Computes `(self + rhs, (|self - rhs|, self >= rhs))` in a single GCD pass,
    /// falling back to exact 257-bit arithmetic whenever an intermediate overflows `u128`.
    #[inline]
    pub fn add_and_abs_diff_ge(self, rhs: Self) -> (Option<Self>, Option<(Self, bool)>) {
        if self.num == 0 {
            return (Some(rhs), Some((rhs, rhs.num == 0)));
        }
        if rhs.num == 0 {
            return (Some(self), Some((self, true)));
        }
        if self.den == 1 {
            if rhs.den == 1 {
                let sum = self
                    .num
                    .checked_add(rhs.num)
                    .map(|num| Self { num, den: 1 });
                let diff = if self.num >= rhs.num {
                    (
                        Self {
                            num: self.num - rhs.num,
                            den: 1,
                        },
                        true,
                    )
                } else {
                    (
                        Self {
                            num: rhs.num - self.num,
                            den: 1,
                        },
                        false,
                    )
                };
                return (sum, Some(diff));
            }
            let Some(t1) = self.num.checked_mul(rhs.den) else {
                return add_abs_diff_wide(self, rhs);
            };
            let sum = t1
                .checked_add(rhs.num)
                .map(|num| Self { num, den: rhs.den });
            let diff = match t1.cmp(&rhs.num) {
                Ordering::Equal => (Self::ZERO, true),
                Ordering::Greater => (
                    Self {
                        num: t1 - rhs.num,
                        den: rhs.den,
                    },
                    true,
                ),
                Ordering::Less => (
                    Self {
                        num: rhs.num - t1,
                        den: rhs.den,
                    },
                    false,
                ),
            };
            return (sum, Some(diff));
        }
        if rhs.den == 1 {
            let Some(t2) = rhs.num.checked_mul(self.den) else {
                return add_abs_diff_wide(self, rhs);
            };
            let sum = self
                .num
                .checked_add(t2)
                .map(|num| Self { num, den: self.den });
            let diff = match self.num.cmp(&t2) {
                Ordering::Equal => (Self::ZERO, true),
                Ordering::Greater => (
                    Self {
                        num: self.num - t2,
                        den: self.den,
                    },
                    true,
                ),
                Ordering::Less => (
                    Self {
                        num: t2 - self.num,
                        den: self.den,
                    },
                    false,
                ),
            };
            return (sum, Some(diff));
        }
        if self.den == rhs.den {
            let sum = match self.num.checked_add(rhs.num) {
                Some(n) => Some(Self::make(n, self.den)),
                None => add_abs_diff_wide(self, rhs).0,
            };
            let diff = match self.num.cmp(&rhs.num) {
                Ordering::Equal => (Self::ZERO, true),
                Ordering::Greater => (Self::make(self.num - rhs.num, self.den), true),
                Ordering::Less => (Self::make(rhs.num - self.num, self.den), false),
            };
            return (sum, Some(diff));
        }
        if let (Ok(ad), Ok(bd)) = (u64::try_from(self.den), u64::try_from(rhs.den)) {
            let g = gcd_u64(ad, bd);
            if g == 1 {
                let (Some(t1), Some(t2)) =
                    (self.num.checked_mul(rhs.den), rhs.num.checked_mul(self.den))
                else {
                    return add_abs_diff_wide(self, rhs);
                };
                let den = u128::from(ad) * u128::from(bd);
                let sum = t1.checked_add(t2).map(|num| Self { num, den });
                let diff = match t1.cmp(&t2) {
                    Ordering::Equal => (Self::ZERO, true),
                    Ordering::Greater => (Self { num: t1 - t2, den }, true),
                    Ordering::Less => (Self { num: t2 - t1, den }, false),
                };
                return (sum, Some(diff));
            }
            let da = ad / g;
            let db = bd / g;
            let (Some(t1), Some(t2), Some(den)) = (
                self.num.checked_mul(u128::from(db)),
                rhs.num.checked_mul(u128::from(da)),
                u128::from(da).checked_mul(rhs.den),
            ) else {
                return add_abs_diff_wide(self, rhs);
            };
            let sum = match t1.checked_add(t2) {
                Some(num) => Some(reduce_by_u64(num, den, g)),
                None => add_abs_diff_wide(self, rhs).0,
            };
            let diff = match t1.cmp(&t2) {
                Ordering::Equal => (Self::ZERO, true),
                Ordering::Greater => (reduce_by_u64(t1 - t2, den, g), true),
                Ordering::Less => (reduce_by_u64(t2 - t1, den, g), false),
            };
            return (sum, Some(diff));
        }
        let g = gcd_u128(self.den, rhs.den);
        if g == 1 {
            let (Some(t1), Some(t2), Some(den)) = (
                self.num.checked_mul(rhs.den),
                rhs.num.checked_mul(self.den),
                self.den.checked_mul(rhs.den),
            ) else {
                return add_abs_diff_wide(self, rhs);
            };
            let sum = t1.checked_add(t2).map(|num| Self { num, den });
            let diff = match t1.cmp(&t2) {
                Ordering::Equal => (Self::ZERO, true),
                Ordering::Greater => (Self { num: t1 - t2, den }, true),
                Ordering::Less => (Self { num: t2 - t1, den }, false),
            };
            return (sum, Some(diff));
        }
        let da = self.den / g;
        let db = rhs.den / g;
        let (Some(t1), Some(t2), Some(den)) = (
            self.num.checked_mul(db),
            rhs.num.checked_mul(da),
            da.checked_mul(rhs.den),
        ) else {
            return add_abs_diff_wide(self, rhs);
        };
        let sum = match t1.checked_add(t2) {
            Some(num) => Some(reduce_by_u128(num, den, g)),
            None => add_abs_diff_wide(self, rhs).0,
        };
        let diff = match t1.cmp(&t2) {
            Ordering::Equal => (Self::ZERO, true),
            Ordering::Greater => (reduce_by_u128(t1 - t2, den, g), true),
            Ordering::Less => (reduce_by_u128(t2 - t1, den, g), false),
        };
        (sum, Some(diff))
    }

    #[inline]
    pub fn add_and_abs_diff(self, rhs: Self) -> (Option<Self>, Option<Self>) {
        let (s, d) = self.add_and_abs_diff_ge(rhs);
        (s, d.map(|(v, _)| v))
    }

    #[inline]
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        self.add_and_abs_diff_ge(rhs).0
    }

    #[inline]
    pub fn abs_diff(self, rhs: Self) -> Option<(Self, bool)> {
        self.add_and_abs_diff_ge(rhs).1
    }

    #[inline]
    pub fn abs_diff_val(self, rhs: Self) -> Option<Self> {
        self.abs_diff(rhs).map(|(r, _)| r)
    }

    #[inline]
    pub fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Self::ZERO);
        }
        if self.den == 1 && rhs.den == 1 {
            return Some(Self {
                num: self.num.checked_mul(rhs.num)?,
                den: 1,
            });
        }
        if self.den == 1 {
            let g = gcd_u128(self.num, rhs.den);
            let (an, bd) = div_pair(self.num, rhs.den, g);
            return Some(Self {
                num: an.checked_mul(rhs.num)?,
                den: bd,
            });
        }
        if rhs.den == 1 {
            let g = gcd_u128(rhs.num, self.den);
            let (bn, ad) = div_pair(rhs.num, self.den, g);
            return Some(Self {
                num: self.num.checked_mul(bn)?,
                den: ad,
            });
        }
        let g1 = gcd_u128(self.num, rhs.den);
        let g2 = gcd_u128(rhs.num, self.den);
        let (an, bd) = div_pair(self.num, rhs.den, g1);
        let (bn, ad) = div_pair(rhs.num, self.den, g2);
        Some(Self {
            num: an.checked_mul(bn)?,
            den: ad.checked_mul(bd)?,
        })
    }

    #[inline]
    pub fn checked_div(self, rhs: Self) -> Option<Self> {
        if rhs.num == 0 {
            return None;
        }
        if self.num == 0 {
            return Some(Self::ZERO);
        }
        if self.den == 1 && rhs.den == 1 {
            return Some(Self::make(self.num, rhs.num));
        }
        let g1 = gcd_u128(self.num, rhs.num);
        let g2 = gcd_u128(self.den, rhs.den);
        let (an, bn) = div_pair(self.num, rhs.num, g1);
        let (ad, bd) = div_pair(self.den, rhs.den, g2);
        Some(Self {
            num: an.checked_mul(bd)?,
            den: ad.checked_mul(bn)?,
        })
    }

    /// Computes `a^(+b)` and `a^(-b)` in exact 128-bit rationals (returning 0, 1, or 2 values).
    #[inline]
    pub fn pow(self, exp: Self, allow_frac_exp: bool, allow_00: bool) -> ([Self; 2], usize) {
        let mut out = [Self::ZERO, Self::ZERO];
        if !allow_frac_exp && exp.den > 1 {
            return (out, 0);
        }
        if self.num == 0 {
            if exp.num > 0 {
                out[0] = Self::ZERO;
                return (out, 1);
            }
            if allow_00 {
                out[0] = Self::ONE;
                return (out, 1);
            }
            return (out, 0);
        }
        if exp.num == 0 || self.num == self.den {
            out[0] = Self::ONE;
            return (out, 1);
        }
        let mut bn = self.num;
        let mut bd = self.den;
        if exp.den > 1 {
            let Some(rn) = exact_kth_root(bn, exp.den) else {
                return (out, 0);
            };
            let Some(rd) = exact_kth_root(bd, exp.den) else {
                return (out, 0);
            };
            bn = rn;
            bd = rd;
        }
        let Some(pn) = pow_u128(bn, exp.num) else {
            return (out, 0);
        };
        let Some(pd) = pow_u128(bd, exp.num) else {
            return (out, 0);
        };
        out[0] = Self { num: pn, den: pd };
        out[1] = Self { num: pd, den: pn };
        (out, 2)
    }
}

#[inline]
pub fn pow_u128(base: u128, exp: u128) -> Option<u128> {
    if exp == 0 || base == 1 {
        return Some(1);
    }
    if base == 0 {
        return Some(0);
    }
    if exp >= 128 {
        return None;
    }
    let mut e = u32::try_from(exp).ok()?;
    if base == 2 {
        return Some(1u128 << e);
    }
    let mut res = 1u128;
    let mut cur = base;
    while e > 0 {
        if (e & 1) != 0 {
            res = res.checked_mul(cur)?;
        }
        e >>= 1;
        if e > 0 {
            cur = cur.checked_mul(cur)?;
        }
    }
    Some(res)
}

/// Precomputed powers of 3 up to 3^80 < 2^128.
const POW3: [u128; 81] = {
    let mut tbl = [1u128; 81];
    let mut i = 1;
    while i < 81 {
        tbl[i] = tbl[i - 1] * 3;
        i += 1;
    }
    tbl
};

/// Pure integer exact k-th root of an odd number `x >= 1`.
#[inline]
fn exact_kth_root_odd(x: u128, k: u32) -> Option<u128> {
    if x == 1 || k == 1 {
        return Some(x);
    }
    if k >= 81 || x < POW3[k as usize] {
        return None;
    }
    if k == 2 {
        if (x & 7) != 1 {
            return None;
        }
        if let Ok(x64) = u64::try_from(x) {
            let r = x64.isqrt();
            return (r * r == x64).then_some(u128::from(r));
        }
        let r = x.isqrt();
        return (r * r == x).then_some(r);
    }
    if (k & 1) == 0 {
        let s = exact_kth_root_odd(x, 2)?;
        return exact_kth_root_odd(s, k >> 1);
    }
    if k == 3 {
        if let Ok(x64) = u64::try_from(x) {
            let m9 = x64 % 9;
            if m9 != 0 && m9 != 1 && m9 != 8 {
                return None;
            }
            let bits = 64 - x64.leading_zeros();
            let mut r = 1u64 << bits.div_ceil(3);
            loop {
                let next = (2 * r + x64 / (r * r)) / 3;
                if next >= r {
                    return (r * r * r == x64).then_some(u128::from(r));
                }
                r = next;
            }
        }
        let bits = 128 - x.leading_zeros();
        let mut r = 1u128 << bits.div_ceil(3);
        loop {
            let next = (2 * r + x / (r * r)) / 3;
            if next >= r {
                return (r * r * r == x).then_some(r);
            }
            r = next;
        }
    }
    let bits = 128 - x.leading_zeros();
    let shift = (bits - 1) / k;
    let mut lo = (1u128 << shift).max(3);
    let mut hi = (1u128 << (shift + 1)) - 1;
    let k128 = u128::from(k);
    while lo <= hi {
        let mid = lo + ((hi - lo) >> 1);
        match pow_u128(mid, k128) {
            Some(p) if p == x => return Some(mid),
            Some(p) if p < x => lo = mid + 1,
            _ => {
                if mid == 0 {
                    return None;
                }
                hi = mid - 1;
            }
        }
    }
    None
}

#[inline]
pub fn exact_kth_root(x: u128, k: u128) -> Option<u128> {
    if k == 0 {
        return None;
    }
    if x <= 1 || k == 1 {
        return Some(x);
    }
    if k >= 128 {
        return None;
    }
    let ku32 = u32::try_from(k).ok()?;
    let tz = x.trailing_zeros();
    if tz > 0 {
        if !tz.is_multiple_of(ku32) {
            return None;
        }
        let r_odd = exact_kth_root_odd(x >> tz, ku32)?;
        return Some(r_odd << (tz / ku32));
    }
    exact_kth_root_odd(x, ku32)
}

const PRIMES_LE_127: [u32; 31] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127,
];

/// Finds maximal `k >= 1` and base `G` such that `f == G^k`.
/// Returns `(f, 1)` for `f == 0` or `f == 1`.
#[inline]
pub fn minimal_base_power(f: Frac) -> (Frac, u64) {
    if f.num == 0 || f.num == f.den {
        return (f, 1);
    }
    let mut n = f.num;
    let mut d = f.den;
    let mut max_p = 127u32;
    let mut tz_gcd = 0u64;

    if n > 1 {
        max_p = max_p.min(127 - n.leading_zeros());
        let tz = u64::from(n.trailing_zeros());
        if tz > 0 {
            tz_gcd = tz;
        } else if let Ok(n64) = u64::try_from(n) {
            let r9 = n64 % 9;
            if r9 == 3 || r9 == 6 {
                return (f, 1);
            }
            let r25 = n64 % 25;
            if r25 != 0 && r25.is_multiple_of(5) {
                return (f, 1);
            }
        }
    }
    if d > 1 {
        max_p = max_p.min(127 - d.leading_zeros());
        let tz = u64::from(d.trailing_zeros());
        if tz > 0 {
            tz_gcd = if tz_gcd == 0 { tz } else { gcd_u64(tz_gcd, tz) };
        } else if let Ok(d64) = u64::try_from(d) {
            let r9 = d64 % 9;
            if r9 == 3 || r9 == 6 {
                return (f, 1);
            }
            let r25 = d64 % 25;
            if r25 != 0 && r25.is_multiple_of(5) {
                return (f, 1);
            }
        }
    }

    if max_p < 2 || tz_gcd == 1 {
        return (f, 1);
    }

    let mut k = 1u64;
    for &p in &PRIMES_LE_127 {
        if p > max_p {
            break;
        }
        let p64 = u64::from(p);
        if tz_gcd > 0 && !tz_gcd.is_multiple_of(p64) {
            continue;
        }
        let p128 = u128::from(p);
        loop {
            let rn = if n == 1 {
                Some(1)
            } else {
                exact_kth_root(n, p128)
            };
            let Some(rn) = rn else {
                break;
            };
            let rd = if d == 1 {
                Some(1)
            } else {
                exact_kth_root(d, p128)
            };
            let Some(rd) = rd else {
                break;
            };
            n = rn;
            d = rd;
            k *= p64;
            if tz_gcd > 0 {
                tz_gcd /= p64;
            }
            max_p = 127;
            if n > 1 {
                max_p = max_p.min(127 - n.leading_zeros());
            }
            if d > 1 {
                max_p = max_p.min(127 - d.leading_zeros());
            }
            if p > max_p || (tz_gcd > 0 && !tz_gcd.is_multiple_of(p64)) {
                break;
            }
        }
        if tz_gcd == 1 || max_p < 2 {
            break;
        }
    }

    (Frac { num: n, den: d }, k)
}

#[inline]
fn hash_frac64(num: u64, den: u64) -> u64 {
    let mut h = num.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ den.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^ (h >> 31)
}

/// Branchless binary search on a sorted slice of `Frac64` using a packed `u128` key.
#[inline]
fn bsearch_frac64(slice: &[Frac64], target: Frac64) -> bool {
    let target_key = target.pack();
    let mut base = 0usize;
    let mut size = slice.len();
    while size > 1 {
        let half = size >> 1;
        let mid = base + half;
        base += usize::from(slice[mid].pack() <= target_key) * half;
        size -= half;
    }
    size == 1 && slice[base] == target
}

pub const FLAG_HAS_ZERO: u8 = 1 << 0;
pub const FLAG_HAS_ONE: u8 = 1 << 1;
pub const FLAG_HAS_POS: u8 = 1 << 2;
pub const FLAG_HAS_INT: u8 = 1 << 3;
pub const FLAG_HAS_INT_POS: u8 = 1 << 4;

/// Zero-copy view of one precomputed digit-substring interval table.
#[derive(Clone, Copy)]
pub struct IntervalSlice<'a> {
    pub small: &'a [Frac64],
    pub big: &'a [Frac],
    pub bloom: &'a [u64],
    pub flags: u8,
}

impl<'a> IntervalSlice<'a> {
    #[inline]
    pub const fn len(self) -> usize {
        self.small.len() + self.big.len()
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.small.is_empty() && self.big.is_empty()
    }

    #[inline]
    pub const fn has_zero(self) -> bool {
        (self.flags & FLAG_HAS_ZERO) != 0
    }

    #[inline]
    pub const fn has_one(self) -> bool {
        (self.flags & FLAG_HAS_ONE) != 0
    }

    #[inline]
    pub const fn has_pos(self) -> bool {
        (self.flags & FLAG_HAS_POS) != 0
    }

    #[inline]
    pub const fn has_int(self) -> bool {
        (self.flags & FLAG_HAS_INT) != 0
    }

    #[inline]
    pub const fn has_int_pos(self) -> bool {
        (self.flags & FLAG_HAS_INT_POS) != 0
    }

    #[inline]
    pub fn contains_f64(self, f: Frac64) -> bool {
        if self.small.len() <= 2 {
            return self.small.contains(&f);
        }
        if !self.bloom.is_empty() {
            let h = hash_frac64(f.num, f.den);
            let idx = usize::try_from(h & ((self.bloom.len() as u64) - 1)).unwrap_or(0);
            let mask =
                (1u64 << ((h >> 8) & 63)) | (1u64 << ((h >> 14) & 63)) | (1u64 << ((h >> 20) & 63));
            if (self.bloom[idx] & mask) != mask {
                return false;
            }
        }
        bsearch_frac64(self.small, f)
    }

    #[inline]
    pub fn contains(self, f: Frac) -> bool {
        if let (Ok(num), Ok(den)) = (u64::try_from(f.num), u64::try_from(f.den)) {
            return self.contains_f64(Frac64 { num, den });
        }
        self.big.binary_search(&f).is_ok()
    }

    #[inline]
    pub fn for_each<F>(self, mut visit: F) -> bool
    where
        F: FnMut(Frac) -> bool,
    {
        for &x in self.small {
            if visit(x.to_frac()) {
                return true;
            }
        }
        for &x in self.big {
            if visit(x) {
                return true;
            }
        }
        false
    }
}

struct LevelTable {
    small: Vec<Frac64>,
    small_off: Vec<u32>,
    big: Vec<Frac>,
    big_off: Vec<u32>,
    bloom: Vec<u64>,
    bloom_words: usize,
    flags: Vec<u8>,
}

impl LevelTable {
    #[inline]
    fn get(&self, code: usize) -> IntervalSlice<'_> {
        let s0 = self.small_off[code] as usize;
        let s1 = self.small_off[code + 1] as usize;
        let b0 = self.big_off[code] as usize;
        let b1 = self.big_off[code + 1] as usize;
        let bloom = if self.bloom_words == 0 {
            &[]
        } else {
            let start = code * self.bloom_words;
            &self.bloom[start..start + self.bloom_words]
        };
        IntervalSlice {
            small: &self.small[s0..s1],
            big: &self.big[b0..b1],
            bloom,
            flags: self.flags[code],
        }
    }

    fn from_sorted_vecs(entries: Vec<Vec<Frac>>, bloom_words: usize) -> Self {
        debug_assert!(bloom_words == 0 || bloom_words.is_power_of_two());
        let count = entries.len();
        let mut small_cap = 0usize;
        let mut big_cap = 0usize;
        for v in &entries {
            for &f in v {
                if f.to_frac64().is_some() {
                    small_cap += 1;
                } else {
                    big_cap += 1;
                }
            }
        }
        let mut small = Vec::with_capacity(small_cap);
        let mut small_off = Vec::with_capacity(count + 1);
        let mut big = Vec::with_capacity(big_cap);
        let mut big_off = Vec::with_capacity(count + 1);
        let mut bloom = vec![0u64; count * bloom_words];
        let mut flags = Vec::with_capacity(count);

        small_off.push(0);
        big_off.push(0);
        let mask_words = bloom_words.saturating_sub(1) as u64;

        for (code, v) in entries.into_iter().enumerate() {
            let mut fl = 0u8;
            let b_base = code * bloom_words;
            for f in v {
                if f.is_zero() {
                    fl |= FLAG_HAS_ZERO;
                } else {
                    fl |= FLAG_HAS_POS;
                    if f.is_one() {
                        fl |= FLAG_HAS_ONE;
                    }
                    if f.den == 1 {
                        fl |= FLAG_HAS_INT_POS;
                    }
                }
                if f.den == 1 {
                    fl |= FLAG_HAS_INT;
                }
                if let Some(f64) = f.to_frac64() {
                    if bloom_words > 0 {
                        let h = hash_frac64(f64.num, f64.den);
                        let word_idx = usize::try_from(h & mask_words).unwrap_or(0);
                        bloom[b_base + word_idx] |= (1u64 << ((h >> 8) & 63))
                            | (1u64 << ((h >> 14) & 63))
                            | (1u64 << ((h >> 20) & 63));
                    }
                    small.push(f64);
                } else {
                    big.push(f);
                }
            }
            flags.push(fl);
            small_off.push(idx32(small.len()));
            big_off.push(idx32(big.len()));
        }

        Self {
            small,
            small_off,
            big,
            big_off,
            bloom,
            bloom_words,
            flags,
        }
    }
}

/// Precomputed exact rational interval tables for all base-10 digit substrings of length 1..=4.
pub struct IntervalCache {
    pub rules: Rules,
    l1: LevelTable,
    l2: LevelTable,
    l3: LevelTable,
    l4: LevelTable,
}

fn combine_slices_into(
    left: IntervalSlice<'_>,
    right: IntervalSlice<'_>,
    rules: Rules,
    dst: &mut Vec<Frac>,
) {
    let mut emit_pair = |a: Frac, b: Frac| {
        let (sum_opt, diff_opt) = a.add_and_abs_diff(b);
        if let Some(r) = sum_opt {
            dst.push(r);
        }
        if let Some(r) = diff_opt {
            dst.push(r);
        }
        if let Some(r) = a.checked_mul(b) {
            dst.push(r);
        }
        if let Some(r) = a.checked_div(b) {
            dst.push(r);
        }
        let (pw, cnt) = a.pow(b, rules.fractional, rules.zero_to_zero);
        for item in pw.iter().take(cnt) {
            dst.push(*item);
        }
    };

    for &a64 in left.small {
        let a = a64.to_frac();
        for &b64 in right.small {
            emit_pair(a, b64.to_frac());
        }
        for &b in right.big {
            emit_pair(a, b);
        }
    }
    for &a in left.big {
        for &b64 in right.small {
            emit_pair(a, b64.to_frac());
        }
        for &b in right.big {
            emit_pair(a, b);
        }
    }
}

impl IntervalCache {
    pub fn build(rules: Rules) -> Self {
        let mut v1 = Vec::with_capacity(10);
        for d in 0u64..10 {
            v1.push(vec![Frac::from_u64(d)]);
        }
        let l1 = LevelTable::from_sorted_vecs(v1, 0);

        let v2: Vec<Vec<Frac>> = (0usize..100)
            .map(|code| {
                let d0 = code / 10;
                let d1 = code % 10;
                let mut cur = Vec::with_capacity(16);
                if rules.leading_zero || d0 != 0 {
                    cur.push(Frac::from_u64(code as u64));
                }
                combine_slices_into(l1.get(d0), l1.get(d1), rules, &mut cur);
                cur.sort_unstable();
                cur.dedup();
                cur
            })
            .collect();
        let l2 = LevelTable::from_sorted_vecs(v2, 2);

        let v3: Vec<Vec<Frac>> = (0usize..1000)
            .into_par_iter()
            .map(|code| {
                let d0 = code / 100;
                let d2 = code % 10;
                let c01 = code / 10;
                let c12 = code % 100;
                let mut cur = Vec::with_capacity(160);
                if rules.leading_zero || d0 != 0 {
                    cur.push(Frac::from_u64(code as u64));
                }
                combine_slices_into(l1.get(d0), l2.get(c12), rules, &mut cur);
                combine_slices_into(l2.get(c01), l1.get(d2), rules, &mut cur);
                cur.sort_unstable();
                cur.dedup();
                cur
            })
            .collect();
        let l3 = LevelTable::from_sorted_vecs(v3, 16);

        let v4: Vec<Vec<Frac>> = (0usize..10_000)
            .into_par_iter()
            .map_init(
                || Vec::with_capacity(4096),
                |scratch, code| {
                    scratch.clear();
                    let d0 = code / 1000;
                    let d3 = code % 10;
                    let c01 = code / 100;
                    let c23 = code % 100;
                    let c02 = code / 10;
                    let c13 = code % 1000;
                    if rules.leading_zero || d0 != 0 {
                        scratch.push(Frac::from_u64(code as u64));
                    }
                    combine_slices_into(l1.get(d0), l3.get(c13), rules, scratch);
                    combine_slices_into(l2.get(c01), l2.get(c23), rules, scratch);
                    combine_slices_into(l3.get(c02), l1.get(d3), rules, scratch);
                    scratch.sort_unstable();
                    scratch.dedup();
                    scratch.clone()
                },
            )
            .collect();
        let l4 = LevelTable::from_sorted_vecs(v4, 128);

        Self {
            rules,
            l1,
            l2,
            l3,
            l4,
        }
    }

    #[inline]
    pub fn get(&self, len: usize, code: usize) -> IntervalSlice<'_> {
        match len {
            1 => self.l1.get(code),
            2 => self.l2.get(code),
            3 => self.l3.get(code),
            4 => self.l4.get(code),
            _ => unreachable!("IntervalCache only covers lengths 1..=4, got {len}"),
        }
    }
}

/// Precomputed minimal base power `T = base^exp` for reuse across splits.
#[derive(Clone, Copy)]
pub struct PowerDecomp {
    pub base: Frac,
    pub exp: u64,
}

impl PowerDecomp {
    #[inline]
    pub fn of(t: Frac) -> Self {
        let (base, exp) = minimal_base_power(t);
        Self { base, exp }
    }
}

/// Checks if any `a in left` and `b in right` combine via `+`, `-`, `*`, `/`, `^` to equal `target`.
#[inline]
pub fn check_pair_slices(
    left: IntervalSlice<'_>,
    right: IntervalSlice<'_>,
    target: Frac,
    decomp: Option<PowerDecomp>,
    rules: Rules,
) -> bool {
    if left.is_empty() || right.is_empty() {
        return false;
    }
    if left.len() <= right.len() {
        let hit = left.for_each(|a| {
            let (sum_opt, diff_opt) = target.add_and_abs_diff(a);
            if let Some(need) = diff_opt
                && right.contains(need)
            {
                return true;
            }
            if let Some(need) = sum_opt
                && right.contains(need)
            {
                return true;
            }
            if a.is_zero() {
                if target.is_zero() {
                    return true;
                }
            } else if let Some(need) = target.checked_div(a) {
                if right.contains(need) {
                    return true;
                }
                if !target.is_zero() && right.contains(need.recip()) {
                    return true;
                }
            }
            false
        });
        if hit {
            return true;
        }
    } else {
        let hit = right.for_each(|b| {
            let (sum_opt, diff_opt) = target.add_and_abs_diff(b);
            if let Some(need) = diff_opt
                && left.contains(need)
            {
                return true;
            }
            if let Some(need) = sum_opt
                && left.contains(need)
            {
                return true;
            }
            if b.is_zero() {
                if target.is_zero() {
                    return true;
                }
            } else {
                if let Some(need) = target.checked_div(b)
                    && left.contains(need)
                {
                    return true;
                }
                if let Some(need) = target.checked_mul(b)
                    && left.contains(need)
                {
                    return true;
                }
            }
            false
        });
        if hit {
            return true;
        }
    }

    if target.is_zero() {
        let r_has_pos = if rules.fractional {
            right.has_pos()
        } else {
            right.has_int_pos()
        };
        return left.has_zero() && r_has_pos;
    }
    if target.is_one() {
        let r_has_valid = if rules.fractional {
            true
        } else {
            right.has_int()
        };
        if left.has_one() && r_has_valid {
            return true;
        }
        if right.has_zero() && (left.has_pos() || (rules.zero_to_zero && left.has_zero())) {
            return true;
        }
        return false;
    }

    if left.small.len() == 1
        && left.big.is_empty()
        && left.small[0].den == 1
        && left.small[0].num <= 9
    {
        let a = left.small[0].num;
        if a <= 1 {
            return false;
        }
        let Some(exp) = digit_log_frac(a, target) else {
            return false;
        };
        if !rules.fractional && exp.den > 1 {
            return false;
        }
        return right.contains(exp);
    }

    if right.small.len() == 1 && right.big.is_empty() && right.small[0].den == 1 {
        let b = right.small[0].num;
        if b == 0 {
            return false;
        }
        if b == 1 {
            return left.contains(target) || left.contains(target.recip());
        }
        let b128 = u128::from(b);
        let Some(rn) = exact_kth_root(target.num, b128) else {
            return false;
        };
        let Some(rd) = exact_kth_root(target.den, b128) else {
            return false;
        };
        let root = Frac { num: rn, den: rd };
        return left.contains(root) || left.contains(root.recip());
    }

    let pd = decomp.unwrap_or_else(|| PowerDecomp::of(target));
    let probe_left_first = left.len() <= right.len();
    let mut cur = Frac::ONE;
    for u in 1u64..=127 {
        let Some(next) = cur.checked_mul(pd.base) else {
            break;
        };
        cur = next;
        let exp = Frac::make(u128::from(pd.exp), u128::from(u));
        if !rules.fractional && exp.den > 1 {
            continue;
        }
        if probe_left_first {
            if (left.contains(cur) || left.contains(cur.recip())) && right.contains(exp) {
                return true;
            }
        } else if right.contains(exp) && (left.contains(cur) || left.contains(cur.recip())) {
            return true;
        }
    }
    false
}

/// For a decimal digit `a` in `2..=9`, solves `a^(+/-exp) == target` with rational `exp > 0`.
#[inline]
pub fn digit_log_frac(a: u64, target: Frac) -> Option<Frac> {
    if a <= 1 {
        return None;
    }
    let val = if target.den == 1 {
        target.num
    } else if target.num == 1 {
        target.den
    } else {
        return None;
    };
    if val <= 1 {
        return None;
    }
    let (base, degree): (u128, u128) = match a {
        4 => (2, 2),
        8 => (2, 3),
        9 => (3, 2),
        _ => (u128::from(a), 1),
    };
    if base == 2 {
        if !val.is_power_of_two() {
            return None;
        }
        let count = u128::from(val.trailing_zeros());
        return Some(Frac::make(count, degree));
    }
    let mut rem = val;
    let mut count = 0u128;
    while rem.is_multiple_of(base) {
        rem /= base;
        count += 1;
    }
    if rem != 1 {
        return None;
    }
    Some(Frac::make(count, degree))
}

/// Checks if any `a in left` and `b in right` (plain sorted slices) combine to `target`.
pub fn check_sorted_vecs(left: &[Frac], right: &[Frac], target: Frac) -> bool {
    if left.is_empty() || right.is_empty() {
        return false;
    }
    if left.len() <= right.len() {
        for &a in left {
            let (sum_opt, diff_opt) = target.add_and_abs_diff(a);
            if let Some(need) = diff_opt
                && right.binary_search(&need).is_ok()
            {
                return true;
            }
            if let Some(need) = sum_opt
                && right.binary_search(&need).is_ok()
            {
                return true;
            }
            if a.is_zero() {
                if target.is_zero() {
                    return true;
                }
            } else if let Some(need) = target.checked_div(a) {
                if right.binary_search(&need).is_ok() {
                    return true;
                }
                if !target.is_zero() && right.binary_search(&need.recip()).is_ok() {
                    return true;
                }
            }
        }
    } else {
        for &b in right {
            let (sum_opt, diff_opt) = target.add_and_abs_diff(b);
            if let Some(need) = diff_opt
                && left.binary_search(&need).is_ok()
            {
                return true;
            }
            if let Some(need) = sum_opt
                && left.binary_search(&need).is_ok()
            {
                return true;
            }
            if b.is_zero() {
                if target.is_zero() {
                    return true;
                }
            } else {
                if let Some(need) = target.checked_div(b)
                    && left.binary_search(&need).is_ok()
                {
                    return true;
                }
                if let Some(need) = target.checked_mul(b)
                    && left.binary_search(&need).is_ok()
                {
                    return true;
                }
            }
        }
    }

    if target.is_zero() {
        return left.binary_search(&Frac::ZERO).is_ok()
            && (right.len() > 1 || (right.len() == 1 && right[0].num > 0));
    }
    if target.is_one() {
        if left.binary_search(&Frac::ONE).is_ok() {
            return true;
        }
        if right.binary_search(&Frac::ZERO).is_ok()
            && (left.len() > 1 || (left.len() == 1 && left[0].num > 0))
        {
            return true;
        }
        return false;
    }

    let (base, k) = minimal_base_power(target);
    let mut cur = Frac::ONE;
    for u in 1u64..=127 {
        let Some(next) = cur.checked_mul(base) else {
            break;
        };
        cur = next;
        let exp = Frac::make(u128::from(k), u128::from(u));
        if right.binary_search(&exp).is_ok()
            && (left.binary_search(&cur).is_ok() || left.binary_search(&cur.recip()).is_ok())
        {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frac_arithmetic_matches_exact() {
        let a = Frac::make(6, 15);
        assert_eq!(a, Frac { num: 2, den: 5 });
        let b = Frac::make(9, 10);
        assert_eq!(a.checked_add(b), Some(Frac { num: 13, den: 10 }));
        assert_eq!(a.abs_diff(b), Some((Frac { num: 1, den: 2 }, false)));
        assert_eq!(b.abs_diff(a), Some((Frac { num: 1, den: 2 }, true)));
        assert_eq!(a.checked_mul(b), Some(Frac { num: 9, den: 25 }));
        assert_eq!(a.checked_div(b), Some(Frac { num: 4, den: 9 }));
        assert_eq!(a.add_and_abs_diff_ge(b), (a.checked_add(b), a.abs_diff(b)));
    }

    #[test]
    fn frac_intermediate_overflow_reduces_into_u128() {
        let a = Frac {
            num: u128::MAX - 2,
            den: 2,
        };
        let b = Frac { num: 5, den: 2 };
        let expected_sum = Frac {
            num: (1u128 << 127) + 1,
            den: 1,
        };
        assert_eq!(a.checked_add(b), Some(expected_sum));
        assert_eq!(a.add_and_abs_diff(b).0, Some(expected_sum));

        let big_a = Frac {
            num: u128::MAX - 2,
            den: 3,
        };
        let big_b = Frac {
            num: u128::MAX - 4,
            den: 5,
        };
        assert_eq!(big_a.checked_add(big_b), None);

        let g3 = 1u128 << 66;
        let m = 1u128 << 126;
        let a3 = Frac::make(m + 1, 3 * g3);
        let b3_num = 5 * ((m - 1) / 3) + 2;
        let (carry, hi, lo) = add_u256(mul_u128_wide(5, m), (0, 1));
        assert!(!carry);
        assert_eq!(mul_u128_wide(3, b3_num), (hi, lo));
        let b3 = Frac::make(b3_num, 5 * g3);
        assert!(a3.num.checked_mul(5).is_none());
        let expected_diff = Frac {
            num: 1,
            den: 15 * (g3 / 4),
        };
        assert_eq!(a3.abs_diff(b3), Some((expected_diff, true)));
        assert_eq!(b3.abs_diff(a3), Some((expected_diff, false)));
        assert_eq!(a3.add_and_abs_diff_ge(b3).1, Some((expected_diff, true)));

        let a4 = Frac {
            num: (1u128 << 127) + 1,
            den: 1,
        };
        let b4 = Frac {
            num: u128::MAX - 2,
            den: 2,
        };
        assert_eq!(a4.abs_diff(b4), Some((Frac { num: 5, den: 2 }, true)));
        assert_eq!(b4.abs_diff(a4), Some((Frac { num: 5, den: 2 }, false)));
        assert_eq!(
            a4.add_and_abs_diff_ge(b4),
            (None, Some((Frac { num: 5, den: 2 }, true)))
        );
    }

    #[test]
    fn exact_roots_and_powers() {
        assert_eq!(exact_kth_root(0, 3), Some(0));
        assert_eq!(exact_kth_root(1, 5), Some(1));
        assert_eq!(exact_kth_root(729, 3), Some(9));
        assert_eq!(exact_kth_root(729, 6), Some(3));
        assert_eq!(exact_kth_root(728, 3), None);
        assert_eq!(exact_kth_root(1u128 << 120, 120), Some(2));
        assert_eq!(exact_kth_root(1u128 << 120, 60), Some(4));
        assert_eq!(exact_kth_root(1u128 << 120, 7), None);
        let big = 3u128.pow(79);
        assert_eq!(exact_kth_root(big, 79), Some(3));
        assert_eq!(exact_kth_root(big + 2, 79), None);
        let big2 = 999_999_999_999_999_989u128;
        assert_eq!(exact_kth_root(big2 * big2, 2), Some(big2));
        assert_eq!(exact_kth_root(big2 * big2 + 1, 2), None);
        let big3 = 1_000_000_000_039u128;
        assert_eq!(exact_kth_root(big3 * big3 * big3, 3), Some(big3));
        assert_eq!(exact_kth_root(big3 * big3 * big3 - 1, 3), None);

        assert_eq!(minimal_base_power(Frac::ZERO), (Frac::ZERO, 1));
        assert_eq!(minimal_base_power(Frac::ONE), (Frac::ONE, 1));
        let (g, k) = minimal_base_power(Frac { num: 729, den: 64 });
        assert_eq!((g, k), (Frac { num: 3, den: 2 }, 6));
        assert_eq!(
            minimal_base_power(Frac { num: 12, den: 1 }),
            (Frac { num: 12, den: 1 }, 1)
        );
    }

    #[test]
    fn digit_log_frac_exact() {
        assert_eq!(
            digit_log_frac(4, Frac::from_u64(8)),
            Some(Frac { num: 3, den: 2 })
        );
        assert_eq!(
            digit_log_frac(8, Frac::from_u64(4)),
            Some(Frac { num: 2, den: 3 })
        );
        assert_eq!(
            digit_log_frac(9, Frac::from_u64(27)),
            Some(Frac { num: 3, den: 2 })
        );
        assert_eq!(
            digit_log_frac(2, Frac { num: 1, den: 8 }),
            Some(Frac::from_u64(3))
        );
        assert_eq!(
            digit_log_frac(6, Frac::from_u64(36)),
            Some(Frac::from_u64(2))
        );
        assert_eq!(digit_log_frac(6, Frac::from_u64(12)), None);
        assert_eq!(digit_log_frac(1, Frac::from_u64(1)), None);
    }

    #[test]
    fn interval_cache_matches_bruteforce() {
        let rules = Rules::default();
        let cache = IntervalCache::build(rules);
        let s23 = cache.get(2, 23);
        assert!(s23.contains(Frac::from_u64(23)));
        assert!(s23.contains(Frac::from_u64(5)));
        assert!(s23.contains(Frac::from_u64(1)));
        assert!(s23.contains(Frac::from_u64(6)));
        assert!(s23.contains(Frac::from_u64(8)));
        assert!(s23.contains(Frac { num: 1, den: 8 }));
        assert!(s23.contains(Frac { num: 2, den: 3 }));
        assert!(!s23.contains(Frac::from_u64(7)));

        let s45 = cache.get(2, 45);
        for target in 0u64..120 {
            let t = Frac::from_u64(target);
            let fast = check_pair_slices(s23, s45, t, None, rules);
            let mut brute = false;
            s23.for_each(|a| {
                s45.for_each(|b| {
                    if a.checked_add(b) == Some(t)
                        || a.abs_diff_val(b) == Some(t)
                        || a.checked_mul(b) == Some(t)
                        || a.checked_div(b) == Some(t)
                    {
                        brute = true;
                        return true;
                    }
                    let (pw, cnt) = a.pow(b, rules.fractional, rules.zero_to_zero);
                    if pw[..cnt].contains(&t) {
                        brute = true;
                        return true;
                    }
                    false
                })
            });
            assert_eq!(fast, brute, "mismatch at target {target}");
        }
    }
}
