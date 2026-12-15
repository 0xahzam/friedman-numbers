use std::array::from_fn;
use std::cmp::Ordering;

use smallvec::SmallVec;

use crate::concat_digits;
use crate::frac::{
    Frac, add_u256, gcd_u64, gcd_u128, minimal_base_power, mul_mod_u128, mul_u128_wide, pow_u128,
    reduce_u257_frac, sub_u256_ge,
};

const SMALL_PRIMES: [u64; 46] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199,
];

const I128_MAX_U: u128 = u128::MAX >> 1;

#[inline]
fn mulmod64(a: u64, b: u64, m: u64) -> u64 {
    let r = (u128::from(a) * u128::from(b)) % u128::from(m);
    u64::try_from(r).unwrap_or(0)
}

#[inline]
fn powmod64(mut a: u64, mut d: u64, m: u64) -> u64 {
    let mut r = 1u64;
    while d > 0 {
        if (d & 1) != 0 {
            r = mulmod64(r, a, m);
        }
        a = mulmod64(a, a, m);
        d >>= 1;
    }
    r
}

pub fn is_prime64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p {
            return true;
        }
        if n.is_multiple_of(p) {
            return false;
        }
    }
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;
    for a in [2u64, 325, 9375, 28178, 450_775, 9_780_504, 1_795_265_022] {
        if a.is_multiple_of(n) {
            continue;
        }
        let mut x = powmod64(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut comp = true;
        for _ in 1..s {
            x = mulmod64(x, x, n);
            if x == n - 1 {
                comp = false;
                break;
            }
        }
        if comp {
            return false;
        }
    }
    true
}

fn pollard_rho64(n: u64) -> u64 {
    if (n & 1) == 0 {
        return 2;
    }
    let n128 = u128::from(n);
    for c in 1u64.. {
        let mut x = 2u64;
        let mut y = 2u64;
        let mut d = 1u64;
        let step = |v: u64| -> u64 {
            let r = (u128::from(v) * u128::from(v) + u128::from(c)) % n128;
            u64::try_from(r).unwrap_or(0)
        };
        while d == 1 {
            x = step(x);
            y = step(step(y));
            d = gcd_u64(x.abs_diff(y), n);
        }
        if d != n {
            return d;
        }
    }
    unreachable!("pollard_rho64 failed to split composite {n}")
}

fn factor64_rec(n: u64, out: &mut SmallVec<[u64; 16]>) {
    if n <= 1 {
        return;
    }
    if is_prime64(n) {
        out.push(n);
        return;
    }
    let d = pollard_rho64(n);
    factor64_rec(d, out);
    factor64_rec(n / d, out);
}

/// 128-bit Montgomery arithmetic for odd modulus `n > 1`.
#[derive(Clone, Copy)]
struct Mont128 {
    n: u128,
    n_neg_inv: u128,
    r1: u128,
    r2: u128,
}

impl Mont128 {
    #[inline]
    fn new(n: u128) -> Self {
        debug_assert!(n > 1 && (n & 1) == 1);
        let mut inv = 1u128;
        for _ in 0..7 {
            inv = inv.wrapping_mul(2u128.wrapping_sub(n.wrapping_mul(inv)));
        }
        let n_neg_inv = inv.wrapping_neg();
        let r1 = n.wrapping_neg() % n;
        let r2 = mul_mod_u128(r1, r1, n);
        Self {
            n,
            n_neg_inv,
            r1,
            r2,
        }
    }

    #[inline]
    fn reduce(self, t_hi: u128, t_lo: u128) -> u128 {
        let m = t_lo.wrapping_mul(self.n_neg_inv);
        let (mn_hi, mn_lo) = mul_u128_wide(m, self.n);
        let (_, c0) = t_lo.overflowing_add(mn_lo);
        let (hi1, c1) = t_hi.overflowing_add(mn_hi);
        let (hi, c2) = hi1.overflowing_add(u128::from(c0));
        if c1 || c2 || hi >= self.n {
            hi.wrapping_sub(self.n)
        } else {
            hi
        }
    }

    #[inline]
    fn mul(self, a: u128, b: u128) -> u128 {
        let (hi, lo) = mul_u128_wide(a, b);
        self.reduce(hi, lo)
    }

    #[inline]
    fn to_mont(self, x: u128) -> u128 {
        self.mul(x % self.n, self.r2)
    }

    #[inline]
    fn pow_mont(self, mut base_m: u128, mut exp: u128) -> u128 {
        let mut res = self.r1;
        while exp > 0 {
            if (exp & 1) != 0 {
                res = self.mul(res, base_m);
            }
            base_m = self.mul(base_m, base_m);
            exp >>= 1;
        }
        res
    }
}

#[inline]
fn add_mod128(a: u128, b: u128, m: u128) -> u128 {
    if a >= m - b { a - (m - b) } else { a + b }
}

#[inline]
fn sub_mod128(a: u128, b: u128, m: u128) -> u128 {
    if a >= b { a - b } else { a + (m - b) }
}

#[inline]
fn half_mod128(x: u128, m: u128) -> u128 {
    if (x & 1) == 0 {
        x >> 1
    } else {
        (x >> 1) + (m >> 1) + 1
    }
}

/// Jacobi symbol `(d / n)` for odd `n > 1` and signed `d = (-1)^neg * abs_d`.
fn jacobi_signed_u128(abs_d: u128, neg: bool, mut n: u128) -> i8 {
    let mut result = if neg && (n & 3) == 3 { -1i8 } else { 1i8 };
    let mut a = abs_d % n;
    while a != 0 {
        let tz = a.trailing_zeros();
        a >>= tz;
        if (tz & 1) != 0 {
            let n8 = n & 7;
            if n8 == 3 || n8 == 5 {
                result = -result;
            }
        }
        if (a & 3) == 3 && (n & 3) == 3 {
            result = -result;
        }
        let tmp = a;
        a = n % a;
        n = tmp;
    }
    if n == 1 { result } else { 0 }
}

/// Strong Lucas probable prime test (Selfridge's Method A) for odd non-square `n > u64::MAX`.
fn strong_lucas_u128(n: u128, mont: Mont128) -> bool {
    let root = n.isqrt();
    if root * root == n {
        return false;
    }
    let mut abs_d = 5u128;
    let mut neg_d = false;
    loop {
        let j = jacobi_signed_u128(abs_d, neg_d, n);
        if j == 0 {
            return abs_d >= n;
        }
        if j == -1 {
            break;
        }
        abs_d += 2;
        neg_d = !neg_d;
    }

    let d_mod = if neg_d { n - (abs_d % n) } else { abs_d % n };
    let q_mod = if neg_d {
        ((1 + abs_d) / 4) % n
    } else {
        let abs_q = (abs_d - 1) / 4;
        n - (abs_q % n)
    };
    let d_m = mont.to_mont(d_mod);
    let q_m = mont.to_mont(q_mod);

    let n_plus_1 = n + 1;
    let s = n_plus_1.trailing_zeros();
    let d = n_plus_1 >> s;

    let mut u = mont.r1;
    let mut v = mont.r1;
    let mut qk = q_m;
    let bits = 128 - d.leading_zeros();
    for shift in (0..bits.saturating_sub(1)).rev() {
        u = mont.mul(u, v);
        let two_qk = add_mod128(qk, qk, n);
        v = sub_mod128(mont.mul(v, v), two_qk, n);
        qk = mont.mul(qk, qk);

        if ((d >> shift) & 1) != 0 {
            let u_next = half_mod128(add_mod128(u, v, n), n);
            let du = mont.mul(d_m, u);
            let v_next = half_mod128(add_mod128(du, v, n), n);
            u = u_next;
            v = v_next;
            qk = mont.mul(qk, q_m);
        }
    }

    if u == 0 || v == 0 {
        return true;
    }
    for _ in 1..s {
        let two_qk = add_mod128(qk, qk, n);
        v = sub_mod128(mont.mul(v, v), two_qk, n);
        if v == 0 {
            return true;
        }
        qk = mont.mul(qk, qk);
    }
    false
}

/// Baillie-PSW (strong Lucas + Miller-Rabin with the first 12 primes).
/// Deterministic across `u64` and has no known pseudoprimes below `2^128`.
pub fn is_prime128(n: u128) -> bool {
    if let Ok(n64) = u64::try_from(n) {
        return is_prime64(n64);
    }
    for p in [2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p {
            return true;
        }
        if n.is_multiple_of(p) {
            return false;
        }
    }
    let mont = Mont128::new(n);
    let neg_one_m = n - mont.r1;
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;
    for a in [2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if a.is_multiple_of(n) {
            continue;
        }
        let mut x = mont.pow_mont(mont.to_mont(a), d);
        if x == mont.r1 || x == neg_one_m {
            continue;
        }
        let mut comp = true;
        for _ in 1..s {
            x = mont.mul(x, x);
            if x == neg_one_m {
                comp = false;
                break;
            }
        }
        if comp {
            return false;
        }
    }
    strong_lucas_u128(n, mont)
}

/// Brent's Pollard-rho in 128-bit Montgomery form with a bounded step budget so hard
/// >100-bit semiprimes cannot stall a search. Returns `None` if no factor is found within budget.
fn pollard_rho128(n: u128) -> Option<u128> {
    if (n & 1) == 0 {
        return Some(2);
    }
    let mont = Mont128::new(n);
    const MAX_ITERS: u64 = 1 << 19;
    let mut total_iters = 0u64;
    for c in 1u128..=16 {
        let c_m = mont.to_mont(c);
        let mut y = mont.to_mont(2);
        let mut r = 1u64;
        let mut q = mont.r1;
        let mut g = 1u128;
        let mut ys = y;
        let mut x = y;
        let step = |v: u128| -> u128 { add_mod128(mont.mul(v, v), c_m, n) };
        while g == 1 && total_iters < MAX_ITERS {
            x = y;
            let lim_r = r.min(MAX_ITERS - total_iters);
            for _ in 0..lim_r {
                y = step(y);
            }
            total_iters += lim_r;
            let mut k = 0u64;
            while k < r && g == 1 && total_iters < MAX_ITERS {
                ys = y;
                let lim = (r - k).min(128).min(MAX_ITERS - total_iters);
                for _ in 0..lim {
                    y = step(y);
                    q = mont.mul(q, x.abs_diff(y));
                }
                g = gcd_u128(q, n);
                k += lim;
                total_iters += lim;
            }
            let Some(next_r) = r.checked_shl(1) else {
                break;
            };
            r = next_r;
        }
        if g == n {
            loop {
                ys = step(ys);
                g = gcd_u128(x.abs_diff(ys), n);
                if g > 1 {
                    break;
                }
            }
        }
        if g > 1 && g < n {
            return Some(g);
        }
        if total_iters >= MAX_ITERS {
            return None;
        }
    }
    None
}

fn factor128_rec(n: u128, out: &mut SmallVec<[u128; 16]>) {
    if n <= 1 {
        return;
    }
    if let Ok(n64) = u64::try_from(n) {
        let mut p64 = SmallVec::<[u64; 16]>::new();
        factor64_rec(n64, &mut p64);
        for p in p64 {
            out.push(u128::from(p));
        }
        return;
    }
    if is_prime128(n) {
        out.push(n);
        return;
    }
    if let Some(d) = pollard_rho128(n) {
        factor128_rec(d, out);
        factor128_rec(n / d, out);
    } else {
        out.push(n);
    }
}

/// Signed reduced rational exponent `n / d` (`d > 0`, `|n|, d <= i128::MAX`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SFrac {
    pub num: i128,
    pub den: u128,
}

impl SFrac {
    pub const ZERO: Self = Self { num: 0, den: 1 };

    #[inline]
    pub fn from_signed_parts(neg: bool, abs_num: u128, den: u128) -> Option<Self> {
        debug_assert!(den != 0);
        if abs_num == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd_u128(abs_num, den);
        let rn = abs_num / g;
        let rd = den / g;
        if rn > I128_MAX_U || rd > I128_MAX_U {
            return None;
        }
        let ni = i128::try_from(rn).ok()?;
        Some(Self {
            num: if neg { -ni } else { ni },
            den: rd,
        })
    }

    #[inline]
    pub fn make(n: i128, d: u128) -> Option<Self> {
        Self::from_signed_parts(n < 0, n.unsigned_abs(), d)
    }

    #[inline]
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.num == 0 {
            return Some(rhs);
        }
        if rhs.num == 0 {
            return Some(self);
        }
        let a_neg = self.num < 0;
        let b_neg = rhs.num < 0;
        let an = self.num.unsigned_abs();
        let bn = rhs.num.unsigned_abs();
        let g = gcd_u128(self.den, rhs.den);
        let da = self.den / g;
        let db = rhs.den / g;

        let t1 = mul_u128_wide(an, db);
        let t2 = mul_u128_wide(bn, da);
        let den = mul_u128_wide(da, rhs.den);

        let (res_neg, top, n_hi, n_lo) = if a_neg == b_neg {
            let (c, hi, lo) = add_u256(t1, t2);
            (a_neg, c, hi, lo)
        } else {
            match t1.cmp(&t2) {
                Ordering::Equal => return Some(Self::ZERO),
                Ordering::Greater => {
                    let (hi, lo) = sub_u256_ge(t1, t2);
                    (a_neg, false, hi, lo)
                }
                Ordering::Less => {
                    let (hi, lo) = sub_u256_ge(t2, t1);
                    (b_neg, false, hi, lo)
                }
            }
        };

        let red = reduce_u257_frac(top, n_hi, n_lo, den.0, den.1, g)?;
        if red.num > I128_MAX_U || red.den > I128_MAX_U {
            return None;
        }
        let ni = i128::try_from(red.num).ok()?;
        Some(Self {
            num: if res_neg { -ni } else { ni },
            den: red.den,
        })
    }

    #[inline]
    pub fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Self::ZERO);
        }
        let an = self.num.unsigned_abs();
        let bn = rhs.num.unsigned_abs();
        let neg = (self.num < 0) ^ (rhs.num < 0);
        let g1 = gcd_u128(an, rhs.den);
        let g2 = gcd_u128(bn, self.den);
        let num = (an / g1).checked_mul(bn / g2)?;
        let den = (self.den / g2).checked_mul(rhs.den / g1)?;
        if num > I128_MAX_U || den > I128_MAX_U {
            return None;
        }
        let ni = i128::try_from(num).ok()?;
        Some(Self {
            num: if neg { -ni } else { ni },
            den,
        })
    }
}

/// Prime-power factor `p^e`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Factor {
    pub p: u128,
    pub e: SFrac,
}

/// Positive multiplicative radical: `prod_i p_i^{e_i}` with sorted distinct `p_i` and `e_i != 0`.
#[derive(Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Radical {
    pub factors: SmallVec<[Factor; 4]>,
}

fn factor_u64_into(mut x: u64, sign: i64, out: &mut SmallVec<[Factor; 4]>) {
    if x <= 1 {
        return;
    }
    for &p in &SMALL_PRIMES {
        if p * p > x {
            break;
        }
        if x.is_multiple_of(p) {
            let mut cnt = 0i64;
            while x.is_multiple_of(p) {
                x /= p;
                cnt += 1;
            }
            out.push(Factor {
                p: u128::from(p),
                e: SFrac {
                    num: i128::from(sign * cnt),
                    den: 1,
                },
            });
        }
    }
    if x <= 1 {
        return;
    }
    let mut primes = SmallVec::<[u64; 16]>::new();
    factor64_rec(x, &mut primes);
    primes.sort_unstable();
    let mut i = 0;
    while i < primes.len() {
        let mut j = i + 1;
        while j < primes.len() && primes[j] == primes[i] {
            j += 1;
        }
        let cnt = i128::try_from(j - i).unwrap_or(1);
        out.push(Factor {
            p: u128::from(primes[i]),
            e: SFrac {
                num: i128::from(sign) * cnt,
                den: 1,
            },
        });
        i = j;
    }
}

fn factor_u128_into(mut x: u128, sign: i64, out: &mut SmallVec<[Factor; 4]>) {
    if x <= 1 {
        return;
    }
    if let Ok(x64) = u64::try_from(x) {
        factor_u64_into(x64, sign, out);
        return;
    }
    for &p in &SMALL_PRIMES {
        let p128 = u128::from(p);
        if p128 * p128 > x {
            break;
        }
        if x.is_multiple_of(p128) {
            let mut cnt = 0i64;
            while x.is_multiple_of(p128) {
                x /= p128;
                cnt += 1;
            }
            out.push(Factor {
                p: p128,
                e: SFrac {
                    num: i128::from(sign * cnt),
                    den: 1,
                },
            });
            if let Ok(x64) = u64::try_from(x) {
                factor_u64_into(x64, sign, out);
                return;
            }
        }
    }
    if x <= 1 {
        return;
    }
    let mut mult = i128::from(sign);
    if x > u128::from(u64::MAX) {
        let (base, exponent) = minimal_base_power(Frac::from_u128(x));
        x = base.num;
        mult *= i128::from(exponent);
    }
    let mut primes = SmallVec::<[u128; 16]>::new();
    factor128_rec(x, &mut primes);
    primes.sort_unstable();
    let mut i = 0;
    while i < primes.len() {
        let mut j = i + 1;
        while j < primes.len() && primes[j] == primes[i] {
            j += 1;
        }
        let cnt = i128::try_from(j - i).unwrap_or(1);
        out.push(Factor {
            p: primes[i],
            e: SFrac {
                num: mult * cnt,
                den: 1,
            },
        });
        i = j;
    }
}

pub fn rad_from_frac(q: Frac) -> Radical {
    debug_assert!(q.num > 0, "rad_from_frac requires a positive fraction");
    let mut factors = SmallVec::<[Factor; 4]>::new();
    factor_u128_into(q.num, 1, &mut factors);
    factor_u128_into(q.den, -1, &mut factors);
    factors.sort_unstable();
    debug_assert!(
        factors.windows(2).all(|w| w[0].p != w[1].p),
        "rad_from_frac received an unreduced fraction {q:?}"
    );
    Radical { factors }
}

pub fn rad_mul_div(a: &Radical, b: &Radical, is_div: bool, out: &mut Radical) -> bool {
    out.factors.clear();
    let mut i = 0;
    let mut j = 0;
    while i < a.factors.len() && j < b.factors.len() {
        let af = a.factors[i];
        let bf = b.factors[j];
        if af.p < bf.p {
            out.factors.push(af);
            i += 1;
        } else if bf.p < af.p {
            let mut fac = bf;
            if is_div {
                fac.e.num = -fac.e.num;
            }
            out.factors.push(fac);
            j += 1;
        } else {
            let mut be = bf.e;
            if is_div {
                be.num = -be.num;
            }
            let Some(s) = af.e.checked_add(be) else {
                return false;
            };
            if s.num != 0 {
                out.factors.push(Factor { p: af.p, e: s });
            }
            i += 1;
            j += 1;
        }
    }
    while i < a.factors.len() {
        out.factors.push(a.factors[i]);
        i += 1;
    }
    while j < b.factors.len() {
        let mut fac = b.factors[j];
        if is_div {
            fac.e.num = -fac.e.num;
        }
        out.factors.push(fac);
        j += 1;
    }
    true
}

pub fn rad_pow_frac(a: &Radical, b: Frac, neg_exp: bool, out: &mut Radical) -> bool {
    if b.is_zero() {
        out.factors.clear();
        return true;
    }
    if b.num > I128_MAX_U || b.den > I128_MAX_U {
        return false;
    }
    let Ok(bn) = i128::try_from(b.num) else {
        return false;
    };
    let sb = SFrac {
        num: if neg_exp { -bn } else { bn },
        den: b.den,
    };
    out.factors.clear();
    for &fac in &a.factors {
        let Some(ne) = fac.e.checked_mul(sb) else {
            return false;
        };
        if ne.num != 0 {
            out.factors.push(Factor { p: fac.p, e: ne });
        }
    }
    true
}

pub fn rad_to_frac(r: &Radical) -> Option<Frac> {
    let mut num = 1u128;
    let mut den = 1u128;
    for &fac in &r.factors {
        if fac.e.den != 1 {
            return None;
        }
        let ae = fac.e.num.unsigned_abs();
        let pw = pow_u128(fac.p, ae)?;
        if fac.e.num > 0 {
            num = num.checked_mul(pw)?;
        } else {
            den = den.checked_mul(pw)?;
        }
    }
    Some(Frac::make(num, den))
}

/// Checks whether any radical combination across `(sl, rl)` and `(sr, rr)` satisfies `pred`:
/// `R (*, /) R`, `S (*, /) R`, and `R (*, /, ^, P) S`.
pub fn rad_split_hits<P>(
    sl: &[Frac],
    rl: &[Radical],
    sr: &[Frac],
    rr: &[Radical],
    tmp: &mut Radical,
    mut pred: P,
) -> bool
where
    P: FnMut(&Radical) -> bool,
{
    if !rl.is_empty() && !rr.is_empty() {
        for a in rl {
            for b in rr {
                if rad_mul_div(a, b, false, tmp) && pred(tmp) {
                    return true;
                }
                if rad_mul_div(a, b, true, tmp) && pred(tmp) {
                    return true;
                }
            }
        }
    }
    if !rr.is_empty() {
        for &a in sl {
            if a.is_zero() {
                continue;
            }
            let ra = rad_from_frac(a);
            for b in rr {
                if rad_mul_div(&ra, b, false, tmp) && pred(tmp) {
                    return true;
                }
                if rad_mul_div(&ra, b, true, tmp) && pred(tmp) {
                    return true;
                }
            }
        }
    }
    if !rl.is_empty() {
        for &b in sr {
            if b.is_zero() {
                continue;
            }
            let rb = rad_from_frac(b);
            for a in rl {
                if rad_mul_div(a, &rb, false, tmp) && pred(tmp) {
                    return true;
                }
                if rad_mul_div(a, &rb, true, tmp) && pred(tmp) {
                    return true;
                }
                if rad_pow_frac(a, b, false, tmp) && pred(tmp) {
                    return true;
                }
                if rad_pow_frac(a, b, true, tmp) && pred(tmp) {
                    return true;
                }
            }
        }
    }
    false
}

pub type RadicalTables<const N: usize> = ([[Vec<Frac>; N]; N], [[Vec<Radical>; N]; N]);

/// Tabulates exact rational and multiplicative-radical interval sets up to length `N - 2`.
/// Complete for `N <= 7` (a radical requires at least 3 digits, so no length `<= 5` interval
/// can combine two radicals via `R (*, /) R`).
pub fn build_radical_tables<const N: usize>(d: &[u8; N]) -> RadicalTables<N> {
    const { assert!(N <= 7, "build_radical_tables assumes N <= 7") };
    let mut s: [[Vec<Frac>; N]; N] = from_fn(|_| from_fn(|_| Vec::new()));
    let mut r: [[Vec<Radical>; N]; N] = from_fn(|_| from_fn(|_| Vec::new()));

    for i in 0..N {
        s[i][i].push(Frac::from_u64(u64::from(d[i])));
    }

    let push_rad_or_frac = |rad: &Radical, sdst: &mut Vec<Frac>, rdst: &mut Vec<Radical>| {
        if let Some(f) = rad_to_frac(rad) {
            sdst.push(f);
        } else {
            rdst.push(rad.clone());
        }
    };

    let mut tmp_r = Radical::default();

    for len in 2..=N - 2 {
        for i in 0..=N - len {
            let j = i + len - 1;
            let mut cur_s = Vec::new();
            let mut cur_r = Vec::new();

            if d[i] != 0 {
                cur_s.push(Frac::from_u64(concat_digits(&d[i..=j])));
            }

            for m in i..j {
                // 1) Frac op Frac
                for &a in &s[i][m] {
                    let mut ra: Option<Radical> = None;
                    for &b in &s[m + 1][j] {
                        let (sum_opt, diff_opt) = a.add_and_abs_diff(b);
                        if let Some(fr) = sum_opt {
                            cur_s.push(fr);
                        }
                        if let Some(fr) = diff_opt {
                            cur_s.push(fr);
                        }
                        if let Some(fr) = a.checked_mul(b) {
                            cur_s.push(fr);
                        }
                        if let Some(fr) = a.checked_div(b) {
                            cur_s.push(fr);
                        }
                        let (fp, pc) = a.pow(b, true, false);
                        if pc > 0 {
                            for item in fp.iter().take(pc) {
                                cur_s.push(*item);
                            }
                        } else if !a.is_zero() && !a.is_one() && !b.is_zero() {
                            let ra_ref = ra.get_or_insert_with(|| rad_from_frac(a));
                            if rad_pow_frac(ra_ref, b, false, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                            if rad_pow_frac(ra_ref, b, true, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                        }
                    }
                }
                // 2) Frac (*, /) Radical
                if !r[m + 1][j].is_empty() {
                    for &a in &s[i][m] {
                        if a.is_zero() {
                            cur_s.push(Frac::ZERO);
                            continue;
                        }
                        let ra = rad_from_frac(a);
                        for rb in &r[m + 1][j] {
                            if rad_mul_div(&ra, rb, false, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                            if rad_mul_div(&ra, rb, true, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                        }
                    }
                }
                // 3) Radical (*, /, ^) Frac
                if !r[i][m].is_empty() {
                    for &b in &s[m + 1][j] {
                        if b.is_zero() {
                            cur_s.push(Frac::ZERO);
                            cur_s.push(Frac::ONE);
                            continue;
                        }
                        let rb = rad_from_frac(b);
                        for ra in &r[i][m] {
                            if rad_mul_div(ra, &rb, false, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                            if rad_mul_div(ra, &rb, true, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                            if rad_pow_frac(ra, b, false, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                            if rad_pow_frac(ra, b, true, &mut tmp_r) {
                                push_rad_or_frac(&tmp_r, &mut cur_s, &mut cur_r);
                            }
                        }
                    }
                }
            }

            cur_s.sort_unstable();
            cur_s.dedup();
            cur_r.sort_unstable();
            cur_r.dedup();
            s[i][j] = cur_s;
            r[i][j] = cur_r;
        }
    }

    (s, r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bpsw_rejects_12base_pseudoprime_and_accepts_large_primes() {
        // Sorenson-Webster 12-base strong pseudoprime: 399165290221 * 798330580441.
        let psi12 = 318_665_857_834_031_151_167_461u128;
        assert!(!is_prime128(psi12));
        let rad = rad_from_frac(Frac::from_u128(psi12));
        assert_eq!(rad.factors.len(), 2);
        assert_eq!(rad.factors[0].p, 399_165_290_221);
        assert_eq!(rad.factors[1].p, 798_330_580_441);

        // Mersenne primes M89, M107, M127.
        assert!(is_prime128((1u128 << 89) - 1));
        assert!(is_prime128((1u128 << 107) - 1));
        assert!(is_prime128((1u128 << 127) - 1));
        assert!(!is_prime128(u128::MAX));
    }

    #[test]
    fn factor_large_composites_beyond_u64() {
        let p1 = 34_359_738_421u128;
        let p2 = 34_359_738_451u128;
        assert!(is_prime128(p1));
        assert!(is_prime128(p2));
        let prod = p1 * p2 * p1;
        assert!(prod > u128::from(u64::MAX));
        assert!(!is_prime128(prod));

        let rad = rad_from_frac(Frac::from_u128(prod));
        assert_eq!(rad.factors.len(), 2);
        assert_eq!(rad.factors[0].p, p1);
        assert_eq!(rad.factors[0].e, SFrac { num: 2, den: 1 });
        assert_eq!(rad.factors[1].p, p2);
        assert_eq!(rad.factors[1].e, SFrac { num: 1, den: 1 });
        assert_eq!(rad_to_frac(&rad), Some(Frac::from_u128(prod)));
    }

    #[test]
    fn sfrac_edge_cases() {
        // i128::MIN / 2^127 == -1 / 1.
        assert_eq!(
            SFrac::make(i128::MIN, 1u128 << 127),
            Some(SFrac { num: -1, den: 1 })
        );
        // (i128::MAX - 1) / 2 + (i128::MAX - 1) / 2 == (i128::MAX - 1) / 1.
        let half = SFrac {
            num: i128::MAX - 1,
            den: 2,
        };
        assert_eq!(
            half.checked_add(half),
            Some(SFrac {
                num: i128::MAX - 1,
                den: 1
            })
        );
    }

    #[test]
    fn radical_pow_and_mul_cancel_exact() {
        let r9 = rad_from_frac(Frac::from_u64(9));
        let mut r9_48 = Radical::default();
        assert!(rad_pow_frac(&r9, Frac::from_u64(48), false, &mut r9_48));
        assert_eq!(rad_to_frac(&r9_48), None);
        let mut root = Radical::default();
        assert!(rad_pow_frac(
            &r9_48,
            Frac { num: 1, den: 8 },
            false,
            &mut root
        ));
        assert_eq!(rad_to_frac(&root), Some(Frac::from_u64(531_441)));

        // 2^(1/2) * 8^(5/2) == 2^(1/2 + 15/2) == 2^8 == 256.
        let mut lhs = Radical::default();
        let mut rhs = Radical::default();
        let mut prod = Radical::default();
        assert!(rad_pow_frac(
            &rad_from_frac(Frac::from_u64(2)),
            Frac { num: 1, den: 2 },
            false,
            &mut lhs
        ));
        assert!(rad_pow_frac(
            &rad_from_frac(Frac::from_u64(8)),
            Frac { num: 5, den: 2 },
            false,
            &mut rhs
        ));
        assert!(rad_mul_div(&lhs, &rhs, false, &mut prod));
        assert_eq!(rad_to_frac(&prod), Some(Frac::from_u64(256)));
    }
}
