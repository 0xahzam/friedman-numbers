use std::cmp::Ordering;
use std::process;

use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use friedman_numbers::frac::exact_kth_root;

const MAX_MULTIPLIER: usize = 10_000;
const MAX_MULTIPLIER_U32: u32 = 10_000;

fn die(msg: &str) -> ! {
    eprintln!("density-audit error: {msg}");
    process::exit(1);
}

/// Fixed-width 1024-bit unsigned integer (16 little-endian u64 limbs).
/// Represents all nonnegative integers strictly less than 2^1024 with zero heap allocations.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct U1024([u64; 16]);

impl U1024 {
    const ZERO: Self = Self([0; 16]);
    const ONE: Self = {
        let mut w = [0; 16];
        w[0] = 1;
        Self(w)
    };

    #[inline]
    const fn from_u64(v: u64) -> Self {
        let mut w = [0; 16];
        w[0] = v;
        Self(w)
    }

    #[inline]
    fn from_u128(v: u128) -> Self {
        let mut w = [0; 16];
        w[0] = u64::try_from(v & u128::from(u64::MAX)).unwrap_or(0);
        w[1] = u64::try_from(v >> 64).unwrap_or(0);
        Self(w)
    }

    #[inline]
    fn is_zero(&self) -> bool {
        self.0.iter().all(|&x| x == 0)
    }

    #[inline]
    fn as_u64(&self) -> Option<u64> {
        if self.0[1..].iter().all(|&x| x == 0) {
            Some(self.0[0])
        } else {
            None
        }
    }

    #[inline]
    fn as_u128(&self) -> Option<u128> {
        if self.0[2..].iter().all(|&x| x == 0) {
            Some(u128::from(self.0[0]) | (u128::from(self.0[1]) << 64))
        } else {
            None
        }
    }

    #[inline]
    fn top_limb(&self) -> usize {
        for i in (0..16).rev() {
            if self.0[i] != 0 {
                return i;
            }
        }
        0
    }

    #[inline]
    fn bit_len(&self) -> u32 {
        for i in (0..16).rev() {
            if self.0[i] != 0 {
                let limb_bits = 64 - self.0[i].leading_zeros();
                return u32::try_from(i).unwrap_or(0) * 64 + limb_bits;
            }
        }
        0
    }

    #[inline]
    fn trailing_zeros(&self) -> u32 {
        for (i, &w) in self.0.iter().enumerate() {
            if w != 0 {
                return u32::try_from(i).unwrap_or(0) * 64 + w.trailing_zeros();
            }
        }
        1024
    }

    fn shr(&self, shift: u32) -> Self {
        if shift >= 1024 {
            return Self::ZERO;
        }
        let word_shift = (shift / 64) as usize;
        let bit_shift = shift % 64;
        let mut out = [0u64; 16];
        for (i, slot) in out.iter_mut().enumerate().take(16 - word_shift) {
            let lo = self.0[i + word_shift] >> bit_shift;
            let hi = if bit_shift > 0 && i + word_shift + 1 < 16 {
                self.0[i + word_shift + 1] << (64 - bit_shift)
            } else {
                0
            };
            *slot = lo | hi;
        }
        Self(out)
    }

    fn shl_one(bit: u32) -> Option<Self> {
        if bit >= 1024 {
            return None;
        }
        let mut out = [0u64; 16];
        out[(bit / 64) as usize] = 1u64 << (bit % 64);
        Some(Self(out))
    }

    fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 16];
        let mut carry = 0u64;
        for (i, slot) in out.iter_mut().enumerate() {
            let (s1, c1) = self.0[i].overflowing_add(rhs.0[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            *slot = s2;
            carry = u64::from(c1 || c2);
        }
        if carry != 0 { None } else { Some(Self(out)) }
    }

    fn sub_ge(self, rhs: Self) -> Self {
        let mut out = [0u64; 16];
        let mut borrow = 0u64;
        for (i, slot) in out.iter_mut().enumerate() {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            *slot = d2;
            borrow = u64::from(b1 || b2);
        }
        Self(out)
    }

    fn abs_diff(self, rhs: Self) -> Self {
        if self >= rhs {
            self.sub_ge(rhs)
        } else {
            rhs.sub_ge(self)
        }
    }

    fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.is_zero() || rhs.is_zero() {
            return Some(Self::ZERO);
        }
        let ta = self.top_limb();
        let tb = rhs.top_limb();
        if ta + tb >= 16 {
            return None;
        }
        let mut out = [0u64; 16];
        for i in 0..=ta {
            let a = u128::from(self.0[i]);
            if a == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..=tb {
                let k = i + j;
                let prod = a * u128::from(rhs.0[j]) + carry;
                let sum = prod + u128::from(out[k]);
                out[k] = u64::try_from(sum & u128::from(u64::MAX)).unwrap_or(0);
                carry = sum >> 64;
            }
            if carry != 0 {
                let mut k = i + tb + 1;
                while carry != 0 {
                    if k >= 16 {
                        return None;
                    }
                    let sum = u128::from(out[k]) + carry;
                    out[k] = u64::try_from(sum & u128::from(u64::MAX)).unwrap_or(0);
                    carry = sum >> 64;
                    k += 1;
                }
            }
        }
        Some(Self(out))
    }

    fn checked_pow(mut self, mut exp: u32) -> Option<Self> {
        let mut res = Self::ONE;
        while exp > 0 {
            if (exp & 1) != 0 {
                res = res.checked_mul(self)?;
            }
            exp >>= 1;
            if exp > 0 {
                self = self.checked_mul(self)?;
            }
        }
        Some(res)
    }

    fn avg_floor(a: Self, b: Self) -> Self {
        let mut sum = [0u64; 16];
        let mut carry = 0u64;
        for (i, slot) in sum.iter_mut().enumerate() {
            let (s1, c1) = a.0[i].overflowing_add(b.0[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            *slot = s2;
            carry = u64::from(c1 || c2);
        }
        let mut out = [0u64; 16];
        for i in 0..15 {
            out[i] = (sum[i] >> 1) | (sum[i + 1] << 63);
        }
        out[15] = (sum[15] >> 1) | (carry << 63);
        Self(out)
    }
}

impl Ord for U1024 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        for i in (0..16).rev() {
            match self.0[i].cmp(&other.0[i]) {
                Ordering::Equal => {}
                ord => return ord,
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U1024 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Signed 1088-bit integer (17 limbs + sign) for exact affine intercepts `c = f(0)`.
/// Guaranteed never to overflow since `|c| <= 6 * 10_000 * 2^1024 < 2^1040 < 2^1088`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct I1088 {
    neg: bool,
    mag: [u64; 17],
}

impl I1088 {
    const ZERO: Self = Self {
        neg: false,
        mag: [0; 17],
    };

    #[inline]
    fn from_i128(v: i128) -> Self {
        let neg = v < 0;
        let abs = v.unsigned_abs();
        let mut mag = [0u64; 17];
        mag[0] = u64::try_from(abs & u128::from(u64::MAX)).unwrap_or(0);
        mag[1] = u64::try_from(abs >> 64).unwrap_or(0);
        Self { neg, mag }
    }

    #[inline]
    fn as_i128(&self) -> Option<i128> {
        if self.mag[2..].iter().any(|&x| x != 0) {
            return None;
        }
        let abs = u128::from(self.mag[0]) | (u128::from(self.mag[1]) << 64);
        if self.neg {
            if abs <= i128::MAX.unsigned_abs() {
                i128::try_from(abs).ok().map(|v| -v)
            } else if abs == i128::MIN.unsigned_abs() {
                Some(i128::MIN)
            } else {
                None
            }
        } else {
            i128::try_from(abs).ok()
        }
    }

    #[inline]
    fn is_zero(&self) -> bool {
        self.mag.iter().all(|&x| x == 0)
    }

    fn add_mag(a: &[u64; 17], b: &[u64; 17]) -> [u64; 17] {
        let mut out = [0u64; 17];
        let mut carry = 0u64;
        for (i, slot) in out.iter_mut().enumerate() {
            let (s1, c1) = a[i].overflowing_add(b[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            *slot = s2;
            carry = u64::from(c1 || c2);
        }
        assert_eq!(carry, 0, "I1088 addition overflow");
        out
    }

    fn cmp_mag(a: &[u64; 17], b: &[u64; 17]) -> Ordering {
        for i in (0..17).rev() {
            match a[i].cmp(&b[i]) {
                Ordering::Equal => {}
                ord => return ord,
            }
        }
        Ordering::Equal
    }

    fn sub_mag_ge(a: &[u64; 17], b: &[u64; 17]) -> [u64; 17] {
        let mut out = [0u64; 17];
        let mut borrow = 0u64;
        for (i, slot) in out.iter_mut().enumerate() {
            let (d1, b1) = a[i].overflowing_sub(b[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            *slot = d2;
            borrow = u64::from(b1 || b2);
        }
        out
    }

    fn add_u1024(self, z: U1024, z_neg: bool) -> Self {
        let mut zb = [0u64; 17];
        zb[..16].copy_from_slice(&z.0);
        if self.neg == z_neg {
            let mag = Self::add_mag(&self.mag, &zb);
            let neg = self.neg && mag.iter().any(|&x| x != 0);
            Self { neg, mag }
        } else {
            match Self::cmp_mag(&self.mag, &zb) {
                Ordering::Equal => Self::ZERO,
                Ordering::Greater => Self {
                    neg: self.neg,
                    mag: Self::sub_mag_ge(&self.mag, &zb),
                },
                Ordering::Less => Self {
                    neg: z_neg,
                    mag: Self::sub_mag_ge(&zb, &self.mag),
                },
            }
        }
    }

    fn mul_u32(self, k: u32) -> Self {
        if k == 0 || self.is_zero() {
            return Self::ZERO;
        }
        let mut out = [0u64; 17];
        let mut carry = 0u128;
        let k128 = u128::from(k);
        for (i, slot) in out.iter_mut().enumerate() {
            let prod = u128::from(self.mag[i]) * k128 + carry;
            *slot = u64::try_from(prod & u128::from(u64::MAX)).unwrap_or(0);
            carry = prod >> 64;
        }
        assert_eq!(carry, 0, "I1088 mul_u32 overflow");
        Self {
            neg: self.neg,
            mag: out,
        }
    }
}

#[derive(Default)]
struct AffineList {
    small: Vec<(i128, u16)>,
    big: Vec<(I1088, u16)>,
}

struct ConstList {
    all: Vec<U1024>,
    small_nz: Vec<i128>,
    big_nz: Vec<U1024>,
}

fn primes_below(limit: u32) -> Vec<u32> {
    let mut out = Vec::new();
    for n in 2..limit {
        let mut is_p = true;
        let mut d = 2;
        while d * d <= n {
            if n.is_multiple_of(d) {
                is_p = false;
                break;
            }
            d += 1;
        }
        if is_p {
            out.push(n);
        }
    }
    out
}

fn is_perfect_power_u1024(z: U1024, primes: &[u32]) -> bool {
    if let Some(v128) = z.as_u128() {
        if v128 < 4 {
            return false;
        }
        let tz = v128.trailing_zeros();
        if tz == 1 {
            return false;
        }
        if tz > 0 && v128 == (1u128 << tz) {
            return true;
        }
        let bits = 128 - v128.leading_zeros();
        for &p in primes {
            if p >= bits {
                break;
            }
            if tz > 0 && !tz.is_multiple_of(p) {
                continue;
            }
            if exact_kth_root(v128, u128::from(p)).is_some() {
                return true;
            }
        }
        return false;
    }

    let tz = z.trailing_zeros();
    if tz == 1 {
        return false;
    }
    let odd = z.shr(tz);
    if odd == U1024::ONE {
        return tz >= 2;
    }
    let odd_bits = odd.bit_len();
    for &p in primes {
        if p >= odd_bits {
            break;
        }
        if tz > 0 && !tz.is_multiple_of(p) {
            continue;
        }
        if p == 2 && (odd.0[0] & 7) != 1 {
            continue;
        }
        let shift = (odd_bits - 1) / p;
        let mut lo = U1024::shl_one(shift).unwrap_or(U1024::ONE);
        if lo < U1024::from_u64(3) {
            lo = U1024::from_u64(3);
        }
        let mut hi = match U1024::shl_one(shift + 1) {
            Some(v) => v.sub_ge(U1024::ONE),
            None => U1024([u64::MAX; 16]),
        };
        while lo <= hi {
            let mid = U1024::avg_floor(lo, hi);
            match mid.checked_pow(p) {
                Some(pw) if pw == odd => return true,
                Some(pw) if pw < odd => {
                    let Some(next) = mid.checked_add(U1024::ONE) else {
                        break;
                    };
                    lo = next;
                }
                _ => {
                    if mid == U1024::ZERO {
                        break;
                    }
                    hi = mid.sub_ge(U1024::ONE);
                }
            }
        }
    }
    false
}

struct Case {
    b: u64,
    left: &'static str,
    right: &'static str,
    two: u64,
    three: u64,
}

fn prefix(period: &str, start: usize, size: usize, reverse: bool) -> String {
    let bytes = period.as_bytes();
    let mut word = String::with_capacity(size);
    for i in 0..size {
        word.push(char::from(bytes[(start + i) % 3]));
    }
    if reverse {
        word = word.chars().rev().collect();
    }
    word
}

fn parse_word_base(word: &str, base: u64) -> U1024 {
    let mut v = 0u64;
    for ch in word.bytes() {
        v = v * base + u64::from(ch - b'0');
    }
    U1024::from_u64(v)
}

struct ConstCache {
    base: u64,
    numbers: FxHashMap<String, ConstList>,
}

impl ConstCache {
    fn new(base: u64) -> Self {
        Self {
            base,
            numbers: FxHashMap::default(),
        }
    }

    fn constants(&mut self, word: &str) {
        if self.numbers.contains_key(word) {
            return;
        }
        for split in 1..word.len() {
            self.constants(&word[..split]);
            self.constants(&word[split..]);
        }
        let mut set = FxHashSet::default();
        set.insert(parse_word_base(word, self.base));
        for split in 1..word.len() {
            let left = &self.numbers[&word[..split]].all;
            let right = &self.numbers[&word[split..]].all;
            for &x in left {
                let x_bits = x.bit_len();
                for &y in right {
                    set.insert(x.abs_diff(y));
                    if let Some(s) = x.checked_add(y) {
                        set.insert(s);
                    }
                    if let Some(p) = x.checked_mul(y) {
                        set.insert(p);
                    }
                    if x >= U1024::from_u64(2)
                        && let Some(y64) = y.as_u64()
                        && (2..1024).contains(&y64)
                        && u64::from(x_bits - 1) * y64 < 1024
                        && let Ok(ye) = u32::try_from(y64)
                        && let Some(pw) = x.checked_pow(ye)
                    {
                        set.insert(pw);
                    }
                }
            }
        }
        let all: Vec<U1024> = set.into_iter().collect();
        let mut small_nz = Vec::new();
        let mut big_nz = Vec::new();
        for &v in &all {
            if v.is_zero() {
                continue;
            }
            if let Some(u) = v.as_u128()
                && let Ok(s) = i128::try_from(u)
            {
                small_nz.push(s);
            } else {
                big_nz.push(v);
            }
        }
        self.numbers.insert(
            word.to_owned(),
            ConstList {
                all,
                small_nz,
                big_nz,
            },
        );
    }
}

struct ParseMemo {
    index: FxHashMap<String, usize>,
    lists: Vec<AffineList>,
}

impl ParseMemo {
    fn new() -> Self {
        Self {
            index: FxHashMap::default(),
            lists: Vec::new(),
        }
    }

    fn parse(&mut self, word: &str, consts: &FxHashMap<String, ConstList>) -> usize {
        if let Some(&id) = self.index.get(word) {
            return id;
        }
        let mut small_set = FxHashSet::default();
        let mut big_set = FxHashSet::default();

        if word == "?" {
            small_set.insert((0i128, 1u16));
        } else {
            for split in 1..word.len() {
                let a = &word[..split];
                let b = &word[split..];
                let (first, second) = if a.contains('?') { (a, b) } else { (b, a) };
                let offsets = &consts[second];
                let sub_id = self.parse(first, consts);
                let sub_small_len = self.lists[sub_id].small.len();
                let sub_big_len = self.lists[sub_id].big.len();

                for idx in 0..sub_small_len {
                    let (c, m) = self.lists[sub_id].small[idx];
                    let m32 = u32::from(m);
                    for &z in &offsets.small_nz {
                        if let Some(s) = c.checked_add(z) {
                            small_set.insert((s, m));
                        } else {
                            let big_c = I1088::from_i128(c)
                                .add_u1024(U1024::from_u128(z.unsigned_abs()), false);
                            big_set.insert((big_c, m));
                        }
                        if let Some(d) = c.checked_sub(z) {
                            small_set.insert((d, m));
                        } else {
                            let big_c = I1088::from_i128(c)
                                .add_u1024(U1024::from_u128(z.unsigned_abs()), true);
                            big_set.insert((big_c, m));
                        }
                        if z <= i128::from(MAX_MULTIPLIER_U32) {
                            let z32 = u32::try_from(z).unwrap_or(0);
                            let nm = m32 * z32;
                            if nm <= MAX_MULTIPLIER_U32 {
                                let nm16 = u16::try_from(nm).unwrap_or(0);
                                if let Some(p) = c.checked_mul(z) {
                                    small_set.insert((p, nm16));
                                } else {
                                    let big_c = I1088::from_i128(c).mul_u32(z32);
                                    big_set.insert((big_c, nm16));
                                }
                            }
                        }
                    }
                    if !offsets.big_nz.is_empty() {
                        let base_c = I1088::from_i128(c);
                        for &z in &offsets.big_nz {
                            let plus = base_c.add_u1024(z, false);
                            if let Some(s) = plus.as_i128() {
                                small_set.insert((s, m));
                            } else {
                                big_set.insert((plus, m));
                            }
                            let minus = base_c.add_u1024(z, true);
                            if let Some(d) = minus.as_i128() {
                                small_set.insert((d, m));
                            } else {
                                big_set.insert((minus, m));
                            }
                        }
                    }
                }

                for idx in 0..sub_big_len {
                    let (c, m) = self.lists[sub_id].big[idx];
                    let m32 = u32::from(m);
                    for &z in &offsets.small_nz {
                        let zu = U1024::from_u128(z.unsigned_abs());
                        let plus = c.add_u1024(zu, false);
                        if let Some(s) = plus.as_i128() {
                            small_set.insert((s, m));
                        } else {
                            big_set.insert((plus, m));
                        }
                        let minus = c.add_u1024(zu, true);
                        if let Some(d) = minus.as_i128() {
                            small_set.insert((d, m));
                        } else {
                            big_set.insert((minus, m));
                        }
                        if z <= i128::from(MAX_MULTIPLIER_U32) {
                            let z32 = u32::try_from(z).unwrap_or(0);
                            let nm = m32 * z32;
                            if nm <= MAX_MULTIPLIER_U32 {
                                let nm16 = u16::try_from(nm).unwrap_or(0);
                                let prod = c.mul_u32(z32);
                                if let Some(p) = prod.as_i128() {
                                    small_set.insert((p, nm16));
                                } else {
                                    big_set.insert((prod, nm16));
                                }
                            }
                        }
                    }
                    for &z in &offsets.big_nz {
                        let plus = c.add_u1024(z, false);
                        if let Some(s) = plus.as_i128() {
                            small_set.insert((s, m));
                        } else {
                            big_set.insert((plus, m));
                        }
                        let minus = c.add_u1024(z, true);
                        if let Some(d) = minus.as_i128() {
                            small_set.insert((d, m));
                        } else {
                            big_set.insert((minus, m));
                        }
                    }
                }
            }
        }

        let id = self.lists.len();
        self.lists.push(AffineList {
            small: small_set.into_iter().collect(),
            big: big_set.into_iter().collect(),
        });
        self.index.insert(word.to_owned(), id);
        id
    }
}

fn compute_weights(
    consts: &FxHashMap<String, ConstList>,
    row: &Case,
    start: usize,
    power: bool,
    primes: &[u32],
) -> Vec<u64> {
    let mut allowed = vec![0u64; MAX_MULTIPLIER + 1];
    let mut total = 0u64;
    let mut used = FxHashSet::default();
    let mut unit = 1u64;
    for _ in 0..7 {
        unit = unit
            .checked_mul(row.b)
            .unwrap_or_else(|| die("unit overflow in compute_weights"));
    }
    let max_n = if power { 7 } else { 5 };
    for n in 1..=max_n {
        unit /= row.b;
        let word = prefix(if power { row.right } else { row.left }, start, n, power);
        for &z in &consts[&word].all {
            if z < U1024::from_u64(2) || !used.insert(z) {
                continue;
            }
            if !power {
                let is_rep = z == U1024::from_u64(row.two) || z == U1024::from_u64(row.three);
                if !is_rep && (z < U1024::from_u64(5) || is_perfect_power_u1024(z, primes)) {
                    continue;
                }
                if let Some(z64) = z.as_u64()
                    && z64 <= MAX_MULTIPLIER as u64
                {
                    let step = usize::try_from(z64).unwrap_or(MAX_MULTIPLIER + 1);
                    let mut m = step;
                    while m <= MAX_MULTIPLIER {
                        allowed[m] = allowed[m]
                            .checked_add(unit)
                            .unwrap_or_else(|| die("rejected weight overflow"));
                        m += step;
                    }
                }
            } else if let Some(z64) = z.as_u64()
                && z64 < 14
            {
                let mut marked = [false; MAX_MULTIPLIER + 1];
                let mut t = 2usize;
                while t * t <= MAX_MULTIPLIER {
                    let mut divisor = 1usize;
                    for _ in 0..z64 {
                        divisor *= t;
                        if divisor > MAX_MULTIPLIER {
                            break;
                        }
                    }
                    if divisor > MAX_MULTIPLIER {
                        break;
                    }
                    let mut m = divisor;
                    while m <= MAX_MULTIPLIER {
                        marked[m] = true;
                        m += divisor;
                    }
                    t += 1;
                }
                for m in 1..=MAX_MULTIPLIER {
                    if marked[m] {
                        allowed[m] = allowed[m]
                            .checked_add(unit)
                            .unwrap_or_else(|| die("power rejected weight overflow"));
                    }
                }
            }
            total = total
                .checked_add(unit)
                .unwrap_or_else(|| die("total weight overflow"));
        }
    }
    for v in &mut allowed {
        *v = total
            .checked_sub(*v)
            .unwrap_or_else(|| die("allowed weight underflow"));
    }
    allowed
}

fn check_growth_gt_one(base: u64, minima: [u64; 4]) -> Option<bool> {
    let mut denom = 1u128;
    for _ in 0..13 {
        denom = denom.checked_mul(u128::from(base))?;
    }
    let big_d = U1024::from_u128(denom);
    let a = U1024::from_u64(minima[0]);
    let b = U1024::from_u64(minima[1]);
    let c = U1024::from_u64(minima[2]);
    let d = U1024::from_u64(minima[3]);

    let d2 = big_d.checked_mul(big_d)?;
    let d3 = d2.checked_mul(big_d)?;
    let d4 = d3.checked_mul(big_d)?;
    let d5 = d4.checked_mul(big_d)?;

    let p1 = big_d.checked_add(d)?;
    let p2 = d.checked_mul(p1).and_then(|v| d2.checked_add(v))?;
    let p3 = d.checked_mul(p2).and_then(|v| d3.checked_add(v))?;
    let term1 = a.checked_mul(d4)?;
    let term2 = b.checked_mul(c).and_then(|bc| bc.checked_mul(p3))?;
    let lhs = term1.checked_add(term2)?;
    Some(lhs > d5)
}

fn audit_case(row: &Case, primes: &[u32]) -> Vec<String> {
    let mut ccache = ConstCache::new(row.b);
    for i in 0..3 {
        for n in 1..=7 {
            let w_l = prefix(row.left, i, n, false);
            ccache.constants(&w_l);
            let w_r = prefix(row.right, i, n, true);
            ccache.constants(&w_r);
        }
    }
    let consts = ccache.numbers;

    let exp: [Vec<u64>; 3] = [
        compute_weights(&consts, row, 0, false, primes),
        compute_weights(&consts, row, 1, false, primes),
        compute_weights(&consts, row, 2, false, primes),
    ];
    let pow: [Vec<u64>; 3] = [
        compute_weights(&consts, row, 0, true, primes),
        compute_weights(&consts, row, 1, true, primes),
        compute_weights(&consts, row, 2, true, primes),
    ];

    let phases: [(usize, usize); 9] = [
        (0, 0),
        (0, 1),
        (0, 2),
        (1, 0),
        (1, 1),
        (1, 2),
        (2, 0),
        (2, 1),
        (2, 2),
    ];

    let rows: Vec<(usize, usize, usize, [u64; 4])> = phases
        .into_par_iter()
        .map(|(i, j)| {
            let mut sums = [0u64; 4];
            let mut seen_small = FxHashSet::default();
            let mut seen_big = FxHashSet::default();
            let mut memo = ParseMemo::new();
            let mut unit = 1u64;
            for _ in 0..6 {
                unit = unit
                    .checked_mul(row.b)
                    .unwrap_or_else(|| die("phase unit overflow"));
            }
            for n in 0..=6 {
                for u in 0..=n {
                    let v = n - u;
                    let word = format!(
                        "{}?{}",
                        prefix(row.left, i, u, false),
                        prefix(row.right, j, v, true)
                    );
                    let id = memo.parse(&word, &consts);
                    let parsed = &memo.lists[id];
                    let exp_tbl = &exp[(i + u) % 3];
                    let pow_tbl = &pow[(j + v) % 3];
                    let mut accumulate = |m_u16: u16, nonzero_c: bool| {
                        let m = usize::from(m_u16);
                        if !(1..=MAX_MULTIPLIER).contains(&m) {
                            die("slope out of range");
                        }
                        let a = unit
                            .checked_mul(exp_tbl[m])
                            .unwrap_or_else(|| die("exp term overflow"));
                        let b = unit
                            .checked_mul(pow_tbl[m])
                            .unwrap_or_else(|| die("pow term overflow"));
                        sums[0] = sums[0]
                            .checked_add(a)
                            .unwrap_or_else(|| die("sums[0] overflow"));
                        sums[1] = sums[1]
                            .checked_add(b)
                            .unwrap_or_else(|| die("sums[1] overflow"));
                        if nonzero_c {
                            sums[2] = sums[2]
                                .checked_add(a)
                                .unwrap_or_else(|| die("sums[2] overflow"));
                            sums[3] = sums[3]
                                .checked_add(b)
                                .unwrap_or_else(|| die("sums[3] overflow"));
                        }
                    };
                    for &(c, m_u16) in &parsed.small {
                        if seen_small.insert((c, m_u16)) {
                            accumulate(m_u16, c != 0);
                        }
                    }
                    for &(c, m_u16) in &parsed.big {
                        if seen_big.insert((c, m_u16)) {
                            accumulate(m_u16, !c.is_zero());
                        }
                    }
                }
                unit /= row.b;
            }
            (i, j, seen_small.len() + seen_big.len(), sums)
        })
        .collect();

    let mut minima = [u64::MAX; 4];
    let mut lines = Vec::with_capacity(9);
    for (i, j, count, sums) in rows {
        for k in 0..4 {
            minima[k] = minima[k].min(sums[k]);
        }
        lines.push(format!(
            "{} {i} {j} {count} {} {} {} {}",
            row.b, sums[0], sums[1], sums[2], sums[3]
        ));
    }
    match check_growth_gt_one(row.b, minima) {
        Some(true) => {}
        Some(false) => die("weight at most one"),
        None => die("growth inequality arithmetic overflow"),
    }
    lines
}

fn main() {
    let primes = primes_below(1024);
    let cases = [
        Case {
            b: 10,
            left: "975",
            right: "863",
            two: 8,
            three: 9,
        },
        Case {
            b: 9,
            left: "875",
            right: "643",
            two: 8,
            three: 3,
        },
        Case {
            b: 8,
            left: "756",
            right: "432",
            two: 4,
            three: 3,
        },
        Case {
            b: 7,
            left: "565",
            right: "432",
            two: 4,
            three: 3,
        },
        Case {
            b: 6,
            left: "543",
            right: "232",
            two: 4,
            three: 3,
        },
        Case {
            b: 5,
            left: "343",
            right: "222",
            two: 4,
            three: 3,
        },
    ];

    let outputs: Vec<Vec<String>> = cases
        .par_iter()
        .map(|row| audit_case(row, &primes))
        .collect();
    for lines in outputs {
        for line in lines {
            println!("{line}");
        }
    }
}
