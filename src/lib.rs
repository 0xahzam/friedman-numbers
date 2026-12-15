pub mod frac;
pub mod radical;

use std::env;
use std::process;
use std::thread;

use rayon::ThreadPoolBuilder;

use crate::frac::Frac;

/// Extracts `N` base-10 digits of `n` in written (most-significant-first) order.
#[inline]
pub fn digits<const N: usize>(mut n: u64) -> [u8; N] {
    let mut d = [0u8; N];
    for slot in d.iter_mut().rev() {
        *slot = u8::try_from(n % 10).unwrap_or(0);
        n /= 10;
    }
    d
}

/// Concatenates a slice of base-10 digits into a `u64`.
#[inline]
pub fn concat_digits(slice: &[u8]) -> u64 {
    let mut val = 0u64;
    for &dig in slice {
        val = val * 10 + u64::from(dig);
    }
    val
}

/// Converts a pool or table index to `u32`, panicking loudly on overflow rather than truncating.
#[inline]
pub fn idx32(i: usize) -> u32 {
    u32::try_from(i).unwrap_or_else(|_| panic!("table index {i} exceeds u32::MAX"))
}

/// Converts a small interval split index to `i8`, panicking loudly on overflow.
#[inline]
pub fn idx_i8(i: usize) -> i8 {
    i8::try_from(i).unwrap_or_else(|_| panic!("interval index {i} exceeds i8::MAX"))
}

/// Unary/binary expression formatting shared across solvers.
///
/// `D` preserves digit order by writing `right - left` as `-left + right`.
/// `P` uses the negative exponent. A minus outside a power stays unambiguous.
pub fn render_binary<FL, FR>(op: u8, negative: bool, left: FL, right: FR) -> String
where
    FL: FnOnce(bool) -> String,
    FR: FnOnce(bool) -> String,
{
    if op == b'^' || op == b'P' {
        let power = format!("({}^{})", left(false), right(op == b'P'));
        return if negative { format!("-{power}") } else { power };
    }
    let mut negate_left = negative;
    let mut sym = op;
    if sym == b'D' {
        negate_left = !negative;
        sym = b'+';
    }
    if negative && (sym == b'+' || sym == b'-') {
        sym = if sym == b'+' { b'-' } else { b'+' };
    }
    format!(
        "({} {} {})",
        left(negate_left),
        char::from(sym),
        right(false)
    )
}

/// Unordered searches visit both orientations of each split.
/// Only division and powers need both orders.
#[inline]
pub fn combine_unordered<F>(a: Frac, b: Frac, include_symmetric: bool, mut emit: F)
where
    F: FnMut(Frac, u8),
{
    if include_symmetric {
        let (sum_opt, diff_opt) = a.add_and_abs_diff_ge(b);
        if let Some(r) = sum_opt {
            emit(r, b'+');
        }
        if let Some(r) = a.checked_mul(b) {
            emit(r, b'*');
        }
        if let Some((r, ge)) = diff_opt {
            emit(r, if ge { b'-' } else { b'D' });
        }
    }
    if let Some(r) = a.checked_div(b) {
        emit(r, b'/');
    }
    let (powers, count) = a.pow(b, true, false);
    if count >= 1 {
        emit(powers[0], b'^');
    }
    if count == 2 {
        emit(powers[1], b'P');
    }
}

pub fn default_threads() -> usize {
    thread::available_parallelism().map_or(8, usize::from)
}

pub fn parse_positive_usize(option: &str, text: &str) -> usize {
    match text.parse::<usize>() {
        Ok(v) if v >= 1 => v,
        _ => {
            eprintln!("{option} expects a positive integer");
            process::exit(1);
        }
    }
}

pub fn configure_rayon(nthreads: usize) {
    if let Err(err) = ThreadPoolBuilder::new()
        .num_threads(nthreads)
        .build_global()
    {
        eprintln!("Warning: could not configure thread pool ({err})");
    }
}

pub fn cli_args() -> Vec<String> {
    env::args().skip(1).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digits_and_concat_roundtrip() {
        let d = digits::<7>(1_092_592);
        assert_eq!(d, [1, 0, 9, 2, 5, 9, 2]);
        assert_eq!(concat_digits(&d), 1_092_592);
        assert_eq!(concat_digits(&d[1..4]), 92);
    }

    #[test]
    fn render_binary_handles_signs_and_powers() {
        assert_eq!(
            render_binary(
                b'+',
                true,
                |n| if n { "-2".into() } else { "2".into() },
                |n| if n { "-3".into() } else { "3".into() }
            ),
            "(-2 - 3)"
        );
        assert_eq!(
            render_binary(
                b'D',
                false,
                |n| if n { "-2".into() } else { "2".into() },
                |n| if n { "-3".into() } else { "3".into() }
            ),
            "(-2 + 3)"
        );
        assert_eq!(
            render_binary(
                b'P',
                true,
                |n| if n { "-2".into() } else { "2".into() },
                |n| if n { "-3".into() } else { "3".into() }
            ),
            "-(2^-3)"
        );
    }
}
