use std::array::from_fn;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::process;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use rayon::prelude::*;
use rustc_hash::FxHashSet;

use friedman_numbers::frac::{
    Frac, IntervalCache, IntervalSlice, PowerDecomp, Rules, check_pair_slices, check_sorted_vecs,
    digit_log_frac, exact_kth_root, minimal_base_power,
};
use friedman_numbers::radical::{
    Radical, build_radical_tables, rad_from_frac, rad_pow_frac, rad_split_hits,
};
use friedman_numbers::{
    cli_args, concat_digits, configure_rayon, default_threads, digits, idx_i8, idx32,
    parse_positive_usize, render_binary,
};

#[derive(Clone, Copy, Eq, PartialEq)]
enum Mode {
    Audit,
    Radical,
}

#[inline]
fn has_nonzero_digit(d: &[u8; 7], lo: usize, hi: usize) -> bool {
    d[lo..=hi].iter().any(|&x| x != 0)
}

#[derive(Default)]
struct AuditScratch {
    t16: Vec<Frac>,
    t05: Vec<Frac>,
    t26: Vec<Frac>,
    t15: Vec<Frac>,
    t04: Vec<Frac>,
}

impl AuditScratch {
    fn new() -> Self {
        Self {
            t16: Vec::with_capacity(8),
            t05: Vec::with_capacity(8),
            t26: Vec::with_capacity(64),
            t15: Vec::with_capacity(64),
            t04: Vec::with_capacity(64),
        }
    }
}

/// Peels `left op [rlo..=rhi] == target`, pushing needed right-hand targets into `out`.
/// Returns `true` immediately if an unconditional hit (`0 * anything`, `1^anything`) occurs.
#[inline]
fn peel_left(
    left: IntervalSlice<'_>,
    target: Frac,
    pd_opt: Option<PowerDecomp>,
    out: &mut Vec<Frac>,
) -> bool {
    let immediate = left.for_each(|a| {
        let (sum_opt, diff_opt) = target.add_and_abs_diff(a);
        if let Some(need) = diff_opt {
            out.push(need);
        }
        if let Some(need) = sum_opt {
            out.push(need);
        }
        if a.is_zero() {
            if target.is_zero() {
                return true;
            }
        } else if let Some(need) = target.checked_div(a) {
            out.push(need);
            if !target.is_zero() {
                out.push(need.recip());
            }
        }
        false
    });
    if immediate {
        return true;
    }

    if target.is_zero() {
        return false;
    }
    if target.is_one() {
        if left.has_one() {
            return true;
        }
        if left.has_pos() {
            out.push(Frac::ZERO);
        }
        return false;
    }

    if left.small.len() == 1
        && left.big.is_empty()
        && left.small[0].den == 1
        && left.small[0].num <= 9
    {
        let a = left.small[0].num;
        if a > 1
            && let Some(exp) = digit_log_frac(a, target)
        {
            out.push(exp);
        }
        return false;
    }

    let pd = pd_opt.unwrap_or_else(|| PowerDecomp::of(target));
    let mut cur = Frac::ONE;
    for u in 1u64..=127 {
        let Some(next) = cur.checked_mul(pd.base) else {
            break;
        };
        cur = next;
        if left.contains(cur) || left.contains(cur.recip()) {
            out.push(Frac::make(u128::from(pd.exp), u128::from(u)));
        }
    }
    false
}

/// Peels `[llo..=lhi] op right == target`, pushing needed left-hand targets into `out`.
/// Returns `true` immediately on an unconditional hit.
#[inline]
fn peel_right(
    right: IntervalSlice<'_>,
    target: Frac,
    pd_opt: Option<PowerDecomp>,
    d: &[u8; 7],
    llo: usize,
    lhi: usize,
    out: &mut Vec<Frac>,
) -> bool {
    let immediate = right.for_each(|b| {
        let (sum_opt, diff_opt) = target.add_and_abs_diff(b);
        if let Some(need) = diff_opt {
            out.push(need);
        }
        if let Some(need) = sum_opt {
            out.push(need);
        }
        if b.is_zero() {
            if target.is_zero() {
                return true;
            }
        } else {
            if let Some(need) = target.checked_div(b) {
                out.push(need);
            }
            if let Some(need) = target.checked_mul(b) {
                out.push(need);
            }
        }
        false
    });
    if immediate {
        return true;
    }

    if target.is_zero() {
        return false;
    }
    if target.is_one() {
        if right.has_zero() && has_nonzero_digit(d, llo, lhi) {
            return true;
        }
        out.push(Frac::ONE);
        return false;
    }

    if right.small.len() == 1 && right.big.is_empty() && right.small[0].den == 1 {
        let b = right.small[0].num;
        if b == 1 {
            out.push(target);
            out.push(target.recip());
        } else if b >= 2 {
            let b128 = u128::from(b);
            if let (Some(rn), Some(rd)) = (
                exact_kth_root(target.num, b128),
                exact_kth_root(target.den, b128),
            ) {
                let root = Frac { num: rn, den: rd };
                out.push(root);
                out.push(root.recip());
            }
        }
        return false;
    }

    let pd = pd_opt.unwrap_or_else(|| PowerDecomp::of(target));
    let mut cur = Frac::ONE;
    for u in 1u64..=127 {
        let Some(next) = cur.checked_mul(pd.base) else {
            break;
        };
        cur = next;
        let exp = Frac::make(u128::from(pd.exp), u128::from(u));
        if right.contains(exp) {
            out.push(cur);
            out.push(cur.recip());
        }
    }
    false
}

#[inline]
fn check_len5_batch(
    s: &[[IntervalSlice<'_>; 7]; 7],
    d: &[u8; 7],
    lo: usize,
    hi: usize,
    targets: &mut Vec<Frac>,
    rules: Rules,
) -> bool {
    if targets.is_empty() {
        return false;
    }
    targets.sort_unstable();
    targets.dedup();

    if d[lo] != 0
        && targets
            .binary_search(&Frac::from_u64(concat_digits(&d[lo..=hi])))
            .is_ok()
    {
        return true;
    }

    // Iterate splits on the outside to keep each split's Bloom filter hot in L1 across all targets.
    let s_l1 = s[lo][lo];
    let s_r4 = s[lo + 1][hi];
    for &t in targets.iter() {
        if check_pair_slices(s_l1, s_r4, t, None, rules) {
            return true;
        }
    }

    let s_l4 = s[lo][hi - 1];
    let s_r1 = s[hi][hi];
    for &t in targets.iter() {
        if check_pair_slices(s_l4, s_r1, t, None, rules) {
            return true;
        }
    }

    let s_l2 = s[lo][lo + 1];
    let s_r3 = s[lo + 2][hi];
    let s_l3 = s[lo][lo + 2];
    let s_r2 = s[lo + 3][hi];
    for &t in targets.iter() {
        let pd = PowerDecomp::of(t);
        if check_pair_slices(s_l2, s_r3, t, Some(pd), rules) {
            return true;
        }
        if check_pair_slices(s_l3, s_r2, t, Some(pd), rules) {
            return true;
        }
    }
    false
}

#[inline]
fn can_make_7_cached(
    cache: &IntervalCache,
    s: &[[IntervalSlice<'_>; 7]; 7],
    d: &[u8; 7],
    n: u64,
    scratch: &mut AuditScratch,
) -> bool {
    let rules = cache.rules;
    let target_n = Frac::from_u64(n);
    let pd_n = PowerDecomp::of(target_n);

    if check_pair_slices(s[0][2], s[3][6], target_n, Some(pd_n), rules) {
        return true;
    }
    if check_pair_slices(s[0][3], s[4][6], target_n, Some(pd_n), rules) {
        return true;
    }

    scratch.t16.clear();
    scratch.t05.clear();
    scratch.t26.clear();
    scratch.t15.clear();
    scratch.t04.clear();

    // m = 0: d[0] op [1, 6] == N
    if peel_left(s[0][0], target_n, Some(pd_n), &mut scratch.t16) {
        return true;
    }
    let concat16 = if d[1] != 0 {
        Some(Frac::from_u64(n % 1_000_000))
    } else {
        None
    };
    for &t in &scratch.t16 {
        if concat16 == Some(t) {
            return true;
        }
        let pd_t = PowerDecomp::of(t);
        if check_pair_slices(s[1][2], s[3][6], t, Some(pd_t), rules) {
            return true;
        }
        if check_pair_slices(s[1][3], s[4][6], t, Some(pd_t), rules) {
            return true;
        }
        if check_pair_slices(s[1][4], s[5][6], t, Some(pd_t), rules) {
            return true;
        }
        if peel_left(s[1][1], t, Some(pd_t), &mut scratch.t26) {
            return true;
        }
        if peel_right(s[6][6], t, Some(pd_t), d, 1, 5, &mut scratch.t15) {
            return true;
        }
    }

    // m = 5: [0, 5] op d[6] == N
    if peel_right(s[6][6], target_n, Some(pd_n), d, 0, 5, &mut scratch.t05) {
        return true;
    }
    let concat05 = Frac::from_u64(n / 10);
    for &t in &scratch.t05 {
        if t == concat05 {
            return true;
        }
        let pd_t = PowerDecomp::of(t);
        if check_pair_slices(s[0][1], s[2][5], t, Some(pd_t), rules) {
            return true;
        }
        if check_pair_slices(s[0][2], s[3][5], t, Some(pd_t), rules) {
            return true;
        }
        if check_pair_slices(s[0][3], s[4][5], t, Some(pd_t), rules) {
            return true;
        }
        if peel_left(s[0][0], t, Some(pd_t), &mut scratch.t15) {
            return true;
        }
        if peel_right(s[5][5], t, Some(pd_t), d, 0, 4, &mut scratch.t04) {
            return true;
        }
    }

    // m = 1: S[0][1] op [2, 6] == N
    if peel_left(s[0][1], target_n, Some(pd_n), &mut scratch.t26) {
        return true;
    }

    // m = 4: [0, 4] op S[5][6] == N
    if peel_right(s[5][6], target_n, Some(pd_n), d, 0, 4, &mut scratch.t04) {
        return true;
    }

    if check_len5_batch(s, d, 1, 5, &mut scratch.t15, rules) {
        return true;
    }
    if check_len5_batch(s, d, 2, 6, &mut scratch.t26, rules) {
        return true;
    }
    check_len5_batch(s, d, 0, 4, &mut scratch.t04, rules)
}

#[derive(Clone, Copy)]
struct RNode {
    val: Frac,
    m: i8,
    li: u32,
    ri: u32,
    op: u8,
}

fn build_expr7(nodes: &[[Vec<RNode>; 7]; 7], i: usize, j: usize, idx: usize, neg: bool) -> String {
    let nd = nodes[i][j][idx];
    if nd.m < 0 {
        let s = nd.val.num.to_string();
        return if neg { format!("-{s}") } else { s };
    }
    let m = usize::try_from(nd.m).unwrap_or(0);
    render_binary(
        nd.op,
        neg,
        |negative| build_expr7(nodes, i, m, nd.li as usize, negative),
        |negative| build_expr7(nodes, m + 1, j, nd.ri as usize, negative),
    )
}

fn find_in_nodes(v: &[RNode], target: Frac) -> Option<usize> {
    v.binary_search_by_key(&target, |nd| nd.val).ok()
}

fn solve_str7(
    d: &[u8; 7],
    nodes: &[[Vec<RNode>; 7]; 7],
    lo: usize,
    hi: usize,
    target: Frac,
    allow_c: bool,
) -> Option<String> {
    let len = hi - lo + 1;
    if len <= 5 {
        return find_in_nodes(&nodes[lo][hi], target)
            .map(|idx| build_expr7(nodes, lo, hi, idx, false));
    }
    if allow_c && d[lo] != 0 && target.den == 1 {
        let val = concat_digits(&d[lo..=hi]);
        if target.num == u128::from(val) {
            return Some(val.to_string());
        }
    }
    for m in lo..hi {
        let llen = m - lo + 1;
        let rlen = hi - m;
        if llen <= 5 && rlen <= 5 {
            let lvec = &nodes[lo][m];
            let rvec = &nodes[m + 1][hi];
            for (li, lnode) in lvec.iter().enumerate() {
                let a = lnode.val;
                let (sum_opt, diff_opt) = target.add_and_abs_diff_ge(a);
                if let Some((r, ge)) = diff_opt
                    && let Some(ri) = find_in_nodes(rvec, r)
                {
                    return Some(format!(
                        "({} {} {})",
                        build_expr7(nodes, lo, m, li, false),
                        if ge { "+" } else { "-" },
                        build_expr7(nodes, m + 1, hi, ri, false)
                    ));
                }
                if let Some(r) = sum_opt
                    && let Some(ri) = find_in_nodes(rvec, r)
                {
                    return Some(format!(
                        "({} + {})",
                        build_expr7(nodes, lo, m, li, true),
                        build_expr7(nodes, m + 1, hi, ri, false)
                    ));
                }
                if a.is_zero() {
                    if target.is_zero() && !rvec.is_empty() {
                        return Some(format!(
                            "({} * {})",
                            build_expr7(nodes, lo, m, li, false),
                            build_expr7(nodes, m + 1, hi, 0, false)
                        ));
                    }
                } else if let Some(r) = target.checked_div(a) {
                    if let Some(ri) = find_in_nodes(rvec, r) {
                        return Some(format!(
                            "({} * {})",
                            build_expr7(nodes, lo, m, li, false),
                            build_expr7(nodes, m + 1, hi, ri, false)
                        ));
                    }
                    if !target.is_zero()
                        && let Some(ri) = find_in_nodes(rvec, r.recip())
                    {
                        return Some(format!(
                            "({} / {})",
                            build_expr7(nodes, lo, m, li, false),
                            build_expr7(nodes, m + 1, hi, ri, false)
                        ));
                    }
                }
            }
            if target.is_zero() {
                if let Some(li) = find_in_nodes(lvec, Frac::ZERO)
                    && let Some((ri, _)) = rvec.iter().enumerate().find(|(_, nd)| !nd.val.is_zero())
                {
                    return Some(format!(
                        "({}^{})",
                        build_expr7(nodes, lo, m, li, false),
                        build_expr7(nodes, m + 1, hi, ri, false)
                    ));
                }
            } else if target.is_one() {
                if let Some(li) = find_in_nodes(lvec, Frac::ONE)
                    && !rvec.is_empty()
                {
                    return Some(format!(
                        "({}^{})",
                        build_expr7(nodes, lo, m, li, false),
                        build_expr7(nodes, m + 1, hi, 0, false)
                    ));
                }
                if let Some(ri) = find_in_nodes(rvec, Frac::ZERO)
                    && let Some((li, _)) = lvec.iter().enumerate().find(|(_, nd)| !nd.val.is_zero())
                {
                    return Some(format!(
                        "({}^{})",
                        build_expr7(nodes, lo, m, li, false),
                        build_expr7(nodes, m + 1, hi, ri, false)
                    ));
                }
            } else {
                let (base, k) = minimal_base_power(target);
                let mut cur = Frac::ONE;
                for u in 1u64..=127 {
                    let Some(next) = cur.checked_mul(base) else {
                        break;
                    };
                    cur = next;
                    let exp = Frac::make(u128::from(k), u128::from(u));
                    if let Some(ri) = find_in_nodes(rvec, exp) {
                        if let Some(li) = find_in_nodes(lvec, cur) {
                            return Some(format!(
                                "({}^{})",
                                build_expr7(nodes, lo, m, li, false),
                                build_expr7(nodes, m + 1, hi, ri, false)
                            ));
                        }
                        if let Some(li) = find_in_nodes(lvec, cur.recip()) {
                            return Some(format!(
                                "({}^{})",
                                build_expr7(nodes, lo, m, li, false),
                                build_expr7(nodes, m + 1, hi, ri, true)
                            ));
                        }
                    }
                }
            }
        } else if llen == 1 {
            let a = Frac::from_u64(u64::from(d[lo]));
            let (sum_opt, diff_opt) = target.add_and_abs_diff_ge(a);
            if let Some((need, ge)) = diff_opt
                && let Some(sub) = solve_str7(d, nodes, lo + 1, hi, need, true)
            {
                return Some(format!("({} {} {sub})", d[lo], if ge { "+" } else { "-" }));
            }
            if let Some(need) = sum_opt
                && let Some(sub) = solve_str7(d, nodes, lo + 1, hi, need, true)
            {
                return Some(format!("(-{} + {sub})", d[lo]));
            }
            if a.is_zero() {
                if target.is_zero() {
                    let sub_val = concat_digits(&d[lo + 1..=hi]);
                    if d[lo + 1] != 0 {
                        return Some(format!("(0 * {sub_val})"));
                    }
                }
            } else if let Some(need) = target.checked_div(a) {
                if let Some(sub) = solve_str7(d, nodes, lo + 1, hi, need, true) {
                    return Some(format!("({} * {sub})", d[lo]));
                }
                if !target.is_zero()
                    && let Some(sub) = solve_str7(d, nodes, lo + 1, hi, need.recip(), true)
                {
                    return Some(format!("({} / {sub})", d[lo]));
                }
            }
            if target.is_one() {
                if a.is_one() && d[lo + 1] != 0 {
                    return Some(format!("(1^{})", concat_digits(&d[lo + 1..=hi])));
                }
                if !a.is_zero()
                    && let Some(sub) = solve_str7(d, nodes, lo + 1, hi, Frac::ZERO, true)
                {
                    return Some(format!("({}^{sub})", d[lo]));
                }
            } else if a.num > 1 && !target.is_zero() {
                let (base, k) = minimal_base_power(target);
                let mut cur = Frac::ONE;
                for u in 1u64..=127 {
                    let Some(next) = cur.checked_mul(base) else {
                        break;
                    };
                    cur = next;
                    if cur == a {
                        let exp = Frac::make(u128::from(k), u128::from(u));
                        if let Some(sub) = solve_str7(d, nodes, lo + 1, hi, exp, true) {
                            return Some(format!("({}^{sub})", d[lo]));
                        }
                    } else if cur.recip() == a {
                        let exp = Frac::make(u128::from(k), u128::from(u));
                        if let Some(sub) = solve_str7(d, nodes, lo + 1, hi, exp, true) {
                            return Some(format!("({}^(-{sub}))", d[lo]));
                        }
                    }
                }
            }
        } else if rlen == 1 {
            let b = Frac::from_u64(u64::from(d[hi]));
            let (sum_opt, diff_opt) = target.add_and_abs_diff_ge(b);
            if let Some((need, ge)) = diff_opt
                && let Some(sub) = solve_str7(d, nodes, lo, hi - 1, need, true)
            {
                return if ge {
                    Some(format!("({sub} + {})", d[hi]))
                } else {
                    Some(format!("(-{sub} + {})", d[hi]))
                };
            }
            if let Some(need) = sum_opt
                && let Some(sub) = solve_str7(d, nodes, lo, hi - 1, need, true)
            {
                return Some(format!("({sub} - {})", d[hi]));
            }
            if b.is_zero() {
                if target.is_zero() && d[lo] != 0 {
                    return Some(format!("({} * 0)", concat_digits(&d[lo..hi])));
                }
                if target.is_one() && d[lo] != 0 {
                    return Some(format!("({}^0)", concat_digits(&d[lo..hi])));
                }
            } else {
                if let Some(need) = target.checked_div(b)
                    && let Some(sub) = solve_str7(d, nodes, lo, hi - 1, need, true)
                {
                    return Some(format!("({sub} * {})", d[hi]));
                }
                if let Some(need) = target.checked_mul(b)
                    && let Some(sub) = solve_str7(d, nodes, lo, hi - 1, need, true)
                {
                    return Some(format!("({sub} / {})", d[hi]));
                }
                if target.is_one() {
                    if let Some(sub) = solve_str7(d, nodes, lo, hi - 1, Frac::ONE, true) {
                        return Some(format!("({sub}^{})", d[hi]));
                    }
                } else if !target.is_zero() {
                    let inv_b = Frac { num: 1, den: b.num };
                    let (pw, pc) = target.pow(inv_b, true, false);
                    if pc >= 1
                        && let Some(sub) = solve_str7(d, nodes, lo, hi - 1, pw[0], true)
                    {
                        return Some(format!("({sub}^{})", d[hi]));
                    }
                    if pc >= 2
                        && let Some(sub) = solve_str7(d, nodes, lo, hi - 1, pw[1], true)
                    {
                        return Some(format!("({sub}^-{})", d[hi]));
                    }
                }
            }
        }
    }
    None
}

fn reconstruct_7(num: u64) -> String {
    let d = digits::<7>(num);
    let mut nodes: [[Vec<RNode>; 7]; 7] = from_fn(|_| from_fn(|_| Vec::new()));
    for i in 0..7 {
        nodes[i][i].push(RNode {
            val: Frac::from_u64(u64::from(d[i])),
            m: -1,
            li: 0,
            ri: 0,
            op: b'0',
        });
    }
    for len in 2..=5 {
        for i in 0..=7 - len {
            let j = i + len - 1;
            let mut cur = Vec::new();
            if d[i] != 0 {
                cur.push(RNode {
                    val: Frac::from_u64(concat_digits(&d[i..=j])),
                    m: -1,
                    li: 0,
                    ri: 0,
                    op: b'0',
                });
            }
            for m in i..j {
                let m_i8 = idx_i8(m);
                for (li, lnode) in nodes[i][m].iter().enumerate() {
                    let li_u = idx32(li);
                    let a = lnode.val;
                    for (ri, rnode) in nodes[m + 1][j].iter().enumerate() {
                        let ri_u = idx32(ri);
                        let b = rnode.val;
                        let mut push = |val: Frac, op: u8| {
                            cur.push(RNode {
                                val,
                                m: m_i8,
                                li: li_u,
                                ri: ri_u,
                                op,
                            });
                        };
                        let (sum_opt, diff_opt) = a.add_and_abs_diff_ge(b);
                        if let Some(r) = sum_opt {
                            push(r, b'+');
                        }
                        if let Some((r, ge)) = diff_opt {
                            push(r, if ge { b'-' } else { b'D' });
                        }
                        if let Some(r) = a.checked_mul(b) {
                            push(r, b'*');
                        }
                        if let Some(r) = a.checked_div(b) {
                            push(r, b'/');
                        }
                        let (pw, pc) = a.pow(b, true, false);
                        if pc >= 1 {
                            push(pw[0], b'^');
                        }
                        if pc >= 2 {
                            push(pw[1], b'P');
                        }
                    }
                }
            }
            cur.sort_unstable_by_key(|nd| nd.val);
            cur.dedup_by_key(|nd| nd.val);
            nodes[i][j] = cur;
        }
    }
    solve_str7(&d, &nodes, 0, 6, Frac::from_u64(num), false)
        .unwrap_or_else(|| String::from("FAILED_RECONSTRUCT"))
}

fn run_audit(nthreads: usize, out_file: &str) -> i32 {
    let file = match File::open("data/7digitnice.txt") {
        Ok(f) => f,
        Err(_) => {
            eprintln!("Error: cannot open data/7digitnice.txt (run from repository root)");
            return 1;
        }
    };
    let mut known7 = FxHashSet::default();
    for line in BufReader::new(file).lines().map_while(Result::ok) {
        if let Some((lhs, _)) = line.split_once('=')
            && let Ok(v) = lhs.trim().parse::<u64>()
        {
            known7.insert(v);
        }
    }
    println!(
        "Loaded {} known 7-digit nice Friedman numbers.",
        known7.len()
    );
    println!("Searching 1,000,000..9,999,999 (128-bit rationals), threads={nthreads}");

    let cache = IntervalCache::build(Rules::default());
    let done_p4 = AtomicUsize::new(0);
    let io_mtx = Mutex::new(());

    let per_p4: Vec<_> = (1000usize..10_000)
        .into_par_iter()
        .map_init(AuditScratch::new, |scratch, p4| {
            let mut loc_all = Vec::new();
            let mut loc_new = Vec::new();

            let d0 = p4 / 1000;
            let d1 = (p4 / 100) % 10;
            let d2 = (p4 / 10) % 10;
            let d3 = p4 % 10;

            let empty = cache.get(1, 0);
            let mut s = [[empty; 7]; 7];
            s[0][0] = cache.get(1, d0);
            s[1][1] = cache.get(1, d1);
            s[2][2] = cache.get(1, d2);
            s[3][3] = cache.get(1, d3);
            s[0][1] = cache.get(2, p4 / 100);
            s[1][2] = cache.get(2, (p4 / 10) % 100);
            s[2][3] = cache.get(2, p4 % 100);
            s[0][2] = cache.get(3, p4 / 10);
            s[1][3] = cache.get(3, p4 % 1000);
            s[0][3] = cache.get(4, p4);

            let mut d = [
                u8::try_from(d0).unwrap_or(0),
                u8::try_from(d1).unwrap_or(0),
                u8::try_from(d2).unwrap_or(0),
                u8::try_from(d3).unwrap_or(0),
                0,
                0,
                0,
            ];

            for d4 in 0usize..10 {
                d[4] = u8::try_from(d4).unwrap_or(0);
                s[4][4] = cache.get(1, d4);
                s[3][4] = cache.get(2, d3 * 10 + d4);
                s[2][4] = cache.get(3, (p4 % 100) * 10 + d4);
                s[1][4] = cache.get(4, (p4 % 1000) * 10 + d4);

                for d5 in 0usize..10 {
                    d[5] = u8::try_from(d5).unwrap_or(0);
                    s[5][5] = cache.get(1, d5);
                    s[4][5] = cache.get(2, d4 * 10 + d5);
                    s[3][5] = cache.get(3, d3 * 100 + d4 * 10 + d5);
                    s[2][5] = cache.get(4, (p4 % 100) * 100 + d4 * 10 + d5);

                    let base = (p4 as u64) * 1000 + (d4 as u64) * 100 + (d5 as u64) * 10;
                    for d6 in 0usize..10 {
                        d[6] = u8::try_from(d6).unwrap_or(0);
                        s[6][6] = cache.get(1, d6);
                        s[5][6] = cache.get(2, d5 * 10 + d6);
                        s[4][6] = cache.get(3, d4 * 100 + d5 * 10 + d6);
                        s[3][6] = cache.get(4, d3 * 1000 + d4 * 100 + d5 * 10 + d6);

                        let n = base + (d6 as u64);
                        if can_make_7_cached(&cache, &s, &d, n, scratch) {
                            loc_all.push(n);
                            if !known7.contains(&n) {
                                let expr = reconstruct_7(n);
                                if let Ok(_lk) = io_mtx.lock() {
                                    println!("NEW: {n} = {expr}");
                                }
                                loc_new.push((n, expr));
                            }
                        }
                    }
                }
            }

            let count = done_p4.fetch_add(1, Ordering::Relaxed) + 1;
            if count.is_multiple_of(1000)
                && let Ok(_lk) = io_mtx.lock()
            {
                println!("  progress: {count}/9000 prefixes...");
            }
            (loc_all, loc_new)
        })
        .collect();

    let mut found_all = Vec::new();
    let mut found_new = Vec::new();
    for (a, b) in per_p4 {
        found_all.extend(a);
        found_new.extend(b);
    }
    found_all.sort_unstable();
    found_new.sort_unstable();

    let mut missed: Vec<u64> = known7
        .iter()
        .copied()
        .filter(|k| found_all.binary_search(k).is_err())
        .collect();
    missed.sort_unstable();

    let failed_reconstruct = found_new
        .iter()
        .filter(|(_, e)| e == "FAILED_RECONSTRUCT")
        .count();

    println!("\n=== 7-digit audit summary ===");
    println!("Total found (u128-rat): {}", found_all.len());
    println!("New (not in data/7digitnice.txt): {}", found_new.len());
    if failed_reconstruct > 0 {
        println!("Reconstruction failures: {failed_reconstruct}");
    }
    println!("Known missed by u128-rat: {}", missed.len());
    for m in missed {
        println!("  MISSED: {m}");
    }

    if !out_file.is_empty() {
        let mut f = match File::create(out_file) {
            Ok(f) => f,
            Err(err) => {
                eprintln!("Cannot open {out_file}: {err}");
                return 1;
            }
        };
        for (n, expr) in &found_new {
            if let Err(err) = writeln!(f, "{n} = {expr}") {
                eprintln!("Write error on {out_file}: {err}");
                return 1;
            }
        }
    }
    i32::from(failed_reconstruct > 0)
}

fn check_7_radical(n: u64) -> bool {
    let d = digits::<7>(n);
    let (s, r) = build_radical_tables::<7>(&d);
    let mut tmp_r = Radical::default();

    let mut can_frac = |lo: usize, hi: usize, t: Frac| -> bool {
        let len = hi - lo + 1;
        if len <= 5 {
            return s[lo][hi].binary_search(&t).is_ok();
        }
        if d[lo] != 0 && t.den == 1 && t.num == u128::from(concat_digits(&d[lo..=hi])) {
            return true;
        }
        let rad_t = (!t.is_zero()).then(|| rad_from_frac(t));
        for m in lo..hi {
            if check_sorted_vecs(&s[lo][m], &s[m + 1][hi], t) {
                return true;
            }
            if t.is_one() && !r[lo][m].is_empty() && s[m + 1][hi].binary_search(&Frac::ZERO).is_ok()
            {
                return true;
            }
            if let Some(ref rt) = rad_t
                && rad_split_hits(
                    &s[lo][m],
                    &r[lo][m],
                    &s[m + 1][hi],
                    &r[m + 1][hi],
                    &mut tmp_r,
                    |x| x == rt,
                )
            {
                return true;
            }
        }
        false
    };

    let t_n = Frac::from_u64(n);
    let rad_n = rad_from_frac(t_n);

    // m = 0: d[0] op [1,6]
    {
        let a = u64::from(d[0]);
        if can_frac(1, 6, Frac::from_u64(n - a))
            || can_frac(1, 6, Frac::from_u64(n + a))
            || can_frac(1, 6, Frac::make(u128::from(n), u128::from(a)))
            || can_frac(1, 6, Frac::make(u128::from(a), u128::from(n)))
        {
            return true;
        }
        if let Some(exp) = digit_log_frac(a, t_n)
            && can_frac(1, 6, exp)
        {
            return true;
        }
    }

    // m = 5: [0,5] op d[6]
    {
        let b = u64::from(d[6]);
        if b == 0 {
            if can_frac(0, 5, t_n) {
                return true;
            }
        } else if b == 1 {
            if can_frac(0, 5, Frac::from_u64(n - 1))
                || can_frac(0, 5, Frac::from_u64(n + 1))
                || can_frac(0, 5, t_n)
                || can_frac(
                    0,
                    5,
                    Frac {
                        num: 1,
                        den: u128::from(n),
                    },
                )
            {
                return true;
            }
        } else {
            if can_frac(0, 5, Frac::from_u64(n - b))
                || can_frac(0, 5, Frac::from_u64(n + b))
                || can_frac(0, 5, Frac::make(u128::from(n), u128::from(b)))
                || can_frac(0, 5, Frac::from_u64(n * b))
            {
                return true;
            }
            if let Some(rt) = exact_kth_root(u128::from(n), u128::from(b)) {
                if can_frac(0, 5, Frac::from_u128(rt)) || can_frac(0, 5, Frac { num: 1, den: rt }) {
                    return true;
                }
            } else {
                let mut rp = Radical::default();
                let mut rn = Radical::default();
                let inv_b = Frac {
                    num: 1,
                    den: u128::from(b),
                };
                if rad_pow_frac(&rad_n, inv_b, false, &mut rp)
                    && rad_pow_frac(&rad_n, inv_b, true, &mut rn)
                {
                    let hit_r = |x: &Radical| *x == rp || *x == rn;
                    for m in 0..5 {
                        for &a in &s[0][m] {
                            if a.is_zero() || a.is_one() {
                                continue;
                            }
                            let mut ra: Option<Radical> = None;
                            for &bv in &s[m + 1][5] {
                                if bv.is_zero() || bv.den == 1 {
                                    continue;
                                }
                                let ra_ref = ra.get_or_insert_with(|| rad_from_frac(a));
                                if rad_pow_frac(ra_ref, bv, false, &mut tmp_r) && hit_r(&tmp_r) {
                                    return true;
                                }
                                if rad_pow_frac(ra_ref, bv, true, &mut tmp_r) && hit_r(&tmp_r) {
                                    return true;
                                }
                            }
                        }
                        if rad_split_hits(
                            &s[0][m],
                            &r[0][m],
                            &s[m + 1][5],
                            &r[m + 1][5],
                            &mut tmp_r,
                            hit_r,
                        ) {
                            return true;
                        }
                    }
                }
            }
        }
    }

    // Middle splits m = 1..=4
    for m in 1..=4 {
        if check_sorted_vecs(&s[0][m], &s[m + 1][6], t_n)
            || rad_split_hits(
                &s[0][m],
                &r[0][m],
                &s[m + 1][6],
                &r[m + 1][6],
                &mut tmp_r,
                |x| *x == rad_n,
            )
        {
            return true;
        }
    }
    false
}

fn run_radical() -> i32 {
    let self_tests = [1_036_324u64, 1_225_043, 1_336_336, 5_378_255];
    let st_res: Vec<(u64, bool)> = self_tests
        .par_iter()
        .map(|&n| (n, check_7_radical(n)))
        .collect();
    for (n, ok) in st_res {
        println!("[SELF-TEST] {n}: {}", if ok { "PASS" } else { "FAIL" });
        if !ok {
            return 1;
        }
    }

    let disputed = [6_835_927u64, 8_397_568, 9_765_595, 9_765_619, 9_765_631];
    let disp_res: Vec<(u64, bool)> = disputed
        .par_iter()
        .map(|&n| (n, check_7_radical(n)))
        .collect();
    let mut found_disputed = false;
    for (n, ok) in disp_res {
        found_disputed |= ok;
        println!(
            "[DISPUTED]  {n}: {}",
            if ok {
                "FOUND"
            } else {
                "NO SOLUTION FOUND (u128-rat + mult-radical)"
            }
        );
    }
    i32::from(found_disputed)
}

fn main() {
    let args = cli_args();
    let mut mode = Mode::Radical;
    let mut nthreads = default_threads();
    let mut out_file = String::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--audit" => mode = Mode::Audit,
            "--radical" => mode = Mode::Radical,
            "--threads" if i + 1 < args.len() => {
                i += 1;
                nthreads = parse_positive_usize(a, &args[i]);
            }
            "--out" if i + 1 < args.len() => {
                i += 1;
                out_file = args[i].clone();
            }
            "--help" | "-h" => {
                println!("Usage: nice_7digit [--radical | --audit] [--threads N] [--out FILE]");
                return;
            }
            _ => {
                eprintln!("Unknown option or missing value: {a}");
                process::exit(1);
            }
        }
        i += 1;
    }

    configure_rayon(nthreads);
    let code = match mode {
        Mode::Audit => run_audit(nthreads, &out_file),
        Mode::Radical => run_radical(),
    };
    if code != 0 {
        process::exit(code);
    }
}
