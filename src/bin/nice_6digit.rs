use std::array::from_fn;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::process;

use rayon::prelude::*;
use rustc_hash::FxHashSet;

use friedman_numbers::frac::{
    Frac, IntervalCache, IntervalSlice, PowerDecomp, Rules, check_pair_slices, check_sorted_vecs,
    digit_log_frac, exact_kth_root,
};
use friedman_numbers::radical::{
    Radical, build_radical_tables, rad_from_frac, rad_mul_div, rad_pow_frac, rad_split_hits,
    rad_to_frac,
};
use friedman_numbers::{
    cli_args, concat_digits, configure_rayon, default_threads, digits, idx_i8, idx32,
    parse_positive_usize, render_binary,
};

#[derive(Clone, Copy, Eq, PartialEq)]
enum Mode {
    Rat,
    Frac,
    Radical,
    Selftest,
    Variant,
}

fn load_known_6digit() -> FxHashSet<u64> {
    let file = match File::open("data/known_6digitnice.txt") {
        Ok(f) => f,
        Err(_) => {
            eprintln!("Error: cannot open data/known_6digitnice.txt (run from repository root)");
            process::exit(1);
        }
    };
    let mut known = FxHashSet::default();
    for line in BufReader::new(file).lines().map_while(Result::ok) {
        for tok in line.split_whitespace() {
            if let Ok(x) = tok.parse::<u64>() {
                known.insert(x);
            }
        }
    }
    known
}

#[derive(Default)]
struct Targets {
    values: [Frac; 6],
    count: usize,
    irrational_root: bool,
}

impl Targets {
    #[inline]
    fn add(&mut self, value: Frac) {
        self.values[self.count] = value;
        self.count += 1;
    }

    #[inline]
    fn slice(&self) -> &[Frac] {
        &self.values[..self.count]
    }
}

#[inline]
fn left_digit(digit: u64, n: u64, fractional: bool) -> Targets {
    let mut targets = Targets::default();
    if digit == 0 {
        targets.add(Frac::from_u64(n));
        return targets;
    }
    targets.add(Frac::from_u64(n - digit));
    targets.add(Frac::from_u64(n + digit));
    targets.add(Frac::make(u128::from(n), u128::from(digit)));
    targets.add(Frac::make(u128::from(digit), u128::from(n)));
    if let Some(exp) = digit_log_frac(digit, Frac::from_u64(n))
        && (fractional || exp.den == 1)
    {
        targets.add(exp);
    }
    targets
}

#[inline]
fn right_digit(digit: u64, n: u64) -> Targets {
    let mut targets = Targets::default();
    if digit == 0 {
        targets.add(Frac::from_u64(n));
        return targets;
    }
    targets.add(Frac::from_u64(n - digit));
    targets.add(Frac::from_u64(n + digit));
    if digit == 1 {
        targets.add(Frac::from_u64(n));
        targets.add(Frac {
            num: 1,
            den: u128::from(n),
        });
        return targets;
    }
    targets.add(Frac::make(u128::from(n), u128::from(digit)));
    targets.add(Frac::from_u64(n * digit));
    if let Some(root) = exact_kth_root(u128::from(n), u128::from(digit)) {
        targets.add(Frac::from_u128(root));
        targets.add(Frac { num: 1, den: root });
    } else {
        targets.irrational_root = true;
    }
    targets
}

#[inline]
fn check_five_cached(
    s: &[[IntervalSlice<'_>; 6]; 6],
    d: &[u8; 6],
    lo: usize,
    hi: usize,
    targets: &Targets,
    rules: Rules,
) -> bool {
    if rules.leading_zero || d[lo] != 0 {
        let f = Frac::from_u64(concat_digits(&d[lo..=hi]));
        if targets.slice().contains(&f) {
            return true;
        }
    }
    for &t in targets.slice() {
        if check_pair_slices(s[lo][lo], s[lo + 1][hi], t, None, rules) {
            return true;
        }
        if check_pair_slices(s[lo][hi - 1], s[hi][hi], t, None, rules) {
            return true;
        }
        let pd = PowerDecomp::of(t);
        if check_pair_slices(s[lo][lo + 1], s[lo + 2][hi], t, Some(pd), rules) {
            return true;
        }
        if check_pair_slices(s[lo][lo + 2], s[lo + 3][hi], t, Some(pd), rules) {
            return true;
        }
    }
    false
}

#[inline]
fn is_nice_friedman_cached(cache: &IntervalCache, n: u64) -> bool {
    let rules = cache.rules;
    let d = digits::<6>(n);
    let u = usize::try_from(n).unwrap_or(0);

    let empty = cache.get(1, 0);
    let mut s = [[empty; 6]; 6];
    s[0][0] = cache.get(1, u / 100_000);
    s[1][1] = cache.get(1, (u / 10_000) % 10);
    s[2][2] = cache.get(1, (u / 1_000) % 10);
    s[3][3] = cache.get(1, (u / 100) % 10);
    s[4][4] = cache.get(1, (u / 10) % 10);
    s[5][5] = cache.get(1, u % 10);

    s[0][1] = cache.get(2, u / 10_000);
    s[1][2] = cache.get(2, (u / 1_000) % 100);
    s[2][3] = cache.get(2, (u / 100) % 100);
    s[3][4] = cache.get(2, (u / 10) % 100);
    s[4][5] = cache.get(2, u % 100);

    s[0][2] = cache.get(3, u / 1_000);
    s[1][3] = cache.get(3, (u / 100) % 1_000);
    s[2][4] = cache.get(3, (u / 10) % 1_000);
    s[3][5] = cache.get(3, u % 1_000);

    s[0][3] = cache.get(4, u / 100);
    s[1][4] = cache.get(4, (u / 10) % 10_000);
    s[2][5] = cache.get(4, u % 10_000);

    let target_n = Frac::from_u64(n);
    let pd_n = PowerDecomp::of(target_n);

    if check_pair_slices(s[0][2], s[3][5], target_n, Some(pd_n), rules) {
        return true;
    }
    if check_pair_slices(s[0][1], s[2][5], target_n, Some(pd_n), rules) {
        return true;
    }
    if check_pair_slices(s[0][3], s[4][5], target_n, Some(pd_n), rules) {
        return true;
    }

    let left = left_digit(u64::from(d[0]), n, rules.fractional);
    if check_five_cached(&s, &d, 1, 5, &left, rules) {
        return true;
    }
    let right = right_digit(u64::from(d[5]), n);
    check_five_cached(&s, &d, 0, 4, &right, rules)
}

#[derive(Clone, Copy)]
struct Node {
    val: Frac,
    m: i8,
    left_idx: u32,
    right_idx: u32,
    op: u8,
}

fn build_expr(
    nodes: &[[Vec<Node>; 6]; 6],
    i: usize,
    j: usize,
    idx: usize,
    negated: bool,
) -> String {
    let nd = nodes[i][j][idx];
    if nd.m < 0 {
        let s = nd.val.num.to_string();
        return if negated { format!("-{s}") } else { s };
    }
    let m = usize::try_from(nd.m).unwrap_or(0);
    render_binary(
        nd.op,
        negated,
        |neg| build_expr(nodes, i, m, nd.left_idx as usize, neg),
        |neg| build_expr(nodes, m + 1, j, nd.right_idx as usize, neg),
    )
}

fn reconstruct(n: u64, allow_frac_exp: bool) -> String {
    let d = digits::<6>(n);
    let mut nodes: [[Vec<Node>; 6]; 6] = from_fn(|_| from_fn(|_| Vec::new()));
    for i in 0..6 {
        nodes[i][i].push(Node {
            val: Frac::from_u64(u64::from(d[i])),
            m: -1,
            left_idx: 0,
            right_idx: 0,
            op: b'0',
        });
    }

    for len in 2..=5 {
        for i in 0..=6 - len {
            let j = i + len - 1;
            let mut cur = Vec::new();
            if d[i] != 0 {
                cur.push(Node {
                    val: Frac::from_u64(concat_digits(&d[i..=j])),
                    m: -1,
                    left_idx: 0,
                    right_idx: 0,
                    op: b'0',
                });
            }
            for m in i..j {
                let m_i8 = idx_i8(m);
                for (li, lnode) in nodes[i][m].iter().enumerate() {
                    let li_u32 = idx32(li);
                    let a = lnode.val;
                    for (ri, rnode) in nodes[m + 1][j].iter().enumerate() {
                        let ri_u32 = idx32(ri);
                        let b = rnode.val;
                        let mut push = |val: Frac, op: u8| {
                            cur.push(Node {
                                val,
                                m: m_i8,
                                left_idx: li_u32,
                                right_idx: ri_u32,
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
                        let (pw, pc) = a.pow(b, allow_frac_exp, false);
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

    let target_n = Frac::from_u64(n);
    for m in 0..5 {
        let m_i8 = idx_i8(m);
        for (li, lnode) in nodes[0][m].iter().enumerate() {
            let li_u32 = idx32(li);
            let a = lnode.val;
            for (ri, rnode) in nodes[m + 1][5].iter().enumerate() {
                let ri_u32 = idx32(ri);
                let b = rnode.val;
                let mut found_op = None;
                let (sum_opt, diff_opt) = a.add_and_abs_diff_ge(b);
                if sum_opt == Some(target_n) {
                    found_op = Some(b'+');
                } else if let Some((r, ge)) = diff_opt
                    && r == target_n
                {
                    found_op = Some(if ge { b'-' } else { b'D' });
                } else if a.checked_mul(b) == Some(target_n) {
                    found_op = Some(b'*');
                } else if a.checked_div(b) == Some(target_n) {
                    found_op = Some(b'/');
                } else {
                    let (pw, pc) = a.pow(b, allow_frac_exp, false);
                    if pc >= 1 && pw[0] == target_n {
                        found_op = Some(b'^');
                    } else if pc >= 2 && pw[1] == target_n {
                        found_op = Some(b'P');
                    }
                }
                if let Some(op) = found_op {
                    nodes[0][5].push(Node {
                        val: target_n,
                        m: m_i8,
                        left_idx: li_u32,
                        right_idx: ri_u32,
                        op,
                    });
                    return build_expr(&nodes, 0, 5, 0, false);
                }
            }
        }
    }
    String::from("FAILED_RECONSTRUCT")
}

fn is_nice_friedman_radical_target(d: &[u8; 6], n: u64) -> bool {
    let (s, r) = build_radical_tables::<6>(d);
    let target_n = Frac::from_u64(n);
    let rad_n = rad_from_frac(target_n);
    let mut tmp_r = Radical::default();

    // k = 2: [0,2] op [3,5] == N
    if check_sorted_vecs(&s[0][2], &s[3][5], target_n)
        || rad_split_hits(&s[0][2], &r[0][2], &s[3][5], &r[3][5], &mut tmp_r, |x| {
            *x == rad_n
        })
    {
        return true;
    }

    // k = 1: [0,1] op [2,5] == N
    if check_sorted_vecs(&s[0][1], &s[2][5], target_n)
        || rad_split_hits(&s[0][1], &r[0][1], &s[2][5], &r[2][5], &mut tmp_r, |x| {
            *x == rad_n
        })
    {
        return true;
    }

    // k = 3: [0,3] op [4,5] == N
    if check_sorted_vecs(&s[0][3], &s[4][5], target_n)
        || rad_split_hits(&s[0][3], &r[0][3], &s[4][5], &r[4][5], &mut tmp_r, |x| {
            *x == rad_n
        })
    {
        return true;
    }

    let mut check_len5_frac = |lo: usize, hi: usize, tgts: &[Frac]| -> bool {
        if d[lo] != 0 && tgts.contains(&Frac::from_u64(concat_digits(&d[lo..=hi]))) {
            return true;
        }
        let rad_tgts: Vec<Radical> = tgts
            .iter()
            .filter(|t| !t.is_zero())
            .map(|&t| rad_from_frac(t))
            .collect();
        for m in lo..hi {
            for &t in tgts {
                if check_sorted_vecs(&s[lo][m], &s[m + 1][hi], t) {
                    return true;
                }
            }
            if rad_split_hits(
                &s[lo][m],
                &r[lo][m],
                &s[m + 1][hi],
                &r[m + 1][hi],
                &mut tmp_r,
                |x| rad_tgts.contains(x),
            ) {
                return true;
            }
        }
        false
    };

    let left = left_digit(u64::from(d[0]), n, true);
    if check_len5_frac(1, 5, left.slice()) {
        return true;
    }
    let right = right_digit(u64::from(d[5]), n);
    if check_len5_frac(0, 4, right.slice()) {
        return true;
    }

    if right.irrational_root {
        let mut rpos = Radical::default();
        let mut rneg = Radical::default();
        let inv_b = Frac {
            num: 1,
            den: u128::from(d[5]),
        };
        if rad_pow_frac(&rad_n, inv_b, false, &mut rpos)
            && rad_pow_frac(&rad_n, inv_b, true, &mut rneg)
        {
            let hit_rad = |x: &Radical| *x == rpos || *x == rneg;
            for m in 0..4 {
                for &a in &s[0][m] {
                    if a.is_zero() || a.is_one() {
                        continue;
                    }
                    let mut ra: Option<Radical> = None;
                    for &b in &s[m + 1][4] {
                        if b.is_zero() || b.den == 1 {
                            continue;
                        }
                        let ra_ref = ra.get_or_insert_with(|| rad_from_frac(a));
                        if rad_pow_frac(ra_ref, b, false, &mut tmp_r) && hit_rad(&tmp_r) {
                            return true;
                        }
                        if rad_pow_frac(ra_ref, b, true, &mut tmp_r) && hit_rad(&tmp_r) {
                            return true;
                        }
                    }
                }
                if rad_split_hits(
                    &s[0][m],
                    &r[0][m],
                    &s[m + 1][4],
                    &r[m + 1][4],
                    &mut tmp_r,
                    hit_rad,
                ) {
                    return true;
                }
            }
        }
    }

    false
}

#[derive(Clone)]
struct RNode {
    fval: Frac,
    rval: Radical,
    m: i8,
    left_is_rad: bool,
    right_is_rad: bool,
    li: u32,
    ri: u32,
    op: u8,
}

fn build_rexpr(
    fn_tbl: &[[Vec<RNode>; 6]; 6],
    rn_tbl: &[[Vec<RNode>; 6]; 6],
    i: usize,
    j: usize,
    is_rad: bool,
    idx: usize,
    negated: bool,
) -> String {
    let nd = if is_rad {
        &rn_tbl[i][j][idx]
    } else {
        &fn_tbl[i][j][idx]
    };
    if nd.m < 0 {
        let s = nd.fval.num.to_string();
        return if negated { format!("-{s}") } else { s };
    }
    let m = usize::try_from(nd.m).unwrap_or(0);
    render_binary(
        nd.op,
        negated,
        |neg| build_rexpr(fn_tbl, rn_tbl, i, m, nd.left_is_rad, nd.li as usize, neg),
        |neg| {
            build_rexpr(
                fn_tbl,
                rn_tbl,
                m + 1,
                j,
                nd.right_is_rad,
                nd.ri as usize,
                neg,
            )
        },
    )
}

fn reconstruct_radical_target(d: &[u8; 6], n: u64) -> String {
    let mut fn_tbl: [[Vec<RNode>; 6]; 6] = from_fn(|_| from_fn(|_| Vec::new()));
    let mut rn_tbl: [[Vec<RNode>; 6]; 6] = from_fn(|_| from_fn(|_| Vec::new()));

    for i in 0..6 {
        fn_tbl[i][i].push(RNode {
            fval: Frac::from_u64(u64::from(d[i])),
            rval: Radical::default(),
            m: -1,
            left_is_rad: false,
            right_is_rad: false,
            li: 0,
            ri: 0,
            op: b'0',
        });
    }

    let mut tmp_r = Radical::default();
    for len in 2..=5 {
        for i in 0..=6 - len {
            let j = i + len - 1;
            let mut cur_f = Vec::new();
            let mut cur_r = Vec::new();
            if d[i] != 0 {
                cur_f.push(RNode {
                    fval: Frac::from_u64(concat_digits(&d[i..=j])),
                    rval: Radical::default(),
                    m: -1,
                    left_is_rad: false,
                    right_is_rad: false,
                    li: 0,
                    ri: 0,
                    op: b'0',
                });
            }
            let push_rf = |rad: &Radical,
                           cur_f: &mut Vec<RNode>,
                           cur_r: &mut Vec<RNode>,
                           m: i8,
                           sides: (bool, bool),
                           idxs: (u32, u32),
                           op: u8| {
                if let Some(f) = rad_to_frac(rad) {
                    cur_f.push(RNode {
                        fval: f,
                        rval: Radical::default(),
                        m,
                        left_is_rad: sides.0,
                        right_is_rad: sides.1,
                        li: idxs.0,
                        ri: idxs.1,
                        op,
                    });
                } else {
                    cur_r.push(RNode {
                        fval: Frac::ZERO,
                        rval: rad.clone(),
                        m,
                        left_is_rad: sides.0,
                        right_is_rad: sides.1,
                        li: idxs.0,
                        ri: idxs.1,
                        op,
                    });
                }
            };

            for m in i..j {
                let m_i8 = idx_i8(m);
                for (li, lnode) in fn_tbl[i][m].iter().enumerate() {
                    let li_u = idx32(li);
                    let a = lnode.fval;
                    let mut ra: Option<Radical> = None;
                    for (ri, rnode) in fn_tbl[m + 1][j].iter().enumerate() {
                        let ri_u = idx32(ri);
                        let b = rnode.fval;
                        let (sum_opt, diff_opt) = a.add_and_abs_diff_ge(b);
                        if let Some(fr) = sum_opt {
                            cur_f.push(RNode {
                                fval: fr,
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: false,
                                right_is_rad: false,
                                li: li_u,
                                ri: ri_u,
                                op: b'+',
                            });
                        }
                        if let Some((fr, ge)) = diff_opt {
                            cur_f.push(RNode {
                                fval: fr,
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: false,
                                right_is_rad: false,
                                li: li_u,
                                ri: ri_u,
                                op: if ge { b'-' } else { b'D' },
                            });
                        }
                        if let Some(fr) = a.checked_mul(b) {
                            cur_f.push(RNode {
                                fval: fr,
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: false,
                                right_is_rad: false,
                                li: li_u,
                                ri: ri_u,
                                op: b'*',
                            });
                        }
                        if let Some(fr) = a.checked_div(b) {
                            cur_f.push(RNode {
                                fval: fr,
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: false,
                                right_is_rad: false,
                                li: li_u,
                                ri: ri_u,
                                op: b'/',
                            });
                        }
                        let (fp, pc) = a.pow(b, true, false);
                        if pc >= 1 {
                            cur_f.push(RNode {
                                fval: fp[0],
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: false,
                                right_is_rad: false,
                                li: li_u,
                                ri: ri_u,
                                op: b'^',
                            });
                        }
                        if pc >= 2 {
                            cur_f.push(RNode {
                                fval: fp[1],
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: false,
                                right_is_rad: false,
                                li: li_u,
                                ri: ri_u,
                                op: b'P',
                            });
                        }
                        if pc == 0 && !a.is_zero() && !a.is_one() && !b.is_zero() {
                            let ra_ref = ra.get_or_insert_with(|| rad_from_frac(a));
                            if rad_pow_frac(ra_ref, b, false, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (false, false),
                                    (li_u, ri_u),
                                    b'^',
                                );
                            }
                            if rad_pow_frac(ra_ref, b, true, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (false, false),
                                    (li_u, ri_u),
                                    b'P',
                                );
                            }
                        }
                    }
                }
                if !rn_tbl[m + 1][j].is_empty() {
                    for (li, lnode) in fn_tbl[i][m].iter().enumerate() {
                        let li_u = idx32(li);
                        let a = lnode.fval;
                        if a.is_zero() {
                            cur_f.push(RNode {
                                fval: Frac::ZERO,
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: false,
                                right_is_rad: true,
                                li: li_u,
                                ri: 0,
                                op: b'*',
                            });
                            continue;
                        }
                        let ra = rad_from_frac(a);
                        for (ri, rnode) in rn_tbl[m + 1][j].iter().enumerate() {
                            let ri_u = idx32(ri);
                            if rad_mul_div(&ra, &rnode.rval, false, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (false, true),
                                    (li_u, ri_u),
                                    b'*',
                                );
                            }
                            if rad_mul_div(&ra, &rnode.rval, true, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (false, true),
                                    (li_u, ri_u),
                                    b'/',
                                );
                            }
                        }
                    }
                }
                if !rn_tbl[i][m].is_empty() {
                    for (ri, rnode) in fn_tbl[m + 1][j].iter().enumerate() {
                        let ri_u = idx32(ri);
                        let b = rnode.fval;
                        if b.is_zero() {
                            cur_f.push(RNode {
                                fval: Frac::ZERO,
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: true,
                                right_is_rad: false,
                                li: 0,
                                ri: ri_u,
                                op: b'*',
                            });
                            cur_f.push(RNode {
                                fval: Frac::ONE,
                                rval: Radical::default(),
                                m: m_i8,
                                left_is_rad: true,
                                right_is_rad: false,
                                li: 0,
                                ri: ri_u,
                                op: b'^',
                            });
                            continue;
                        }
                        let rb = rad_from_frac(b);
                        for (li, lnode) in rn_tbl[i][m].iter().enumerate() {
                            let li_u = idx32(li);
                            if rad_mul_div(&lnode.rval, &rb, false, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (true, false),
                                    (li_u, ri_u),
                                    b'*',
                                );
                            }
                            if rad_mul_div(&lnode.rval, &rb, true, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (true, false),
                                    (li_u, ri_u),
                                    b'/',
                                );
                            }
                            if rad_pow_frac(&lnode.rval, b, false, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (true, false),
                                    (li_u, ri_u),
                                    b'^',
                                );
                            }
                            if rad_pow_frac(&lnode.rval, b, true, &mut tmp_r) {
                                push_rf(
                                    &tmp_r,
                                    &mut cur_f,
                                    &mut cur_r,
                                    m_i8,
                                    (true, false),
                                    (li_u, ri_u),
                                    b'P',
                                );
                            }
                        }
                    }
                }
            }
            cur_f.sort_unstable_by_key(|nd| nd.fval);
            cur_f.dedup_by_key(|nd| nd.fval);
            cur_r.sort_unstable_by(|a, b| a.rval.cmp(&b.rval));
            cur_r.dedup_by(|a, b| a.rval == b.rval);
            fn_tbl[i][j] = cur_f;
            rn_tbl[i][j] = cur_r;
        }
    }

    let target_n = Frac::from_u64(n);
    let rad_n = rad_from_frac(target_n);
    let emit = |fn_tbl: &mut [[Vec<RNode>; 6]; 6],
                rn_tbl: &[[Vec<RNode>; 6]; 6],
                m: i8,
                sides: (bool, bool),
                idxs: (u32, u32),
                op: u8| {
        fn_tbl[0][5].push(RNode {
            fval: target_n,
            rval: Radical::default(),
            m,
            left_is_rad: sides.0,
            right_is_rad: sides.1,
            li: idxs.0,
            ri: idxs.1,
            op,
        });
        build_rexpr(fn_tbl, rn_tbl, 0, 5, false, 0, false)
    };

    for m in 0..5 {
        let m_i8 = idx_i8(m);
        for (li, lnode) in fn_tbl[0][m].iter().enumerate() {
            let li_u = idx32(li);
            let a = lnode.fval;
            for (ri, rnode) in fn_tbl[m + 1][5].iter().enumerate() {
                let ri_u = idx32(ri);
                let b = rnode.fval;
                let mut hit = None;
                let (sum_opt, diff_opt) = a.add_and_abs_diff_ge(b);
                if sum_opt == Some(target_n) {
                    hit = Some(b'+');
                } else if let Some((fr, ge)) = diff_opt
                    && fr == target_n
                {
                    hit = Some(if ge { b'-' } else { b'D' });
                } else if a.checked_mul(b) == Some(target_n) {
                    hit = Some(b'*');
                } else if a.checked_div(b) == Some(target_n) {
                    hit = Some(b'/');
                } else {
                    let (fp, pc) = a.pow(b, true, false);
                    if pc >= 1 && fp[0] == target_n {
                        hit = Some(b'^');
                    } else if pc >= 2 && fp[1] == target_n {
                        hit = Some(b'P');
                    }
                }
                if let Some(op) = hit {
                    return emit(&mut fn_tbl, &rn_tbl, m_i8, (false, false), (li_u, ri_u), op);
                }
            }
        }
        for (li, lnode) in rn_tbl[0][m].iter().enumerate() {
            let li_u = idx32(li);
            for (ri, rnode) in rn_tbl[m + 1][5].iter().enumerate() {
                let ri_u = idx32(ri);
                if rad_mul_div(&lnode.rval, &rnode.rval, false, &mut tmp_r) && tmp_r == rad_n {
                    return emit(&mut fn_tbl, &rn_tbl, m_i8, (true, true), (li_u, ri_u), b'*');
                }
                if rad_mul_div(&lnode.rval, &rnode.rval, true, &mut tmp_r) && tmp_r == rad_n {
                    return emit(&mut fn_tbl, &rn_tbl, m_i8, (true, true), (li_u, ri_u), b'/');
                }
            }
        }
        if !rn_tbl[m + 1][5].is_empty() {
            for (li, lnode) in fn_tbl[0][m].iter().enumerate() {
                let li_u = idx32(li);
                let a = lnode.fval;
                if a.is_zero() {
                    continue;
                }
                let ra = rad_from_frac(a);
                for (ri, rnode) in rn_tbl[m + 1][5].iter().enumerate() {
                    let ri_u = idx32(ri);
                    if rad_mul_div(&ra, &rnode.rval, false, &mut tmp_r) && tmp_r == rad_n {
                        return emit(
                            &mut fn_tbl,
                            &rn_tbl,
                            m_i8,
                            (false, true),
                            (li_u, ri_u),
                            b'*',
                        );
                    }
                    if rad_mul_div(&ra, &rnode.rval, true, &mut tmp_r) && tmp_r == rad_n {
                        return emit(
                            &mut fn_tbl,
                            &rn_tbl,
                            m_i8,
                            (false, true),
                            (li_u, ri_u),
                            b'/',
                        );
                    }
                }
            }
        }
        if !rn_tbl[0][m].is_empty() {
            for (ri, rnode) in fn_tbl[m + 1][5].iter().enumerate() {
                let ri_u = idx32(ri);
                let b = rnode.fval;
                if b.is_zero() {
                    continue;
                }
                let rb = rad_from_frac(b);
                for (li, lnode) in rn_tbl[0][m].iter().enumerate() {
                    let li_u = idx32(li);
                    if rad_mul_div(&lnode.rval, &rb, false, &mut tmp_r) && tmp_r == rad_n {
                        return emit(
                            &mut fn_tbl,
                            &rn_tbl,
                            m_i8,
                            (true, false),
                            (li_u, ri_u),
                            b'*',
                        );
                    }
                    if rad_mul_div(&lnode.rval, &rb, true, &mut tmp_r) && tmp_r == rad_n {
                        return emit(
                            &mut fn_tbl,
                            &rn_tbl,
                            m_i8,
                            (true, false),
                            (li_u, ri_u),
                            b'/',
                        );
                    }
                    if rad_pow_frac(&lnode.rval, b, false, &mut tmp_r) && tmp_r == rad_n {
                        return emit(
                            &mut fn_tbl,
                            &rn_tbl,
                            m_i8,
                            (true, false),
                            (li_u, ri_u),
                            b'^',
                        );
                    }
                    if rad_pow_frac(&lnode.rval, b, true, &mut tmp_r) && tmp_r == rad_n {
                        return emit(
                            &mut fn_tbl,
                            &rn_tbl,
                            m_i8,
                            (true, false),
                            (li_u, ri_u),
                            b'P',
                        );
                    }
                }
            }
        }
    }
    String::from("FAILED_RECONSTRUCT")
}

fn reconstruct_radical(n: u64) -> String {
    reconstruct_radical_target(&digits::<6>(n), n)
}

fn run_selftest() -> i32 {
    let tests: [([u8; 6], u64, &str); 7] = [
        ([7, 5, 4, 2, 1, 3], 214_375, "(7 * 5^(4/(2+1)))^3 = 214375"),
        (
            [2, 3, 4, 3, 6, 0],
            390_625,
            "((2+3)^(-4/3))^-6 + 0 = 390625",
        ),
        ([2, 1, 2, 8, 5, 2], 256, "2^(1/2) * 8^(5/2) = 256"),
        (
            [9, 4, 8, 9, 4, 2],
            531_441,
            "9^48 / 9^42 = 531441 (both > u128)",
        ),
        (
            [9, 4, 2, 9, 3, 6],
            531_441,
            "9^42 / 9^36 = 531441 (mixed R/S)",
        ),
        ([9, 4, 8, 1, 8, 0], 531_441, "(9^48)^(1/8) + 0 = 531441"),
        (
            [5, 3, 1, 2, 4, 0],
            1_953_125,
            "5^((3^(-1/2))^-4) + 0 = 1953125",
        ),
    ];
    let mut ok = true;
    for (d, target, desc) in tests {
        let res = is_nice_friedman_radical_target(&d, target);
        println!("{} {desc}", if res { "[PASS]" } else { "[FAIL]" });
        if !res {
            ok = false;
        }
    }
    let mixed_expr = reconstruct_radical_target(&[9, 4, 2, 9, 3, 6], 531_441);
    let mixed_ok = mixed_expr != "FAILED_RECONSTRUCT";
    println!(
        "{} reconstruct mixed R/S: {mixed_expr}",
        if mixed_ok { "[PASS]" } else { "[FAIL]" }
    );
    if !mixed_ok {
        ok = false;
    }

    let cache_default = IntervalCache::build(Rules::default());
    let cache_lead0 = IntervalCache::build(Rules {
        leading_zero: true,
        ..Rules::default()
    });
    let cache_00 = IntervalCache::build(Rules {
        zero_to_zero: true,
        ..Rules::default()
    });
    let variant = !is_nice_friedman_cached(&cache_default, 470_600)
        && !is_nice_friedman_cached(&cache_lead0, 470_600)
        && is_nice_friedman_cached(&cache_00, 470_600);
    println!(
        "{} 470600 requires the 0^0 rule",
        if variant { "[PASS]" } else { "[FAIL]" }
    );
    if ok && variant { 0 } else { 1 }
}

fn has_zero_digit(mut n: u64) -> bool {
    while n > 0 {
        if n.is_multiple_of(10) {
            return true;
        }
        n /= 10;
    }
    false
}

fn run_variant(allow_00: bool, allow_lead0: bool) -> i32 {
    let known = load_known_6digit();
    let rules = Rules {
        fractional: true,
        zero_to_zero: allow_00,
        leading_zero: allow_lead0,
    };
    let cache = IntervalCache::build(rules);
    let mut found: Vec<u64> = (100_000u64..1_000_000)
        .into_par_iter()
        .filter(|&n| {
            if known.contains(&n) {
                return false;
            }
            if !allow_00 && !has_zero_digit(n) {
                return false;
            }
            is_nice_friedman_cached(&cache, n)
        })
        .collect();
    found.sort_unstable();
    println!(
        "Variant (allow_00={}, allow_lead0={}): new count = {}",
        u8::from(allow_00),
        u8::from(allow_lead0),
        found.len()
    );
    for n in found {
        println!("  {n}");
    }
    0
}

fn run_search(mode: Mode, nthreads: usize, out_file: &str) -> i32 {
    let known = load_known_6digit();
    let radical = mode == Mode::Radical;
    let fractional = mode == Mode::Frac;
    let mode_name = match mode {
        Mode::Rat => "rat",
        Mode::Frac => "frac",
        Mode::Radical => "radical",
        Mode::Selftest | Mode::Variant => unreachable!(),
    };
    println!(
        "Loaded {} known 6-digit nice Friedman numbers.",
        known.len()
    );
    println!("Running 6-digit search, mode={mode_name}, threads={nthreads}");

    let mut found: Vec<u64> = if radical {
        let cache = IntervalCache::build(Rules::default());
        (100_000u64..1_000_000)
            .into_par_iter()
            .filter(|&n| {
                is_nice_friedman_cached(&cache, n)
                    || is_nice_friedman_radical_target(&digits::<6>(n), n)
            })
            .collect()
    } else {
        let rules = Rules {
            fractional,
            zero_to_zero: false,
            leading_zero: false,
        };
        let cache = IntervalCache::build(rules);
        (100_000u64..1_000_000)
            .into_par_iter()
            .filter(|&n| is_nice_friedman_cached(&cache, n))
            .collect()
    };
    found.sort_unstable();

    let mut missed: Vec<u64> = known
        .iter()
        .copied()
        .filter(|n| found.binary_search(n).is_err())
        .collect();
    missed.sort_unstable();
    let added: Vec<u64> = found
        .iter()
        .copied()
        .filter(|n| !known.contains(n))
        .collect();

    println!(
        "Total found: {}, known missed: {}, new: {}",
        found.len(),
        missed.len(),
        added.len()
    );
    for &n in &missed {
        println!("  MISSED: {n}");
    }

    let mut output = if out_file.is_empty() {
        None
    } else {
        match File::create(out_file) {
            Ok(f) => Some(f),
            Err(err) => {
                eprintln!("Cannot open {out_file}: {err}");
                return 1;
            }
        }
    };

    let mut failed_reconstruct = false;
    for &n in &added {
        let expr = if radical {
            reconstruct_radical(n)
        } else {
            reconstruct(n, fractional)
        };
        if expr == "FAILED_RECONSTRUCT" {
            failed_reconstruct = true;
        }
        println!("  NEW: {n} = {expr}");
        if let Some(ref mut f) = output
            && let Err(err) = writeln!(f, "{n} = {expr}")
        {
            eprintln!("Write error on {out_file}: {err}");
            return 1;
        }
    }

    if missed.is_empty() && !failed_reconstruct {
        0
    } else {
        1
    }
}

fn main() {
    let args = cli_args();
    let mut mode = Mode::Frac;
    let mut allow_00 = false;
    let mut allow_lead0 = false;
    let mut nthreads = default_threads();
    let mut out_file = String::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--rat" => mode = Mode::Rat,
            "--frac" => mode = Mode::Frac,
            "--radical" => mode = Mode::Radical,
            "--selftest" => mode = Mode::Selftest,
            "--00" => {
                mode = Mode::Variant;
                allow_00 = true;
            }
            "--lead0" => {
                mode = Mode::Variant;
                allow_lead0 = true;
            }
            "--threads" if i + 1 < args.len() => {
                i += 1;
                nthreads = parse_positive_usize(a, &args[i]);
            }
            "--out" if i + 1 < args.len() => {
                i += 1;
                out_file = args[i].clone();
            }
            "--help" | "-h" => {
                println!(
                    "Usage: nice_6digit [--rat | --frac | --radical | --selftest | --lead0 | --00] [--threads N] [--out FILE]"
                );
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
        Mode::Selftest => run_selftest(),
        Mode::Variant => run_variant(allow_00, allow_lead0),
        _ => run_search(mode, nthreads, &out_file),
    };
    if code != 0 {
        process::exit(code);
    }
}
