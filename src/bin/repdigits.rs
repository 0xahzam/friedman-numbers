use std::collections::hash_map::Entry as MapEntry;
use std::process;
use std::sync::Mutex;

use rayon::prelude::*;
use rustc_hash::FxHashSet;

use friedman_numbers::frac::{Frac, FracMap, minimal_base_power};
use friedman_numbers::{
    cli_args, combine_unordered, configure_rayon, default_threads, idx32, parse_positive_usize,
    render_binary,
};

const RECORD: [usize; 10] = [0, 11, 14, 9, 15, 10, 16, 14, 14, 8];
const LEAF: u32 = u32::MAX;
const NONE: u32 = u32::MAX;

/// For `d == 1`, any `used <= budget` pads via `* 1`.
/// For `d >= 2`, `used == budget` or `budget - used >= 2` pads via `+ (d - d)` and `* d^(d - d)`.
#[inline]
fn valid_used(d: u8, budget: usize, used: usize, forbid_one_short: bool) -> bool {
    used <= budget && (!forbid_one_short || used == budget || d == 1 || budget - used >= 2)
}

/// Pads an expression using `used < target_n` copies of digit `d` to use exactly `target_n` copies.
fn pad_repdigit_expr(d: u8, target_n: usize, used: usize, mut expr: String) -> String {
    let mut rem = target_n - used;
    if rem == 0 {
        return expr;
    }
    if d == 1 {
        while rem > 0 {
            expr = format!("({expr} * 1)");
            rem -= 1;
        }
        return expr;
    }
    if rem % 2 == 1 {
        expr = format!("({expr} * ({d}^({d} - {d})))");
        rem -= 3;
    }
    while rem >= 2 {
        expr = format!("({expr} + ({d} - {d}))");
        rem -= 2;
    }
    expr
}

fn make_repdigit(d: u8, n: usize) -> Option<u128> {
    let mut v = 0u128;
    for _ in 0..n {
        v = v.checked_mul(10)?.checked_add(u128::from(d))?;
    }
    Some(v)
}

#[derive(Clone, Copy)]
struct Entry {
    val: Frac,
    cost: u8,
    li: u32,
    ri: u32,
    op: u8,
}

/// Stores up to two witnesses per value: `first` at minimal cost `c0`, and (for `d >= 2`)
/// `second` at cost `c0 + 1` when reachable. Every cost `>= c0 + 2` is dominated by `first`
/// plus legal padding, so keeping `(c0, c0 + 1)` is exact for fixed-length repdigit searches.
#[derive(Clone, Copy)]
struct BestPair {
    first: u32,
    second: u32,
}

fn expr_of(pool: &[Entry], idx: u32, neg: bool) -> String {
    let e = pool[idx as usize];
    if e.li == LEAF {
        let s = e.val.num.to_string();
        return if neg { format!("-{s}") } else { s };
    }
    render_binary(
        e.op,
        neg,
        |negative| expr_of(pool, e.li, negative),
        |negative| expr_of(pool, e.ri, negative),
    )
}

struct RepdigitSolver {
    d: u8,
    max_k: usize,
    pool: Vec<Entry>,
    best: FracMap<BestPair>,
    by_cost: Vec<Vec<u32>>,
}

#[derive(Clone, Copy)]
struct SolveCtx {
    is_root: bool,
    forbid_one_short: bool,
    allow_par: bool,
}

#[derive(Clone, Copy)]
struct PeelCtx {
    target: Frac,
    base_pow: Option<(Frac, u64)>,
    forbid_one_short: bool,
    child_parallel: bool,
}

impl RepdigitSolver {
    fn new(d: u8, max_k: usize) -> Self {
        Self {
            d,
            max_k,
            pool: Vec::with_capacity(600_000),
            best: FracMap::default(),
            by_cost: vec![Vec::new(); max_k + 1],
        }
    }

    #[inline]
    fn needs_value(&self, f: Frac, cost: usize) -> bool {
        let Some(bp) = self.best.get(f) else {
            return true;
        };
        if self.d == 1 || bp.second != NONE {
            return false;
        }
        usize::from(self.pool[bp.first as usize].cost) + 1 == cost
    }

    #[inline]
    fn add_entry(&mut self, f: Frac, cost: usize, li: u32, ri: u32, op: u8) {
        let next_idx = idx32(self.pool.len());
        assert!(next_idx < LEAF, "repdigit pool exceeded u32::MAX - 1");
        let cost_u8 = u8::try_from(cost).unwrap_or_else(|_| panic!("cost {cost} exceeds u8::MAX"));
        let keep_second = self.d >= 2;
        let pool = &self.pool;

        let accepted = if let Some(f64) = f.to_frac64() {
            match self.best.small.entry(f64) {
                MapEntry::Vacant(e) => {
                    e.insert(BestPair {
                        first: next_idx,
                        second: NONE,
                    });
                    true
                }
                MapEntry::Occupied(mut e) => {
                    let bp = e.get_mut();
                    if keep_second
                        && bp.second == NONE
                        && usize::from(pool[bp.first as usize].cost) + 1 == cost
                    {
                        bp.second = next_idx;
                        true
                    } else {
                        false
                    }
                }
            }
        } else {
            match self.best.big.entry(f) {
                MapEntry::Vacant(e) => {
                    e.insert(BestPair {
                        first: next_idx,
                        second: NONE,
                    });
                    true
                }
                MapEntry::Occupied(mut e) => {
                    let bp = e.get_mut();
                    if keep_second
                        && bp.second == NONE
                        && usize::from(pool[bp.first as usize].cost) + 1 == cost
                    {
                        bp.second = next_idx;
                        true
                    } else {
                        false
                    }
                }
            }
        };

        if accepted {
            self.pool.push(Entry {
                val: f,
                cost: cost_u8,
                li,
                ri,
                op,
            });
            self.by_cost[cost].push(next_idx);
        }
    }

    fn build(&mut self, io_mtx: &Mutex<()>) {
        self.best.reserve(600_000);
        for k in 1..=self.max_k {
            if let Some(rep) = make_repdigit(self.d, k) {
                self.add_entry(Frac::from_u128(rep), k, LEAF, LEAF, b'0');
            }
            for a in 1..k {
                let b = k - a;
                let la = self.by_cost[a].len();
                let lb = self.by_cost[b].len();
                let work = la.saturating_mul(lb);
                if work >= 64_000 {
                    let left_ids = &self.by_cost[a];
                    let right_ids = &self.by_cost[b];
                    let pool = &self.pool;
                    let chunks: Vec<Vec<(Frac, u32, u32, u8)>> =
                        if left_ids.len() >= right_ids.len() {
                            let chunk_sz = (left_ids.len() / 64).clamp(1, 64);
                            left_ids
                                .par_chunks(chunk_sz)
                                .map(|chunk| {
                                    let mut buf = Vec::with_capacity(512);
                                    let mut local_seen = FxHashSet::default();
                                    for &li in chunk {
                                        let fv = pool[li as usize].val;
                                        for &ri in right_ids {
                                            let gv = pool[ri as usize].val;
                                            let sym = a < b || (a == b && li <= ri);
                                            combine_unordered(fv, gv, sym, |value, op| {
                                                if self.needs_value(value, k)
                                                    && local_seen.insert(value)
                                                {
                                                    buf.push((value, li, ri, op));
                                                }
                                            });
                                        }
                                    }
                                    buf
                                })
                                .collect()
                        } else {
                            let chunk_sz = (right_ids.len() / 64).clamp(1, 256);
                            right_ids
                                .par_chunks(chunk_sz)
                                .map(|chunk| {
                                    let mut buf = Vec::with_capacity(512);
                                    let mut local_seen = FxHashSet::default();
                                    for &li in left_ids {
                                        let fv = pool[li as usize].val;
                                        for &ri in chunk {
                                            let gv = pool[ri as usize].val;
                                            let sym = a < b || (a == b && li <= ri);
                                            combine_unordered(fv, gv, sym, |value, op| {
                                                if self.needs_value(value, k)
                                                    && local_seen.insert(value)
                                                {
                                                    buf.push((value, li, ri, op));
                                                }
                                            });
                                        }
                                    }
                                    buf
                                })
                                .collect()
                        };
                    for buf in chunks {
                        for (val, li, ri, op) in buf {
                            self.add_entry(val, k, li, ri, op);
                        }
                    }
                } else {
                    let mut pending = Vec::new();
                    for &li in &self.by_cost[a] {
                        let fv = self.pool[li as usize].val;
                        for &ri in &self.by_cost[b] {
                            let gv = self.pool[ri as usize].val;
                            let sym = a < b || (a == b && li <= ri);
                            combine_unordered(fv, gv, sym, |value, op| {
                                if self.needs_value(value, k) {
                                    pending.push((value, li, ri, op));
                                }
                            });
                        }
                    }
                    for (val, li, ri, op) in pending {
                        self.add_entry(val, k, li, ri, op);
                    }
                }
            }
            if let Ok(_lk) = io_mtx.lock() {
                println!(
                    "  [d={}] k={k}: new={}, total={}",
                    self.d,
                    self.by_cost[k].len(),
                    self.pool.len()
                );
            }
        }
    }

    /// Finds a witness for `f` whose cost `c` makes `base_cost + c` valid for `(budget, forbid_one_short)`.
    #[inline]
    fn lookup_valid(
        &self,
        f: Frac,
        base_cost: usize,
        budget: usize,
        forbid_one_short: bool,
        forbid_leaf: bool,
    ) -> Option<(usize, u32)> {
        let bp = self.best.get(f)?;
        for idx in [bp.first, bp.second] {
            if idx == NONE {
                break;
            }
            let e = self.pool[idx as usize];
            if forbid_leaf && e.li == LEAF {
                continue;
            }
            let total = base_cost + usize::from(e.cost);
            if valid_used(self.d, budget, total, forbid_one_short) {
                return Some((usize::from(e.cost), idx));
            }
        }
        None
    }

    fn check_2way(
        &self,
        target: Frac,
        budget: usize,
        ctx: SolveCtx,
        base_pow: Option<(Frac, u64)>,
    ) -> Option<(usize, String)> {
        if let Some((c0, idx)) =
            self.lookup_valid(target, 0, budget, ctx.forbid_one_short, ctx.is_root)
        {
            return Some((c0, expr_of(&self.pool, idx, false)));
        }
        if budget > 2 * self.max_k {
            return None;
        }

        if let Some((base, k)) = base_pow {
            let mut cur = Frac::ONE;
            for u in 1u64..=127 {
                let Some(next) = cur.checked_mul(base) else {
                    break;
                };
                cur = next;
                let exp = Frac::make(u128::from(k), u128::from(u));
                if let Some(ebp) = self.best.get(exp) {
                    for ei in [ebp.first, ebp.second] {
                        if ei == NONE {
                            break;
                        }
                        let ce = usize::from(self.pool[ei as usize].cost);
                        if ce >= budget {
                            continue;
                        }
                        if let Some((ca, ai)) =
                            self.lookup_valid(cur, ce, budget, ctx.forbid_one_short, false)
                        {
                            return Some((
                                ca + ce,
                                format!(
                                    "({}^{})",
                                    expr_of(&self.pool, ai, false),
                                    expr_of(&self.pool, ei, false)
                                ),
                            ));
                        }
                        if let Some((cai, ai)) =
                            self.lookup_valid(cur.recip(), ce, budget, ctx.forbid_one_short, false)
                        {
                            return Some((
                                cai + ce,
                                format!(
                                    "({}^{})",
                                    expr_of(&self.pool, ai, false),
                                    expr_of(&self.pool, ei, true)
                                ),
                            ));
                        }
                    }
                }
            }
        }

        let half = self.max_k.min(budget / 2);
        for ca in 1..=half {
            let check_ai = |ai: u32| -> Option<(usize, String)> {
                let a = self.pool[ai as usize].val;
                let (sum_opt, diff_opt) = target.add_and_abs_diff_ge(a);
                if let Some((need, ge)) = diff_opt
                    && let Some((cb, bi)) =
                        self.lookup_valid(need, ca, budget, ctx.forbid_one_short, false)
                {
                    return Some((
                        ca + cb,
                        format!(
                            "({} {} {})",
                            expr_of(&self.pool, ai, false),
                            if ge { "+" } else { "-" },
                            expr_of(&self.pool, bi, false)
                        ),
                    ));
                }
                if let Some(need) = sum_opt
                    && let Some((cb, bi)) =
                        self.lookup_valid(need, ca, budget, ctx.forbid_one_short, false)
                {
                    return Some((
                        ca + cb,
                        format!(
                            "({} + {})",
                            expr_of(&self.pool, ai, true),
                            expr_of(&self.pool, bi, false)
                        ),
                    ));
                }
                if !a.is_zero() {
                    if let Some(need) = target.checked_div(a) {
                        if let Some((cb, bi)) =
                            self.lookup_valid(need, ca, budget, ctx.forbid_one_short, false)
                        {
                            return Some((
                                ca + cb,
                                format!(
                                    "({} * {})",
                                    expr_of(&self.pool, ai, false),
                                    expr_of(&self.pool, bi, false)
                                ),
                            ));
                        }
                        if !target.is_zero()
                            && let Some((cb, bi)) = self.lookup_valid(
                                need.recip(),
                                ca,
                                budget,
                                ctx.forbid_one_short,
                                false,
                            )
                        {
                            return Some((
                                ca + cb,
                                format!(
                                    "({} / {})",
                                    expr_of(&self.pool, ai, false),
                                    expr_of(&self.pool, bi, false)
                                ),
                            ));
                        }
                    }
                    if let Some(need) = target.checked_mul(a)
                        && let Some((cb, bi)) =
                            self.lookup_valid(need, ca, budget, ctx.forbid_one_short, false)
                    {
                        return Some((
                            ca + cb,
                            format!(
                                "({} / {})",
                                expr_of(&self.pool, bi, false),
                                expr_of(&self.pool, ai, false)
                            ),
                        ));
                    }
                }
                None
            };
            if ctx.allow_par && self.by_cost[ca].len() >= 1000 {
                if let Some(hit) = self.by_cost[ca]
                    .par_iter()
                    .find_map_first(|&ai| check_ai(ai))
                {
                    return Some(hit);
                }
            } else {
                for &ai in &self.by_cost[ca] {
                    if let Some(hit) = check_ai(ai) {
                        return Some(hit);
                    }
                }
            }
        }
        None
    }

    fn try_peel_x(&self, ctx: PeelCtx, cx: usize, rem: usize, xi: u32) -> Option<(usize, String)> {
        let target = ctx.target;
        let sub_ctx = SolveCtx {
            is_root: false,
            forbid_one_short: ctx.forbid_one_short,
            allow_par: ctx.child_parallel,
        };
        let x = self.pool[xi as usize].val;
        let (sum_opt, diff_opt) = target.add_and_abs_diff_ge(x);
        if let Some((y, ge)) = diff_opt
            && let Some((sub_used, sub_expr)) = self.solve_inner(y, rem, sub_ctx)
        {
            return Some((
                cx + sub_used,
                format!(
                    "({} {} {sub_expr})",
                    expr_of(&self.pool, xi, false),
                    if ge { "+" } else { "-" }
                ),
            ));
        }
        if let Some(y) = sum_opt
            && let Some((sub_used, sub_expr)) = self.solve_inner(y, rem, sub_ctx)
        {
            return Some((
                cx + sub_used,
                format!("({} + {sub_expr})", expr_of(&self.pool, xi, true)),
            ));
        }
        if !x.is_zero() {
            if let Some(y) = target.checked_div(x) {
                if let Some((sub_used, sub_expr)) = self.solve_inner(y, rem, sub_ctx) {
                    return Some((
                        cx + sub_used,
                        format!("({} * {sub_expr})", expr_of(&self.pool, xi, false)),
                    ));
                }
                if !target.is_zero()
                    && let Some((sub_used, sub_expr)) = self.solve_inner(y.recip(), rem, sub_ctx)
                {
                    return Some((
                        cx + sub_used,
                        format!("({} / {sub_expr})", expr_of(&self.pool, xi, false)),
                    ));
                }
            }
            if let Some(y) = target.checked_mul(x)
                && let Some((sub_used, sub_expr)) = self.solve_inner(y, rem, sub_ctx)
            {
                return Some((
                    cx + sub_used,
                    format!("({sub_expr} / {})", expr_of(&self.pool, xi, false)),
                ));
            }
            if let Some((gt, kt)) = ctx.base_pow {
                let (pw, pc) = target.pow(x.recip(), true, false);
                if pc >= 1
                    && let Some((sub_used, sub_expr)) = self.solve_inner(pw[0], rem, sub_ctx)
                {
                    return Some((
                        cx + sub_used,
                        format!("({sub_expr}^{})", expr_of(&self.pool, xi, false)),
                    ));
                }
                if pc >= 2
                    && let Some((sub_used, sub_expr)) = self.solve_inner(pw[1], rem, sub_ctx)
                {
                    return Some((
                        cx + sub_used,
                        format!("({sub_expr}^{})", expr_of(&self.pool, xi, true)),
                    ));
                }
                if !x.is_one() {
                    let (gx, kx) = minimal_base_power(x);
                    if gt == gx
                        && let Some((sub_used, sub_expr)) = self.solve_inner(
                            Frac::make(u128::from(kt), u128::from(kx)),
                            rem,
                            sub_ctx,
                        )
                    {
                        return Some((
                            cx + sub_used,
                            format!("({}^{sub_expr})", expr_of(&self.pool, xi, false)),
                        ));
                    }
                    if gt.num == gx.den
                        && gt.den == gx.num
                        && let Some((sub_used, sub_expr)) = self.solve_inner(
                            Frac::make(u128::from(kt), u128::from(kx)),
                            rem,
                            sub_ctx,
                        )
                    {
                        return Some((
                            cx + sub_used,
                            format!("({}^(-{sub_expr}))", expr_of(&self.pool, xi, false)),
                        ));
                    }
                }
            }
        }
        None
    }

    /// Checks whether `target` is a direct repdigit concatenation `d..d` of length `> max_k`
    /// that satisfies the current budget and parity rules.
    #[inline]
    fn match_long_concat(
        &self,
        target: Frac,
        budget: usize,
        ctx: SolveCtx,
    ) -> Option<(usize, String)> {
        if ctx.is_root || target.den != 1 || target.num == 0 || budget <= self.max_k {
            return None;
        }
        let mut tmp = target.num;
        let mut len = 0usize;
        let d128 = u128::from(self.d);
        while tmp > 0 {
            if tmp % 10 != d128 {
                return None;
            }
            tmp /= 10;
            len += 1;
        }
        if valid_used(self.d, budget, len, ctx.forbid_one_short) {
            Some((len, target.num.to_string()))
        } else {
            None
        }
    }

    fn solve(&self, target: Frac, budget: usize, is_root: bool) -> Option<(usize, String)> {
        let ctx = SolveCtx {
            is_root,
            forbid_one_short: is_root && self.d >= 2,
            allow_par: true,
        };
        let (used, expr) = self.solve_inner(target, budget, ctx)?;
        if is_root {
            let padded = pad_repdigit_expr(self.d, budget, used, expr);
            Some((budget, padded))
        } else {
            Some((used, expr))
        }
    }

    fn solve_inner(&self, target: Frac, budget: usize, ctx: SolveCtx) -> Option<(usize, String)> {
        // Direct lookup and long-concatenation checks before running `minimal_base_power`.
        if let Some((c0, idx)) =
            self.lookup_valid(target, 0, budget, ctx.forbid_one_short, ctx.is_root)
        {
            return Some((c0, expr_of(&self.pool, idx, false)));
        }
        if let Some(hit) = self.match_long_concat(target, budget, ctx) {
            return Some(hit);
        }

        let base_pow = if !target.is_zero() && !target.is_one() {
            Some(minimal_base_power(target))
        } else {
            None
        };
        if let Some(hit) = self.check_2way(target, budget, ctx, base_pow) {
            return Some(hit);
        }
        if budget <= self.max_k + 1 {
            return None;
        }
        let lim = (budget - self.max_k - 1).min(self.max_k);
        for cx in 1..=lim {
            let rem = budget - cx;
            if ctx.allow_par && self.by_cost[cx].len() >= 2 {
                let pctx = PeelCtx {
                    target,
                    base_pow,
                    forbid_one_short: ctx.forbid_one_short,
                    child_parallel: false,
                };
                if let Some(hit) = self.by_cost[cx]
                    .par_iter()
                    .find_map_first(|&xi| self.try_peel_x(pctx, cx, rem, xi))
                {
                    return Some(hit);
                }
            } else {
                let pctx = PeelCtx {
                    target,
                    base_pow,
                    forbid_one_short: ctx.forbid_one_short,
                    child_parallel: ctx.allow_par,
                };
                for &xi in &self.by_cost[cx] {
                    if let Some(hit) = self.try_peel_x(pctx, cx, rem, xi) {
                        return Some(hit);
                    }
                }
            }
        }
        None
    }
}

fn run_digit(d: u8, max_k: usize, max_n: usize, io_mtx: &Mutex<()>) {
    let mut mk = max_k;
    if d == 1 && mk < 10 {
        mk = 10;
    }
    if (d == 4 || d == 6) && mk < 9 {
        mk = 9;
    }
    let mut solver = RepdigitSolver::new(d, mk);
    solver.build(io_mtx);

    let mut targets = Vec::new();
    let rec = RECORD[usize::from(d)];
    for n in 1..=rec.min(max_n) {
        targets.push(n);
    }
    if d == 3 && 10 <= max_n {
        targets.push(10);
    }

    for n in targets {
        let Some(rep_val) = make_repdigit(d, n) else {
            continue;
        };
        let r = Frac::from_u128(rep_val);
        let hit = solver.solve(r, n, true);
        let is_rec = n == rec;
        let exhaustive = n <= 2 * mk;
        if let Ok(_lk) = io_mtx.lock() {
            if let Some((used, expr)) = hit {
                let tag = if is_rec {
                    "  [RECORD RECOVERED] "
                } else {
                    "  [HIT] "
                };
                println!("{tag}R({d},{n}) = {} [used={used}/{n}]: {expr}", r.num);
            } else {
                let tag = if !exhaustive {
                    "  [NOT FOUND (exceeds 2*maxk)] "
                } else if is_rec {
                    "  [RECORD NOT FOUND] "
                } else {
                    "  [IMPOSSIBLE (u128-rat)] "
                };
                println!("{tag}R({d},{n}) = {}", r.num);
            }
        }
    }
}

fn main() {
    let args = cli_args();
    let mut only_d = 0u8;
    let mut max_k = 8usize;
    let mut max_n = 15usize;
    let mut nthreads = default_threads();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--d" if i + 1 < args.len() => {
                i += 1;
                let v = parse_positive_usize(a, &args[i]);
                if v > 9 {
                    eprintln!("--d expects a digit in 1..9");
                    process::exit(1);
                }
                only_d = u8::try_from(v).unwrap_or(0);
            }
            "--maxk" if i + 1 < args.len() => {
                i += 1;
                max_k = parse_positive_usize(a, &args[i]);
            }
            "--maxn" if i + 1 < args.len() => {
                i += 1;
                max_n = parse_positive_usize(a, &args[i]);
            }
            "--threads" if i + 1 < args.len() => {
                i += 1;
                nthreads = parse_positive_usize(a, &args[i]);
            }
            "--help" | "-h" => {
                println!("Usage: repdigits [--d 1..9] [--maxk K] [--maxn N] [--threads T]");
                return;
            }
            _ => {
                eprintln!("Unknown option or missing value: {a}");
                process::exit(1);
            }
        }
        i += 1;
    }

    let max_allowed = if (1..=3).contains(&only_d) { 39 } else { 38 };
    if max_k > max_allowed {
        eprintln!("The requested concatenations exceed 128 bits");
        process::exit(1);
    }

    configure_rayon(nthreads);
    let io_mtx = Mutex::new(());
    if only_d != 0 {
        run_digit(only_d, max_k, max_n, &io_mtx);
    } else {
        let digits = [1u8, 4, 6, 9, 8, 7, 5, 3, 2];
        digits
            .into_par_iter()
            .for_each(|d| run_digit(d, max_k, max_n, &io_mtx));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repdigit_padding_uses_exact_digit_count() {
        let count_digits = |s: &str, d: char| s.chars().filter(|&c| c == d).count();

        let p1 = pad_repdigit_expr(1, 11, 10, String::from("(1111111111)"));
        assert_eq!(count_digits(&p1, '1'), 11);

        let p7 = pad_repdigit_expr(7, 14, 12, String::from("(777777777777)"));
        assert_eq!(count_digits(&p7, '7'), 14);

        let p7_odd = pad_repdigit_expr(7, 15, 12, String::from("(777777777777)"));
        assert_eq!(count_digits(&p7_odd, '7'), 15);

        assert!(valid_used(1, 11, 10, true));
        assert!(valid_used(7, 14, 12, true));
        assert!(!valid_used(7, 14, 13, true));
        assert!(valid_used(7, 14, 14, true));
    }

    #[test]
    fn exact_cost_retention_and_long_concat_peeling() {
        let io_mtx = Mutex::new(());
        // Counterexample 1: digit 3, target 30, budget 4 -> 3 + (3 * 3 * 3) requires retaining
        // 27 at cost 3 (c_min + 1) alongside 3^3 at cost 2.
        let mut s3 = RepdigitSolver::new(3, 3);
        s3.build(&io_mtx);
        let hit30 = s3.solve(Frac::from_u64(30), 4, true);
        assert!(hit30.is_some(), "expected exact 4-digit solution for 30");
        let (used30, expr30) = hit30.unwrap();
        assert_eq!(used30, 4);
        assert_eq!(expr30.chars().filter(|&c| c == '3').count(), 4);

        // Counterexample 2: digit 9, K = 2, target 1008, budget 4 -> 9 + 999 requires
        // recognizing non-root long concatenation `999` (length 3 > K).
        let mut s9 = RepdigitSolver::new(9, 2);
        s9.build(&io_mtx);
        let hit1008 = s9.solve(Frac::from_u64(1008), 4, true);
        assert!(hit1008.is_some(), "expected 9 + 999 for 1008 with K=2");
        let (used1008, expr1008) = hit1008.unwrap();
        assert_eq!(used1008, 4);
        assert_eq!(expr1008.chars().filter(|&c| c == '9').count(), 4);
    }
}
