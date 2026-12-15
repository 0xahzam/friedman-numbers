use std::array::from_fn;
use std::fs::File;
use std::io::Write;
use std::process;
use std::sync::Mutex;

use rayon::prelude::*;

use friedman_numbers::frac::{Frac, FracMap, minimal_base_power};
use friedman_numbers::{
    cli_args, combine_unordered, configure_rayon, default_threads, idx32, parse_positive_usize,
    render_binary,
};

const MAXK: usize = 5;

#[derive(Clone, Copy)]
struct Node {
    val: Frac,
    la: u8,
    lb: u8,
    li: u32,
    ra: u8,
    rb: u8,
    ri: u32,
    op: u8,
}

struct PairSolver {
    a: u8,
    b: u8,
    v: [[Vec<Node>; MAXK + 1]; MAXK + 1],
    m: [[FracMap<u32>; MAXK + 1]; MAXK + 1],
}

impl PairSolver {
    fn new(a: u8, b: u8) -> Self {
        Self {
            a,
            b,
            v: from_fn(|_| from_fn(|_| Vec::new())),
            m: from_fn(|_| from_fn(|_| FracMap::default())),
        }
    }

    fn expr_of(&self, ca: usize, cb: usize, idx: u32, neg: bool) -> String {
        let nd = self.v[ca][cb][idx as usize];
        if nd.op == b'0' {
            let s = nd.val.num.to_string();
            return if neg { format!("-{s}") } else { s };
        }
        render_binary(
            nd.op,
            neg,
            |negative| self.expr_of(usize::from(nd.la), usize::from(nd.lb), nd.li, negative),
            |negative| self.expr_of(usize::from(nd.ra), usize::from(nd.rb), nd.ri, negative),
        )
    }

    fn add_concats(&self, ca: usize, cb: usize, cur: u64, out: &mut Vec<u64>) {
        if ca == 0 && cb == 0 {
            out.push(cur);
            return;
        }
        if ca > 0 && !(cur == 0 && self.a == 0 && ca + cb > 1) {
            self.add_concats(ca - 1, cb, cur * 10 + u64::from(self.a), out);
        }
        if cb > 0 {
            self.add_concats(ca, cb - 1, cur * 10 + u64::from(self.b), out);
        }
    }

    fn build(&mut self) {
        let mut concats = Vec::new();
        for s in 1..=MAXK {
            for ca in 0..=s {
                let cb = s - ca;
                let mut vec = Vec::new();
                let mut mp = FracMap::default();

                concats.clear();
                self.add_concats(ca, cb, 0, &mut concats);
                for &c in &concats {
                    let f = Frac::from_u64(c);
                    let idx = idx32(vec.len());
                    if mp.try_insert(f, idx) {
                        vec.push(Node {
                            val: f,
                            la: 0,
                            lb: 0,
                            li: 0,
                            ra: 0,
                            rb: 0,
                            ri: 0,
                            op: b'0',
                        });
                    }
                }

                for la in 0..=ca {
                    for lb in 0..=cb {
                        let ls = la + lb;
                        if ls == 0 || ls == s {
                            continue;
                        }
                        let ra = ca - la;
                        let rb = cb - lb;
                        let strictly_less = la < ra || (la == ra && lb < rb);
                        let same_side = la == ra && lb == rb;
                        let lvec = &self.v[la][lb];
                        let rvec = &self.v[ra][rb];
                        let la_u8 = u8::try_from(la).unwrap_or(0);
                        let lb_u8 = u8::try_from(lb).unwrap_or(0);
                        let ra_u8 = u8::try_from(ra).unwrap_or(0);
                        let rb_u8 = u8::try_from(rb).unwrap_or(0);

                        for (li, lnode) in lvec.iter().enumerate() {
                            let li_u32 = idx32(li);
                            let fv = lnode.val;
                            for (ri, rnode) in rvec.iter().enumerate() {
                                let ri_u32 = idx32(ri);
                                let gv = rnode.val;
                                let sym = strictly_less || (same_side && li <= ri);
                                combine_unordered(fv, gv, sym, |value, op| {
                                    let idx = idx32(vec.len());
                                    if mp.try_insert(value, idx) {
                                        vec.push(Node {
                                            val: value,
                                            la: la_u8,
                                            lb: lb_u8,
                                            li: li_u32,
                                            ra: ra_u8,
                                            rb: rb_u8,
                                            ri: ri_u32,
                                            op,
                                        });
                                    }
                                });
                            }
                        }
                    }
                }

                self.v[ca][cb] = vec;
                self.m[ca][cb] = mp;
            }
        }
    }

    fn check_pow_dir(
        &self,
        pa: usize,
        pb: usize,
        qa: usize,
        qb: usize,
        target: Frac,
        base_pow: Option<(Frac, u64)>,
    ) -> Option<String> {
        let mp = &self.m[pa][pb];
        let mq = &self.m[qa][qb];
        if target.is_zero() {
            if let Some(p0) = mp.get(Frac::ZERO) {
                for (qi, qnode) in self.v[qa][qb].iter().enumerate() {
                    if !qnode.val.is_zero() {
                        return Some(format!(
                            "({}^{})",
                            self.expr_of(pa, pb, p0, false),
                            self.expr_of(qa, qb, idx32(qi), false)
                        ));
                    }
                }
            }
            return None;
        }
        if target.is_one() {
            if let Some(p1) = mp.get(Frac::ONE)
                && !self.v[qa][qb].is_empty()
            {
                return Some(format!(
                    "({}^{})",
                    self.expr_of(pa, pb, p1, false),
                    self.expr_of(qa, qb, 0, false)
                ));
            }
            if let Some(q0) = mq.get(Frac::ZERO) {
                for (pi, pnode) in self.v[pa][pb].iter().enumerate() {
                    if !pnode.val.is_zero() {
                        return Some(format!(
                            "({}^{})",
                            self.expr_of(pa, pb, idx32(pi), false),
                            self.expr_of(qa, qb, q0, false)
                        ));
                    }
                }
            }
            return None;
        }
        let (base, k) = base_pow.unwrap_or_else(|| minimal_base_power(target));
        let mut cur = Frac::ONE;
        for u in 1u64..=127 {
            let Some(next) = cur.checked_mul(base) else {
                break;
            };
            cur = next;
            if let Some(qi) = mq.get(Frac::make(u128::from(k), u128::from(u))) {
                if let Some(pi) = mp.get(cur) {
                    return Some(format!(
                        "({}^{})",
                        self.expr_of(pa, pb, pi, false),
                        self.expr_of(qa, qb, qi, false)
                    ));
                }
                if let Some(pi) = mp.get(cur.recip()) {
                    return Some(format!(
                        "({}^{})",
                        self.expr_of(pa, pb, pi, false),
                        self.expr_of(qa, qb, qi, true)
                    ));
                }
            }
        }
        None
    }

    fn check_split(
        &self,
        la: usize,
        lb: usize,
        ra: usize,
        rb: usize,
        target: Frac,
        base_pow: Option<(Frac, u64)>,
    ) -> Option<String> {
        let lvec = &self.v[la][lb];
        let rvec = &self.v[ra][rb];
        if lvec.len() > rvec.len() {
            return self.check_split(ra, rb, la, lb, target, base_pow);
        }
        let mr = &self.m[ra][rb];

        for (li, lnode) in lvec.iter().enumerate() {
            let li_u = idx32(li);
            let a = lnode.val;
            let (sum_opt, diff_opt) = target.add_and_abs_diff_ge(a);
            if let Some((need, ge)) = diff_opt
                && let Some(ri) = mr.get(need)
            {
                return Some(format!(
                    "({} {} {})",
                    self.expr_of(la, lb, li_u, false),
                    if ge { "+" } else { "-" },
                    self.expr_of(ra, rb, ri, false)
                ));
            }
            if let Some(need) = sum_opt
                && let Some(ri) = mr.get(need)
            {
                return Some(format!(
                    "({} + {})",
                    self.expr_of(la, lb, li_u, true),
                    self.expr_of(ra, rb, ri, false)
                ));
            }
            if a.is_zero() {
                if target.is_zero() && !rvec.is_empty() {
                    return Some(format!(
                        "({} * {})",
                        self.expr_of(la, lb, li_u, false),
                        self.expr_of(ra, rb, 0, false)
                    ));
                }
            } else {
                if let Some(need) = target.checked_div(a) {
                    if let Some(ri) = mr.get(need) {
                        return Some(format!(
                            "({} * {})",
                            self.expr_of(la, lb, li_u, false),
                            self.expr_of(ra, rb, ri, false)
                        ));
                    }
                    if !target.is_zero()
                        && let Some(ri) = mr.get(need.recip())
                    {
                        return Some(format!(
                            "({} / {})",
                            self.expr_of(la, lb, li_u, false),
                            self.expr_of(ra, rb, ri, false)
                        ));
                    }
                }
                if let Some(need) = target.checked_mul(a)
                    && let Some(ri) = mr.get(need)
                {
                    return Some(format!(
                        "({} / {})",
                        self.expr_of(ra, rb, ri, false),
                        self.expr_of(la, lb, li_u, false)
                    ));
                }
            }
        }

        if let Some(e) = self.check_pow_dir(la, lb, ra, rb, target, base_pow) {
            return Some(e);
        }
        if !(la == ra && lb == rb)
            && let Some(e) = self.check_pow_dir(ra, rb, la, lb, target, base_pow)
        {
            return Some(e);
        }
        None
    }

    fn solve(&self, ca: usize, cb: usize, target: Frac, is_root: bool) -> Option<String> {
        let s = ca + cb;
        if !is_root
            && target.den == 1
            && let Ok(v) = u64::try_from(target.num)
        {
            let mut tmp = v;
            let mut na = 0usize;
            let mut nb = 0usize;
            while tmp > 0 {
                let dg = u8::try_from(tmp % 10).unwrap_or(10);
                if dg == self.a {
                    na += 1;
                } else if dg == self.b {
                    nb += 1;
                } else {
                    break;
                }
                tmp /= 10;
            }
            if tmp == 0 && na == ca && nb == cb {
                return Some(v.to_string());
            }
        }

        let base_pow = if !target.is_zero() && !target.is_one() {
            Some(minimal_base_power(target))
        } else {
            None
        };

        for la in 0..=ca {
            for lb in 0..=cb {
                let ls = la + lb;
                let ra = ca - la;
                let rb = cb - lb;
                let rs = ra + rb;
                if ls == 0 || rs == 0 || ls > MAXK || rs > MAXK {
                    continue;
                }
                if la > ra || (la == ra && lb > rb) {
                    continue;
                }
                if let Some(expr) = self.check_split(la, lb, ra, rb, target, base_pow) {
                    return Some(expr);
                }
            }
        }

        if s <= MAXK + 1 {
            return None;
        }
        let max_peel = s - MAXK - 1;

        for xa in 0..=ca {
            for xb in 0..=cb {
                let xs = xa + xb;
                if xs < 1 || xs > max_peel {
                    continue;
                }
                let ya = ca - xa;
                let yb = cb - xb;
                let xvec = &self.v[xa][xb];
                for (xi, xnode) in xvec.iter().enumerate() {
                    let xi_u = idx32(xi);
                    let x = xnode.val;
                    let (sum_opt, diff_opt) = target.add_and_abs_diff_ge(x);
                    if let Some((y, ge)) = diff_opt
                        && let Some(sub) = self.solve(ya, yb, y, false)
                    {
                        return Some(format!(
                            "({} {} {sub})",
                            self.expr_of(xa, xb, xi_u, false),
                            if ge { "+" } else { "-" }
                        ));
                    }
                    if let Some(y) = sum_opt
                        && let Some(sub) = self.solve(ya, yb, y, false)
                    {
                        return Some(format!("({} + {sub})", self.expr_of(xa, xb, xi_u, true)));
                    }
                    if !x.is_zero() {
                        if let Some(y) = target.checked_div(x) {
                            if let Some(sub) = self.solve(ya, yb, y, false) {
                                return Some(format!(
                                    "({} * {sub})",
                                    self.expr_of(xa, xb, xi_u, false)
                                ));
                            }
                            if !target.is_zero()
                                && let Some(sub) = self.solve(ya, yb, y.recip(), false)
                            {
                                return Some(format!(
                                    "({} / {sub})",
                                    self.expr_of(xa, xb, xi_u, false)
                                ));
                            }
                        }
                        if let Some(y) = target.checked_mul(x)
                            && let Some(sub) = self.solve(ya, yb, y, false)
                        {
                            return Some(format!(
                                "({sub} / {})",
                                self.expr_of(xa, xb, xi_u, false)
                            ));
                        }
                        if let Some((gt, kt)) = base_pow {
                            let (pw, pc) = target.pow(x.recip(), true, false);
                            if pc >= 1
                                && let Some(sub) = self.solve(ya, yb, pw[0], false)
                            {
                                return Some(format!(
                                    "({sub}^{})",
                                    self.expr_of(xa, xb, xi_u, false)
                                ));
                            }
                            if pc >= 2
                                && let Some(sub) = self.solve(ya, yb, pw[1], false)
                            {
                                return Some(format!(
                                    "({sub}^{})",
                                    self.expr_of(xa, xb, xi_u, true)
                                ));
                            }
                            if !x.is_one() {
                                let (gx, kx) = minimal_base_power(x);
                                if gt == gx
                                    && let Some(sub) = self.solve(
                                        ya,
                                        yb,
                                        Frac::make(u128::from(kt), u128::from(kx)),
                                        false,
                                    )
                                {
                                    return Some(format!(
                                        "({}^{sub})",
                                        self.expr_of(xa, xb, xi_u, false)
                                    ));
                                }
                                if gt.num == gx.den
                                    && gt.den == gx.num
                                    && let Some(sub) = self.solve(
                                        ya,
                                        yb,
                                        Frac::make(u128::from(kt), u128::from(kx)),
                                        false,
                                    )
                                {
                                    return Some(format!(
                                        "({}^(-{sub}))",
                                        self.expr_of(xa, xb, xi_u, false)
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    }
}

fn main() {
    let args = cli_args();
    let mut do7 = true;
    let mut do8 = true;
    let mut nthreads = default_threads();
    let mut out_file = String::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--digits" if i + 1 < args.len() => {
                i += 1;
                match args[i].as_str() {
                    "7" => {
                        do7 = true;
                        do8 = false;
                    }
                    "8" => {
                        do7 = false;
                        do8 = true;
                    }
                    "both" => {
                        do7 = true;
                        do8 = true;
                    }
                    _ => {
                        eprintln!("--digits expects 7, 8 or both");
                        process::exit(1);
                    }
                }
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
                println!("Usage: two_digit [--digits 7|8|both] [--threads N] [--out FILE]");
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

    let mut pairs = Vec::with_capacity(45);
    for a in (0u8..=9).rev() {
        for b in (a + 1..=9).rev() {
            pairs.push((a, b));
        }
    }

    let mut lengths = Vec::new();
    if do7 {
        lengths.push(7usize);
    }
    if do8 {
        lengths.push(8usize);
    }

    let io_mtx = Mutex::new(());
    let all_res: Vec<_> = pairs
        .into_par_iter()
        .map(|(a, b)| {
            let mut ps = PairSolver::new(a, b);
            ps.build();

            let mut jobs = Vec::new();
            for &len in &lengths {
                for ca in 1..len {
                    let cb = len - ca;
                    let mut nums = Vec::new();
                    ps.add_concats(ca, cb, 0, &mut nums);
                    for n in nums {
                        jobs.push((len, ca, cb, n));
                    }
                }
            }

            let hits: Vec<(usize, u64, String)> = jobs
                .into_par_iter()
                .filter_map(|(len, ca, cb, n)| {
                    ps.solve(ca, cb, Frac::from_u64(n), true).map(|expr| {
                        if let Ok(_lk) = io_mtx.lock() {
                            println!("FOUND ({len}-digit, {{{a},{b}}}): {n} = {expr}");
                        }
                        (len, n, expr)
                    })
                })
                .collect();

            let mut r7 = Vec::new();
            let mut r8 = Vec::new();
            for (len, n, expr) in hits {
                if len == 7 {
                    r7.push((n, expr));
                } else {
                    r8.push((n, expr));
                }
            }
            (r7, r8)
        })
        .collect();

    let mut results7 = Vec::new();
    let mut results8 = Vec::new();
    for (r7, r8) in all_res {
        results7.extend(r7);
        results8.extend(r8);
    }
    results7.sort_unstable();
    results8.sort_unstable();

    println!("\n=== 2-different-digit summary ===");
    if do7 {
        println!("7-digit count: {}", results7.len());
        for (n, e) in &results7 {
            println!("  {n} = {e}");
        }
    }
    if do8 {
        println!("8-digit count: {}", results8.len());
        for (n, e) in &results8 {
            println!("  {n} = {e}");
        }
    }
    if !out_file.is_empty() {
        let mut f = match File::create(&out_file) {
            Ok(f) => f,
            Err(err) => {
                eprintln!("Cannot open {out_file}: {err}");
                process::exit(1);
            }
        };
        for (n, e) in results7.iter().chain(results8.iter()) {
            if let Err(err) = writeln!(f, "{n} = {e}") {
                eprintln!("Write error on {out_file}: {err}");
                process::exit(1);
            }
        }
    }
}
