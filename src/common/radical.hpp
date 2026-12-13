#pragma once

#include "frac.hpp"

#include <algorithm>
#include <cstdint>
#include <vector>

namespace fn {

inline constexpr u64 SMALL_PRIMES[] = {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199
};

inline u64 mulmod64(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

inline u64 powmod64(u64 a, u64 d, u64 m) {
    u64 r = 1;
    while (d > 0) {
        if (d & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        d >>= 1;
    }
    return r;
}

inline bool is_prime64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1, s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (u64 r = 1; r < s; ++r) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

inline u64 pollard_rho64(u64 n) {
    if ((n & 1) == 0) return 2;
    for (u64 c = 1; ; ++c) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v) {
            return static_cast<u64>((static_cast<u128>(v) * v + c) % n);
        };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            d = gcd64(x > y ? x - y : y - x, n);
        }
        if (d != n) return d;
    }
}

inline void factor64_rec(u64 n, std::vector<u64>& out) {
    if (n <= 1) return;
    if (is_prime64(n)) { out.push_back(n); return; }
    u64 d = pollard_rho64(n);
    factor64_rec(d, out);
    factor64_rec(n / d, out);
}

// Signed reduced rational exponent n/d (d > 0, |n|, d <= INT128_MAX).
inline constexpr u128 I128_MAX_U = (~u128(0)) >> 1;
inline constexpr i128 I128_MIN_V = static_cast<i128>(u128(1) << 127);

struct SFrac {
    i128 n;
    u128 d;
    bool operator==(const SFrac& o) const { return n == o.n && d == o.d; }
    bool operator<(const SFrac& o) const { return n != o.n ? n < o.n : d < o.d; }
};

inline SFrac make_sfrac(i128 n, u128 d) {
    if (n == 0) return {0, 1};
    u128 an = (n < 0) ? static_cast<u128>(-n) : static_cast<u128>(n);
    u128 g = gcd128(an, d);
    return {n / static_cast<i128>(g), d / g};
}

inline bool sfrac_add(const SFrac& a, const SFrac& b, SFrac& out) {
    u128 g = gcd128(a.d, b.d), da = a.d / g, db = b.d / g, den;
    if (mul_ov(da, b.d, den) || den > I128_MAX_U) return false;
    if (da > I128_MAX_U || db > I128_MAX_U) return false;
    i128 t1, t2, num;
    if (__builtin_mul_overflow(a.n, static_cast<i128>(db), &t1) ||
        __builtin_mul_overflow(b.n, static_cast<i128>(da), &t2) ||
        __builtin_add_overflow(t1, t2, &num) ||
        num == I128_MIN_V) {
        return false;
    }
    out = make_sfrac(num, den);
    return true;
}

inline bool sfrac_mul(const SFrac& a, const SFrac& b, SFrac& out) {
    if (a.n == 0 || b.n == 0) { out = {0, 1}; return true; }
    if (a.n == I128_MIN_V || b.n == I128_MIN_V) return false;
    u128 an = a.n < 0 ? static_cast<u128>(-a.n) : static_cast<u128>(a.n);
    u128 bn = b.n < 0 ? static_cast<u128>(-b.n) : static_cast<u128>(b.n);
    bool neg = (a.n < 0) ^ (b.n < 0);
    u128 g1 = gcd128(an, b.d), g2 = gcd128(bn, a.d), num, den;
    if (mul_ov(an / g1, bn / g2, num) || mul_ov(a.d / g2, b.d / g1, den)) return false;
    if (num > I128_MAX_U || den > I128_MAX_U) return false;
    out = {neg ? -static_cast<i128>(num) : static_cast<i128>(num), den};
    return true;
}

// Positive multiplicative radical: prod_i p_i^{e_i} with sorted distinct primes p_i and e_i in Q \ {0}.
struct Factor {
    u128 p;
    SFrac e;
    bool operator==(const Factor& o) const { return p == o.p && e == o.e; }
    bool operator<(const Factor& o) const { return p != o.p ? p < o.p : e < o.e; }
};

struct Radical {
    std::vector<Factor> f;
    bool operator==(const Radical& o) const { return f == o.f; }
    bool operator<(const Radical& o) const { return f < o.f; }
};

inline void factor_u128_into(u128 x, int sign, std::vector<Factor>& out) {
    if (x <= 1) return;
    for (u64 p : SMALL_PRIMES) {
        if (static_cast<u128>(p) * p > x) break;
        if (x % p == 0) {
            i64 cnt = 0;
            while (x % p == 0) { x /= p; cnt++; }
            out.push_back({p, {sign * cnt, 1}});
        }
    }
    if (x <= 1) return;
    if (x <= UINT64_MAX) {
        std::vector<u64> ps;
        factor64_rec(static_cast<u64>(x), ps);
        std::sort(ps.begin(), ps.end());
        for (size_t i = 0; i < ps.size(); ) {
            size_t j = i;
            while (j < ps.size() && ps[j] == ps[i]) j++;
            out.push_back({ps[i], {sign * static_cast<i64>(j - i), 1}});
            i = j;
        }
    } else {
        i64 mult = 1;
        for (u64 k = 2; k <= 127; ) {
            u128 r;
            if (exact_kth_root(x, k, r)) { x = r; mult *= static_cast<i64>(k); }
            else k++;
        }
        if (x <= UINT64_MAX) {
            std::vector<u64> ps;
            factor64_rec(static_cast<u64>(x), ps);
            std::sort(ps.begin(), ps.end());
            for (size_t i = 0; i < ps.size(); ) {
                size_t j = i;
                while (j < ps.size() && ps[j] == ps[i]) j++;
                out.push_back({ps[i], {sign * mult * static_cast<i64>(j - i), 1}});
                i = j;
            }
        } else {
            out.push_back({x, {sign * mult, 1}});
        }
    }
}

inline Radical rad_from_frac(const Frac& q) {
    Radical R;
    factor_u128_into(q.num, +1, R.f);
    factor_u128_into(q.den, -1, R.f);
    std::sort(R.f.begin(), R.f.end());
    std::vector<Factor> m;
    for (const auto& fac : R.f) {
        if (!m.empty() && m.back().p == fac.p) {
            SFrac s;
            if (sfrac_add(m.back().e, fac.e, s)) {
                if (s.n == 0) m.pop_back();
                else m.back().e = s;
            }
        } else {
            m.push_back(fac);
        }
    }
    R.f = std::move(m);
    return R;
}

inline bool rad_mul_div(const Radical& a, const Radical& b, bool is_div, Radical& out) {
    out.f.clear();
    size_t i = 0, j = 0;
    while (i < a.f.size() && j < b.f.size()) {
        if (a.f[i].p < b.f[j].p) {
            out.f.push_back(a.f[i++]);
        } else if (b.f[j].p < a.f[i].p) {
            Factor fac = b.f[j++];
            if (is_div) fac.e.n = -fac.e.n;
            out.f.push_back(fac);
        } else {
            SFrac be = b.f[j].e;
            if (is_div) be.n = -be.n;
            SFrac s;
            if (!sfrac_add(a.f[i].e, be, s)) return false;
            if (s.n != 0) out.f.push_back({a.f[i].p, s});
            i++;
            j++;
        }
    }
    while (i < a.f.size()) out.f.push_back(a.f[i++]);
    while (j < b.f.size()) {
        Factor fac = b.f[j++];
        if (is_div) fac.e.n = -fac.e.n;
        out.f.push_back(fac);
    }
    return true;
}

inline bool rad_pow_frac(const Radical& a, const Frac& b, bool neg_exp, Radical& out) {
    if (b.num == 0) { out.f.clear(); return true; }
    if (b.num > I128_MAX_U || b.den > I128_MAX_U) return false;
    SFrac sb = {neg_exp ? -static_cast<i128>(b.num) : static_cast<i128>(b.num), b.den};
    out.f.clear();
    out.f.reserve(a.f.size());
    for (const auto& fac : a.f) {
        SFrac ne;
        if (!sfrac_mul(fac.e, sb, ne)) return false;
        if (ne.n != 0) out.f.push_back({fac.p, ne});
    }
    return true;
}

inline bool rad_to_frac(const Radical& r, Frac& out) {
    u128 num = 1, den = 1;
    for (const auto& fac : r.f) {
        if (fac.e.d != 1) return false;
        u128 ae = fac.e.n < 0 ? static_cast<u128>(-fac.e.n) : static_cast<u128>(fac.e.n);
        u128 pw;
        if (!pow_u128(fac.p, ae, pw)) return false;
        if (fac.e.n > 0) {
            if (mul_ov(num, pw, num)) return false;
        } else {
            if (mul_ov(den, pw, den)) return false;
        }
    }
    out = make_frac(num, den);
    return true;
}

}  // namespace fn
