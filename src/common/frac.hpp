#pragma once

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <string>
#include <thread>
#include <vector>

namespace fn {

using u128 = unsigned __int128;
using i128 = __int128;
using u64 = uint64_t;
using i64 = int64_t;

inline int default_threads() {
    unsigned t = std::thread::hardware_concurrency();
    return t > 0 ? static_cast<int>(t) : 8;
}

inline u128 gcd128(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

inline u64 gcd64(u64 a, u64 b) {
    while (b != 0) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

inline bool mul_ov(u128 a, u128 b, u128& out) { return __builtin_mul_overflow(a, b, &out); }
inline bool add_ov(u128 a, u128 b, u128& out) { return __builtin_add_overflow(a, b, &out); }

// Unsigned reduced rational p/q >= 0 with gcd(p, q) = 1 and p, q < 2^128.
struct Frac {
    u128 num, den;
    bool operator<(const Frac& o) const { return num != o.num ? num < o.num : den < o.den; }
    bool operator==(const Frac& o) const { return num == o.num && den == o.den; }
};

struct FracHash {
    size_t operator()(const Frac& f) const noexcept {
        u64 h1 = static_cast<u64>(f.num) ^ (static_cast<u64>(f.num >> 64) * 0x9e3779b97f4a7c15ULL);
        u64 h2 = static_cast<u64>(f.den) ^ (static_cast<u64>(f.den >> 64) * 0xbf58476d1ce4e5b9ULL);
        return static_cast<size_t>(h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2)));
    }
};

inline Frac make_frac(u128 n, u128 d) {
    if (n == 0) return {0, 1};
    u128 g = gcd128(n, d);
    return {n / g, d / g};
}

inline bool frac_add(const Frac& a, const Frac& b, Frac& out) {
    if (a.num == 0) { out = b; return true; }
    if (b.num == 0) { out = a; return true; }
    u128 g = gcd128(a.den, b.den), da = a.den / g, db = b.den / g, t1, t2, num, den;
    if (mul_ov(a.num, db, t1) || mul_ov(b.num, da, t2) || add_ov(t1, t2, num) || mul_ov(da, b.den, den))
        return false;
    out = make_frac(num, den);
    return true;
}

inline bool frac_abs_diff(const Frac& a, const Frac& b, Frac& out, bool& a_ge_b) {
    if (a.num == 0) { out = b; a_ge_b = false; return true; }
    if (b.num == 0) { out = a; a_ge_b = true; return true; }
    u128 g = gcd128(a.den, b.den), da = a.den / g, db = b.den / g, t1, t2, den;
    if (mul_ov(a.num, db, t1) || mul_ov(b.num, da, t2) || mul_ov(da, b.den, den))
        return false;
    a_ge_b = (t1 >= t2);
    out = make_frac(a_ge_b ? (t1 - t2) : (t2 - t1), den);
    return true;
}

inline bool frac_abs_diff(const Frac& a, const Frac& b, Frac& out) {
    bool dummy = false;
    return frac_abs_diff(a, b, out, dummy);
}

inline bool frac_mul(const Frac& a, const Frac& b, Frac& out) {
    if (a.num == 0 || b.num == 0) { out = {0, 1}; return true; }
    u128 g1 = gcd128(a.num, b.den), g2 = gcd128(b.num, a.den), num, den;
    if (mul_ov(a.num / g1, b.num / g2, num) || mul_ov(a.den / g2, b.den / g1, den))
        return false;
    out = {num, den};
    return true;
}

inline bool frac_div(const Frac& a, const Frac& b, Frac& out) {
    if (b.num == 0) return false;
    if (a.num == 0) { out = {0, 1}; return true; }
    u128 g1 = gcd128(a.num, b.num), g2 = gcd128(a.den, b.den), num, den;
    if (mul_ov(a.num / g1, b.den / g2, num) || mul_ov(a.den / g2, b.num / g1, den))
        return false;
    out = {num, den};
    return true;
}

inline bool pow_u128(u128 base, u128 exp, u128& out) {
    if (exp == 0) { out = 1; return true; }
    if (base == 0) { out = 0; return true; }
    if (base == 1) { out = 1; return true; }
    if (exp >= 128) return false;
    u128 res = 1, cur = base;
    u64 e = static_cast<u64>(exp);
    while (e > 0) {
        if (e & 1) { if (mul_ov(res, cur, res)) return false; }
        e >>= 1;
        if (e > 0) { if (mul_ov(cur, cur, cur)) return false; }
    }
    out = res;
    return true;
}

inline bool exact_kth_root(u128 x, u128 k, u128& root) {
    if (x == 0) { root = 0; return true; }
    if (x == 1) { root = 1; return true; }
    if (k == 1) { root = x; return true; }
    if (k >= 128) return false;
    long double approx = std::pow(static_cast<long double>(x), 1.0L / static_cast<long double>(k));
    u128 r = (approx >= 1.0L) ? static_cast<u128>(approx) : 1, p;
    while (r > 1 && (!pow_u128(r, k, p) || p > x)) r--;
    while (true) {
        if (!pow_u128(r, k, p)) return false;
        if (p == x) { root = r; return true; }
        if (p > x) return false;
        r++;
    }
}

// Compute a^(+b) and a^(-b) in exact 128-bit rationals (returning 0, 1, or 2 values).
inline int frac_pow(const Frac& a, const Frac& b, Frac out[2],
                    bool allow_frac_exp = true, bool allow_00 = false) {
    if (!allow_frac_exp && b.den > 1) return 0;
    if (a.num == 0) {
        if (b.num > 0) { out[0] = {0, 1}; return 1; }
        if (b.num == 0 && allow_00) { out[0] = {1, 1}; return 1; }
        return 0;
    }
    if (b.num == 0) { out[0] = {1, 1}; return 1; }
    if (a.num == 1 && a.den == 1) { out[0] = {1, 1}; return 1; }
    u128 bn = a.num, bd = a.den;
    if (b.den > 1) {
        u128 rn, rd;
        if (!exact_kth_root(bn, b.den, rn) || !exact_kth_root(bd, b.den, rd)) return 0;
        bn = rn;
        bd = rd;
    }
    u128 pn, pd;
    if (!pow_u128(bn, b.num, pn) || !pow_u128(bd, b.num, pd)) return 0;
    out[0] = {pn, pd};
    out[1] = {pd, pn};
    return 2;
}

// Find maximal k >= 1 and base G such that f == G^k (for f > 0, f != 1).
inline void minimal_base_power(const Frac& f, Frac& G, u64& k_out) {
    u128 n = f.num, d = f.den;
    u64 k = 1;
    static constexpr u64 PRIMES[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127
    };
    for (u64 p : PRIMES) {
        while (true) {
            u128 rn, rd;
            if (exact_kth_root(n, p, rn) && exact_kth_root(d, p, rd)) {
                n = rn;
                d = rd;
                k *= p;
            } else {
                break;
            }
        }
    }
    G = {n, d};
    k_out = k;
}

inline bool bsearch_frac(const std::vector<Frac>& v, const Frac& f) {
    return std::binary_search(v.begin(), v.end(), f);
}

inline std::string u128_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

}  // namespace fn
