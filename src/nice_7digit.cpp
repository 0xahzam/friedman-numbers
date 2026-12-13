// 7-digit nice Friedman number audit and multiplicative-radical checker.
// Modes:
//   --audit     Search all 9,000,000 7-digit integers (128-bit exact rationals)
//               against data/7digitnice.txt.
//   --radical   Run 4 radical self-tests and check the 5 disputed entries
//               (6835927, 8397568, 9765595, 9765619, 9765631).
// Usage: nice_7digit [--audit | --radical] [--threads N] [--out FILE]

#include "common/frac.hpp"
#include "common/radical.hpp"

#include <algorithm>
#include <atomic>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using namespace fn;

namespace audit_rat {

static inline void build_interval(const int d[7], std::vector<Frac> S[7][7], int i, int j) {
    auto& cur = S[i][j];
    cur.clear();
    int len = j - i + 1;
    if (len == 1) {
        cur.push_back({(u128)d[i], 1});
        return;
    }
    if (len == 2) cur.reserve(10);
    else if (len == 3) cur.reserve(100);
    else cur.reserve(1500);

    if (d[i] != 0) {
        u64 val = 0;
        for (int k = i; k <= j; ++k) val = val * 10 + d[k];
        cur.push_back({val, 1});
    }
    Frac r, p[2];
    for (int m = i; m < j; ++m) {
        for (const auto& a : S[i][m]) {
            for (const auto& b : S[m + 1][j]) {
                if (frac_add(a, b, r)) cur.push_back(r);
                if (frac_abs_diff(a, b, r)) cur.push_back(r);
                if (frac_mul(a, b, r)) cur.push_back(r);
                if (frac_div(a, b, r)) cur.push_back(r);
                int pc = frac_pow(a, b, p);
                for (int k = 0; k < pc; ++k) cur.push_back(p[k]);
            }
        }
    }
    std::sort(cur.begin(), cur.end());
    cur.erase(std::unique(cur.begin(), cur.end()), cur.end());
}

// Fast check if (L_vec op R_vec) == T where both L_vec and R_vec are precomputed sorted vectors!
static bool check_vecs(const std::vector<Frac>& L, const std::vector<Frac>& R, const Frac& T) {
    // 1) +, -, *, / by looping over the SMALLER vector and binary searching the LARGER!
    Frac need;
    if (L.size() <= R.size()) {
        for (const auto& a : L) {
            if (frac_abs_diff(T, a, need) && bsearch_frac(R, need)) return true;
            if (frac_add(T, a, need) && bsearch_frac(R, need)) return true;
            if (a.num == 0) {
                if (T.num == 0) return true; // 0 * anything = 0
            } else {
                if (frac_div(T, a, need) && bsearch_frac(R, need)) return true; // a * b = T
                if (T.num > 0 && frac_div(a, T, need) && bsearch_frac(R, need)) return true; // a / b = T
            }
        }
    } else {
        for (const auto& b : R) {
            if (frac_abs_diff(T, b, need) && bsearch_frac(L, need)) return true;
            if (frac_add(T, b, need) && bsearch_frac(L, need)) return true;
            if (b.num == 0) {
                if (T.num == 0) return true; // anything * 0 = 0
            } else {
                if (frac_div(T, b, need) && bsearch_frac(L, need)) return true; // a * b = T
                if (frac_mul(T, b, need) && bsearch_frac(L, need)) return true; // a / b = T
            }
        }
    }
    // 2) a^(±b) == T
    if (T.num == 0) {
        // 0^(+b) = 0 for b > 0
        if (bsearch_frac(L, {0, 1}) && (R.size() > 1 || (R.size() == 1 && R[0].num > 0))) return true;
    } else if (T.num == 1 && T.den == 1) {
        // 1^(±b) = 1 or a^0 = 1 (a > 0)
        if (bsearch_frac(L, {1, 1})) return true;
        if (bsearch_frac(R, {0, 1}) && (L.size() > 1 || (L.size() == 1 && L[0].num > 0))) return true;
    } else {
        Frac G; u64 k;
        minimal_base_power(T, G, k);
        Frac cur = {1, 1};
        for (u64 u = 1; u <= 127; ++u) {
            Frac next;
            if (!frac_mul(cur, G, next)) break;
            cur = next;
            Frac E = make_frac(k, u);
            if (bsearch_frac(R, E)) {
                if (bsearch_frac(L, cur)) return true;
                if (bsearch_frac(L, {cur.den, cur.num})) return true;
            }
        }
    }
    return false;
}

// Forward declare recursive exact matcher for interval [lo, hi] (len 1..7)
static bool can_make(const int d[7], const std::vector<Frac> S[7][7], int lo, int hi, const Frac& T, bool allow_concat = true);

static inline bool has_nonzero_digit(const int d[7], int lo, int hi) {
    for (int i = lo; i <= hi; ++i) if (d[i] != 0) return true;
    return false;
}

static bool check_left_small(const int d[7], const std::vector<Frac> S[7][7],
                             const std::vector<Frac>& L, int rlo, int rhi, const Frac& T) {
    Frac need;
    for (const auto& a : L) {
        if (frac_abs_diff(T, a, need) && can_make(d, S, rlo, rhi, need)) return true;
        if (frac_add(T, a, need) && can_make(d, S, rlo, rhi, need)) return true;
        if (a.num == 0) {
            if (T.num == 0) return true;
        } else {
            if (frac_div(T, a, need) && can_make(d, S, rlo, rhi, need)) return true;
            if (T.num > 0 && frac_div(a, T, need) && can_make(d, S, rlo, rhi, need)) return true;
        }
    }
    // Power: a^(±b) == T
    if (T.num == 0) {
        if (bsearch_frac(L, {0, 1}) && has_nonzero_digit(d, rlo, rhi)) return true;
    } else if (T.num == 1 && T.den == 1) {
        if (bsearch_frac(L, {1, 1})) return true;
        if ((L.size() > 1 || (L.size() == 1 && L[0].num > 0)) && can_make(d, S, rlo, rhi, {0, 1})) return true;
    } else {
        Frac G; u64 k;
        minimal_base_power(T, G, k);
        Frac cur = {1, 1};
        for (u64 u = 1; u <= 127; ++u) {
            Frac next;
            if (!frac_mul(cur, G, next)) break;
            cur = next;
            if (bsearch_frac(L, cur) || bsearch_frac(L, {cur.den, cur.num})) {
                Frac E = make_frac(k, u);
                if (can_make(d, S, rlo, rhi, E)) return true;
            }
        }
    }
    return false;
}

static bool check_right_small(const int d[7], const std::vector<Frac> S[7][7],
                              int llo, int lhi, const std::vector<Frac>& R, const Frac& T) {
    Frac need;
    for (const auto& b : R) {
        if (frac_abs_diff(T, b, need) && can_make(d, S, llo, lhi, need)) return true;
        if (frac_add(T, b, need) && can_make(d, S, llo, lhi, need)) return true;
        if (b.num == 0) {
            if (T.num == 0) return true;
        } else {
            if (frac_div(T, b, need) && can_make(d, S, llo, lhi, need)) return true;
            if (frac_mul(T, b, need) && can_make(d, S, llo, lhi, need)) return true;
        }
    }
    // Power: a^(±b) == T
    if (T.num == 0) {
        if ((R.size() > 1 || (R.size() == 1 && R[0].num > 0)) && can_make(d, S, llo, lhi, {0, 1})) return true;
    } else if (T.num == 1 && T.den == 1) {
        if (bsearch_frac(R, {0, 1}) && has_nonzero_digit(d, llo, lhi)) return true;
        if (can_make(d, S, llo, lhi, {1, 1})) return true;
    } else {
        Frac G; u64 k;
        minimal_base_power(T, G, k);
        Frac cur = {1, 1};
        for (u64 u = 1; u <= 127; ++u) {
            Frac next;
            if (!frac_mul(cur, G, next)) break;
            cur = next;
            Frac E = make_frac(k, u);
            if (bsearch_frac(R, E)) {
                if (can_make(d, S, llo, lhi, cur)) return true;
                if (can_make(d, S, llo, lhi, {cur.den, cur.num})) return true;
            }
        }
    }
    return false;
}

static bool can_make(const int d[7], const std::vector<Frac> S[7][7], int lo, int hi, const Frac& T, bool allow_concat) {
    int len = hi - lo + 1;
    if (len <= 4) {
        return bsearch_frac(S[lo][hi], T);
    }
    if (allow_concat && d[lo] != 0 && T.den == 1) {
        u64 val = 0;
        for (int k = lo; k <= hi; ++k) val = val * 10 + d[k];
        if (T.num == val) return true;
    }
    for (int m = lo; m < hi; ++m) {
        int llen = m - lo + 1;
        int rlen = hi - m;
        if (llen <= 4 && rlen <= 4) {
            if (check_vecs(S[lo][m], S[m + 1][hi], T)) return true;
        } else if (llen <= 4) {
            if (check_left_small(d, S, S[lo][m], m + 1, hi, T)) return true;
        } else {
            if (check_right_small(d, S, lo, m, S[m + 1][hi], T)) return true;
        }
    }
    return false;
}

// Reconstructor for any new 7-digit hit!
struct RNode {
    Frac val;
    int m, li, ri;
    char op;
};

static std::string build_expr7(const std::vector<RNode> N[7][7], int i, int j, int idx, bool neg) {
    const RNode& nd = N[i][j][idx];
    if (nd.m == -1) {
        std::string s = std::to_string((u64)nd.val.num);
        return neg ? ("-" + s) : s;
    }
    int m = nd.m;
    if (nd.op == '+') {
        return neg ? ("(" + build_expr7(N, i, m, nd.li, true) + " - " + build_expr7(N, m+1, j, nd.ri, false) + ")")
                   : ("(" + build_expr7(N, i, m, nd.li, false) + " + " + build_expr7(N, m+1, j, nd.ri, false) + ")");
    } else if (nd.op == '-') {
        return neg ? ("(" + build_expr7(N, i, m, nd.li, true) + " + " + build_expr7(N, m+1, j, nd.ri, false) + ")")
                   : ("(" + build_expr7(N, i, m, nd.li, false) + " - " + build_expr7(N, m+1, j, nd.ri, false) + ")");
    } else if (nd.op == 'D') {
        return neg ? ("(" + build_expr7(N, i, m, nd.li, false) + " - " + build_expr7(N, m+1, j, nd.ri, false) + ")")
                   : ("(" + build_expr7(N, i, m, nd.li, true) + " + " + build_expr7(N, m+1, j, nd.ri, false) + ")");
    } else if (nd.op == '*') {
        return "(" + build_expr7(N, i, m, nd.li, neg) + " * " + build_expr7(N, m+1, j, nd.ri, false) + ")";
    } else if (nd.op == '/') {
        return "(" + build_expr7(N, i, m, nd.li, neg) + " / " + build_expr7(N, m+1, j, nd.ri, false) + ")";
    } else if (nd.op == '^') {
        std::string s = "(" + build_expr7(N, i, m, nd.li, false) + "^" + build_expr7(N, m+1, j, nd.ri, false) + ")";
        return neg ? ("-" + s) : s;
    } else {
        std::string s = "(" + build_expr7(N, i, m, nd.li, false) + "^" + build_expr7(N, m+1, j, nd.ri, true) + ")";
        return neg ? ("-" + s) : s;
    }
}

static std::string reconstruct_7(u64 num) {
    int d[7]; u64 t = num;
    for (int i = 6; i >= 0; --i) { d[i] = t % 10; t /= 10; }
    std::vector<RNode> N[7][7];
    for (int i = 0; i < 7; ++i) N[i][i].push_back({{(u128)d[i], 1}, -1, -1, -1, '0'});
    auto dedup = [](std::vector<RNode>& v) {
        std::sort(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.val < b.val; });
        v.erase(std::unique(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.val == b.val; }), v.end());
    };
    for (int len = 2; len <= 5; ++len) {
        for (int i = 0; i + len <= 7; ++i) {
            int j = i + len - 1;
            auto& cur = N[i][j];
            if (d[i] != 0) {
                u64 val = 0; for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                cur.push_back({{val, 1}, -1, -1, -1, '0'});
            }
            Frac r, p[2];
            for (int m = i; m < j; ++m) {
                for (int li = 0; li < (int)N[i][m].size(); ++li) {
                    const auto& a = N[i][m][li].val;
                    for (int ri = 0; ri < (int)N[m+1][j].size(); ++ri) {
                        const auto& b = N[m+1][j][ri].val;
                        if (frac_add(a, b, r)) cur.push_back({r, m, li, ri, '+'});
                        if (frac_abs_diff(a, b, r)) {
                            u128 g = gcd128(a.den, b.den);
                            bool ge = a.num * (b.den / g) >= b.num * (a.den / g);
                            cur.push_back({r, m, li, ri, ge ? '-' : 'D'});
                        }
                        if (frac_mul(a, b, r)) cur.push_back({r, m, li, ri, '*'});
                        if (frac_div(a, b, r)) cur.push_back({r, m, li, ri, '/'});
                        int pc = frac_pow(a, b, p);
                        if (pc >= 1) cur.push_back({p[0], m, li, ri, '^'});
                        if (pc >= 2) cur.push_back({p[1], m, li, ri, 'P'});
                    }
                }
            }
            dedup(cur);
        }
    }
    // Helper to find expression for T in [lo, hi] (len <= 6)
    auto find_in_vec = [&](int lo, int hi, const Frac& target, int& idx_out) -> bool {
        const auto& v = N[lo][hi];
        auto it = std::lower_bound(v.begin(), v.end(), target, [](const RNode& nd, const Frac& f) { return nd.val < f; });
        if (it != v.end() && it->val == target) { idx_out = (int)(it - v.begin()); return true; }
        return false;
    };
    auto solve_str = [&](auto& self, int lo, int hi, const Frac& target, bool allow_c) -> std::string {
        int len = hi - lo + 1;
        if (len <= 5) {
            int idx;
            if (find_in_vec(lo, hi, target, idx)) return build_expr7(N, lo, hi, idx, false);
            return "";
        }
        if (allow_c && d[lo] != 0 && target.den == 1) {
            u64 val = 0; for (int k = lo; k <= hi; ++k) val = val * 10 + d[k];
            if (target.num == val) return std::to_string(val);
        }
        for (int m = lo; m < hi; ++m) {
            int llen = m - lo + 1, rlen = hi - m;
            if (llen <= 5 && rlen <= 5) {
                const auto& L = N[lo][m];
                Frac r;
                for (int li = 0; li < (int)L.size(); ++li) {
                    const auto& a = L[li].val;
                    // Fast lookup in R
                    int ri;
                    if (frac_abs_diff(target, a, r) && find_in_vec(m+1, hi, r, ri)) {
                        u128 g = gcd128(target.den, a.den);
                        bool ge = target.num * (a.den / g) >= a.num * (target.den / g);
                        return "(" + build_expr7(N, lo, m, li, false) + (ge ? " + " : " - ") + build_expr7(N, m+1, hi, ri, false) + ")";
                    }
                    if (frac_add(target, a, r) && find_in_vec(m+1, hi, r, ri)) {
                        return "(" + build_expr7(N, lo, m, li, true) + " + " + build_expr7(N, m+1, hi, ri, false) + ")";
                    }
                    if (a.num > 0) {
                        if (frac_div(target, a, r) && find_in_vec(m+1, hi, r, ri))
                            return "(" + build_expr7(N, lo, m, li, false) + " * " + build_expr7(N, m+1, hi, ri, false) + ")";
                        if (target.num > 0 && frac_div(a, target, r) && find_in_vec(m+1, hi, r, ri))
                            return "(" + build_expr7(N, lo, m, li, false) + " / " + build_expr7(N, m+1, hi, ri, false) + ")";
                    }
                }
                if (target.num > 0 && !(target.num == 1 && target.den == 1)) {
                    Frac G; u64 k; minimal_base_power(target, G, k);
                    Frac cur = {1, 1};
                    for (u64 u = 1; u <= 127; ++u) {
                        Frac next; if (!frac_mul(cur, G, next)) break; cur = next;
                        Frac E = make_frac(k, u);
                        int li, ri;
                        if (find_in_vec(m+1, hi, E, ri)) {
                            if (find_in_vec(lo, m, cur, li))
                                return "(" + build_expr7(N, lo, m, li, false) + "^" + build_expr7(N, m+1, hi, ri, false) + ")";
                            if (find_in_vec(lo, m, {cur.den, cur.num}, li))
                                return "(" + build_expr7(N, lo, m, li, false) + "^" + build_expr7(N, m+1, hi, ri, true) + ")";
                        }
                    }
                }
            } else if (llen == 1) {
                Frac a = {(u128)d[lo], 1}, need;
                std::string sub;
                if (frac_abs_diff(target, a, need) && !(sub = self(self, lo+1, hi, need, true)).empty()) {
                    u128 g = gcd128(target.den, a.den);
                    bool ge = target.num * (a.den / g) >= a.num * (target.den / g);
                    return "(" + std::to_string(d[lo]) + (ge ? " + " : " - ") + sub + ")";
                }
                if (frac_add(target, a, need) && !(sub = self(self, lo+1, hi, need, true)).empty())
                    return "(-" + std::to_string(d[lo]) + " + " + sub + ")";
                if (a.num > 0) {
                    if (frac_div(target, a, need) && !(sub = self(self, lo+1, hi, need, true)).empty())
                        return "(" + std::to_string(d[lo]) + " * " + sub + ")";
                    if (target.num > 0 && frac_div(a, target, need) && !(sub = self(self, lo+1, hi, need, true)).empty())
                        return "(" + std::to_string(d[lo]) + " / " + sub + ")";
                }
                if (a.num > 1 && target.num > 0 && !(target.num == 1 && target.den == 1)) {
                    Frac G; u64 k; minimal_base_power(target, G, k);
                    Frac cur = {1, 1};
                    for (u64 u = 1; u <= 127; ++u) {
                        Frac next; if (!frac_mul(cur, G, next)) break; cur = next;
                        if (cur == a) {
                            Frac E = make_frac(k, u);
                            if (!(sub = self(self, lo+1, hi, E, true)).empty())
                                return "(" + std::to_string(d[lo]) + "^" + sub + ")";
                        }
                    }
                }
            } else if (rlen == 1) {
                Frac b = {(u128)d[hi], 1}, need;
                std::string sub;
                if (frac_abs_diff(target, b, need) && !(sub = self(self, lo, hi-1, need, true)).empty()) {
                    u128 g = gcd128(target.den, b.den);
                    bool ge = target.num * (b.den / g) >= b.num * (target.den / g);
                    return "(" + sub + (ge ? " + " : " - ") + std::to_string(d[hi]) + ")";
                }
                if (frac_add(target, b, need) && !(sub = self(self, lo, hi-1, need, true)).empty())
                    return "(" + sub + " - " + std::to_string(d[hi]) + ")";
                if (b.num > 0) {
                    if (frac_div(target, b, need) && !(sub = self(self, lo, hi-1, need, true)).empty())
                        return "(" + sub + " * " + std::to_string(d[hi]) + ")";
                    if (frac_mul(target, b, need) && !(sub = self(self, lo, hi-1, need, true)).empty())
                        return "(" + sub + " / " + std::to_string(d[hi]) + ")";
                    if (target.num > 0 && !(target.num == 1 && target.den == 1)) {
                        Frac inv_b = {1, b.num}, pw[2];
                        int pc = frac_pow(target, inv_b, pw);
                        if (pc >= 1 && !(sub = self(self, lo, hi-1, pw[0], true)).empty())
                            return "(" + sub + "^" + std::to_string(d[hi]) + ")";
                        if (pc >= 2 && !(sub = self(self, lo, hi-1, pw[1], true)).empty())
                            return "(" + sub + "^-" + std::to_string(d[hi]) + ")";
                    }
                }
            }
        }
        return "";
    };
    return solve_str(solve_str, 0, 6, {num, 1}, false);
}


int run(int nthreads, const std::string& out_file) {
    std::unordered_set<u64> known7;
    {
        std::ifstream f("data/7digitnice.txt");
        if (!f) {
            std::cerr << "Error: cannot open data/7digitnice.txt (run from repository root)\n";
            return 1;
        }
        std::string line;
        while (std::getline(f, line)) {
            auto pos = line.find('=');
            if (pos != std::string::npos) known7.insert(std::stoull(line.substr(0, pos)));
        }
    }
    std::cout << "Loaded " << known7.size() << " known 7-digit nice Friedman numbers.\n";
    std::cout << "Searching 1,000,000..9,999,999 (128-bit rationals), threads=" << nthreads << "\n" << std::flush;

    std::atomic<int> next_p4{1000};
    std::mutex mtx;
    std::vector<u64> found_all, found_new;

    auto worker = [&]() {
        std::vector<Frac> S[7][7];
        std::vector<u64> loc_all, loc_new;
        int d[7];

        while (true) {
            int p4 = next_p4.fetch_add(1);
            if (p4 >= 10000) break;
            if (p4 % 1000 == 0) {
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "  progress: p4=" << p4 << "/10000...\n" << std::flush;
            }
            d[0] = (p4 / 1000) % 10;
            d[1] = (p4 / 100) % 10;
            d[2] = (p4 / 10) % 10;
            d[3] = p4 % 10;

            for (int i = 0; i <= 3; ++i) build_interval(d, S, i, i);
            for (int len = 2; len <= 4; ++len)
                for (int i = 0; i + len <= 4; ++i)
                    build_interval(d, S, i, i + len - 1);

            for (int d4 = 0; d4 <= 9; ++d4) {
                d[4] = d4;
                build_interval(d, S, 4, 4);
                build_interval(d, S, 3, 4);
                build_interval(d, S, 2, 4);
                build_interval(d, S, 1, 4);

                for (int d5 = 0; d5 <= 9; ++d5) {
                    d[5] = d5;
                    build_interval(d, S, 5, 5);
                    build_interval(d, S, 4, 5);
                    build_interval(d, S, 3, 5);
                    build_interval(d, S, 2, 5);

                    u64 base = static_cast<u64>(p4) * 1000 + d4 * 100 + d5 * 10;
                    for (int d6 = 0; d6 <= 9; ++d6) {
                        d[6] = d6;
                        build_interval(d, S, 6, 6);
                        build_interval(d, S, 5, 6);
                        build_interval(d, S, 4, 6);
                        build_interval(d, S, 3, 6);

                        u64 N = base + d6;
                        if (can_make(d, S, 0, 6, {N, 1}, false)) {
                            loc_all.push_back(N);
                            if (!known7.count(N)) {
                                loc_new.push_back(N);
                                std::string expr = reconstruct_7(N);
                                std::lock_guard<std::mutex> lk(mtx);
                                std::cout << "NEW: " << N << " = " << expr << "\n" << std::flush;
                            }
                        }
                    }
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        found_all.insert(found_all.end(), loc_all.begin(), loc_all.end());
        found_new.insert(found_new.end(), loc_new.begin(), loc_new.end());
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    std::sort(found_all.begin(), found_all.end());
    std::sort(found_new.begin(), found_new.end());
    std::unordered_set<u64> found_set(found_all.begin(), found_all.end());
    std::vector<u64> missed;
    for (u64 k : known7) if (!found_set.count(k)) missed.push_back(k);
    std::sort(missed.begin(), missed.end());

    std::cout << "\n=== 7-digit audit summary ===\n";
    std::cout << "Total found (u128-rat): " << found_all.size() << "\n";
    std::cout << "New (not in data/7digitnice.txt): " << found_new.size() << "\n";
    std::cout << "Known missed by u128-rat: " << missed.size() << "\n";
    for (u64 m : missed) std::cout << "  MISSED: " << m << "\n";

    if (!out_file.empty()) {
        std::ofstream of(out_file);
        for (u64 n : found_new) of << n << " = " << reconstruct_7(n) << "\n";
    }
    return 0;
}

}  // namespace audit_rat

namespace radical_chk {

static bool check_7_radical(u64 N) {
    int d[7]; u64 tmp = N;
    for (int i = 6; i >= 0; --i) { d[i] = tmp % 10; tmp /= 10; }
    std::vector<Frac> S[7][7];
    std::vector<Radical> R[7][7];
    for (int i = 0; i < 7; ++i) S[i][i].push_back({(u128)d[i], 1});

    auto push_rf = [](const Radical& rad, std::vector<Frac>& sdst, std::vector<Radical>& rdst) {
        Frac f; if (rad_to_frac(rad, f)) sdst.push_back(f); else rdst.push_back(rad);
    };

    // Build FULL S and R up to len = 5 (for a single number, len <= 5 is only ~10K rationals + ~5K radicals!)
    for (int len = 2; len <= 5; ++len) {
        for (int i = 0; i + len <= 7; ++i) {
            int j = i + len - 1;
            auto& curS = S[i][j]; auto& curR = R[i][j];
            if (d[i] != 0) {
                u64 val = 0; for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                curS.push_back({val, 1});
            }
            for (int m = i; m < j; ++m) {
                Frac fr, fp[2];
                for (const auto& a : S[i][m]) {
                    bool ar = false; Radical ra;
                    for (const auto& b : S[m+1][j]) {
                        if (frac_add(a, b, fr)) curS.push_back(fr);
                        if (frac_abs_diff(a, b, fr)) curS.push_back(fr);
                        if (frac_mul(a, b, fr)) curS.push_back(fr);
                        if (frac_div(a, b, fr)) curS.push_back(fr);
                        int pc = frac_pow(a, b, fp);
                        if (pc > 0) { for (int k = 0; k < pc; ++k) curS.push_back(fp[k]); }
                        else if (a.num > 0 && !(a.num == 1 && a.den == 1) && b.num > 0) {
                            if (!ar) { ra = rad_from_frac(a); ar = true; }
                            Radical r1, r2;
                            if (rad_pow_frac(ra, b, false, r1)) push_rf(r1, curS, curR);
                            if (rad_pow_frac(ra, b, true, r2)) push_rf(r2, curS, curR);
                        }
                    }
                }
                if (!R[m+1][j].empty()) {
                    for (const auto& a : S[i][m]) {
                        if (a.num == 0) { curS.push_back({0, 1}); continue; }
                        Radical ra = rad_from_frac(a);
                        for (const auto& rb : R[m+1][j]) {
                            Radical r1, r2;
                            if (rad_mul_div(ra, rb, false, r1)) push_rf(r1, curS, curR);
                            if (rad_mul_div(ra, rb, true, r2)) push_rf(r2, curS, curR);
                        }
                    }
                }
                if (!R[i][m].empty()) {
                    for (const auto& b : S[m+1][j]) {
                        if (b.num == 0) { curS.push_back({0, 1}); curS.push_back({1, 1}); continue; }
                        Radical rb = rad_from_frac(b);
                        for (const auto& ra : R[i][m]) {
                            Radical r1, r2, r3, r4;
                            if (rad_mul_div(ra, rb, false, r1)) push_rf(r1, curS, curR);
                            if (rad_mul_div(ra, rb, true, r2)) push_rf(r2, curS, curR);
                            if (rad_pow_frac(ra, b, false, r3)) push_rf(r3, curS, curR);
                            if (rad_pow_frac(ra, b, true, r4)) push_rf(r4, curS, curR);
                        }
                    }
                }
            }
            std::sort(curS.begin(), curS.end()); curS.erase(std::unique(curS.begin(), curS.end()), curS.end());
            std::sort(curR.begin(), curR.end()); curR.erase(std::unique(curR.begin(), curR.end()), curR.end());
        }
    }

    // Helper: check if [lo, hi] (len <= 6) can produce Frac target T (via S or R)
    auto can_frac = [&](int lo, int hi, const Frac& T) -> bool {
        int len = hi - lo + 1;
        if (len <= 5) return std::binary_search(S[lo][hi].begin(), S[lo][hi].end(), T);
        // len == 6: check concat + all splits m = lo..hi-1
        if (d[lo] != 0 && T.den == 1) {
            u64 v = 0; for (int k = lo; k <= hi; ++k) v = v * 10 + d[k];
            if (T.num == v) return true;
        }
        Radical radT; bool hasRadT = (T.num > 0);
        if (hasRadT) radT = rad_from_frac(T);
        for (int m = lo; m < hi; ++m) {
            // S op S == T
            Frac r, p[2];
            const auto& L = S[lo][m]; const auto& RR = S[m+1][hi];
            if (L.size() <= RR.size()) {
                for (const auto& a : L) {
                    if (frac_abs_diff(T, a, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
                    if (frac_add(T, a, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
                    if (a.num == 0) {
                        if (T.num == 0) return true;
                    } else {
                        if (frac_div(T, a, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
                        if (T.num > 0 && frac_div(a, T, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
                    }
                    for (const auto& b : RR) {
                        int pc = frac_pow(a, b, p);
                        for (int k = 0; k < pc; ++k) if (p[k] == T) return true;
                    }
                }
            } else {
                for (const auto& b : RR) {
                    if (frac_abs_diff(T, b, r) && std::binary_search(L.begin(), L.end(), r)) return true;
                    if (frac_add(T, b, r) && std::binary_search(L.begin(), L.end(), r)) return true;
                    if (b.num == 0) {
                        if (T.num == 0) return true;
                    } else {
                        if (frac_div(T, b, r) && std::binary_search(L.begin(), L.end(), r)) return true;
                        if (frac_mul(T, b, r) && std::binary_search(L.begin(), L.end(), r)) return true;
                    }
                    for (const auto& a : L) {
                        int pc = frac_pow(a, b, p);
                        for (int k = 0; k < pc; ++k) if (p[k] == T) return true;
                    }
                }
            }
            if (T.num == 1 && T.den == 1 && !R[lo][m].empty() && std::binary_search(RR.begin(), RR.end(), Frac{0, 1}))
                return true;
            if (hasRadT) {
                Radical tmpR;
                // R (*,/) R == radT
                if (!R[lo][m].empty() && !R[m+1][hi].empty()) {
                    for (const auto& a : R[lo][m])
                        for (const auto& b : R[m+1][hi]) {
                            if (rad_mul_div(a, b, false, tmpR) && tmpR == radT) return true;
                            if (rad_mul_div(a, b, true, tmpR) && tmpR == radT) return true;
                        }
                }
                // Mixed S (*,/) R == radT
                if (!R[m+1][hi].empty()) {
                    for (const auto& a : L) {
                        if (a.num == 0) continue;
                        Radical ra = rad_from_frac(a);
                        for (const auto& b : R[m+1][hi]) {
                            if (rad_mul_div(ra, b, false, tmpR) && tmpR == radT) return true;
                            if (rad_mul_div(ra, b, true, tmpR) && tmpR == radT) return true;
                        }
                    }
                }
                // Mixed R (*,/) S == radT and R ^ S == radT
                if (!R[lo][m].empty()) {
                    for (const auto& b : RR) {
                        if (b.num == 0) continue;
                        Radical rb = rad_from_frac(b);
                        for (const auto& a : R[lo][m]) {
                            if (rad_mul_div(a, rb, false, tmpR) && tmpR == radT) return true;
                            if (rad_mul_div(a, rb, true, tmpR) && tmpR == radT) return true;
                            if (rad_pow_frac(a, b, false, tmpR) && tmpR == radT) return true;
                            if (rad_pow_frac(a, b, true, tmpR) && tmpR == radT) return true;
                        }
                    }
                }
            }
        }
        return false;
    };

    Frac tN = {N, 1};
    Radical radN = rad_from_frac(tN);

    // Top level [0, 6] splits m = 0..5:
    // m = 0: d[0] op [1,6]
    {
        u64 A = d[0];
        if (can_frac(1, 6, {N - A, 1})) return true;
        if (can_frac(1, 6, {N + A, 1})) return true;
        if (can_frac(1, 6, make_frac(N, A))) return true;
        if (can_frac(1, 6, make_frac(A, N))) return true;
        if (A > 1) {
            u64 g = A, u = 1;
            for (u64 k = 2; k <= 4; ++k) { u128 rt; if (exact_kth_root(A, k, rt)) { g = (u64)rt; u = k; } }
            u64 tv = N, v = 0; while (tv % g == 0) { tv /= g; v++; }
            if (tv == 1 && can_frac(1, 6, make_frac(v, u))) return true;
        }
    }
    // m = 5: [0,5] op d[6]
    {
        u64 B = d[6];
        if (B == 0) { if (can_frac(0, 5, tN)) return true; }
        else {
            if (can_frac(0, 5, {N - B, 1})) return true;
            if (can_frac(0, 5, {N + B, 1})) return true;
            if (can_frac(0, 5, make_frac(N, B))) return true;
            if (can_frac(0, 5, {N * B, 1})) return true;
            if (B == 1) { if (can_frac(0, 5, tN) || can_frac(0, 5, {1, N})) return true; }
            else {
                // First check rational B-th root if N is a perfect B-th power!
                u128 rt;
                if (exact_kth_root(N, B, rt)) {
                    if (can_frac(0, 5, {rt, 1}) || can_frac(0, 5, {1, rt})) return true;
                }
                // Check if [0,5] can produce radN^(±1/B) via R or S^S
                Radical rp, rn, tmpR;
                rad_pow_frac(radN, {1, B}, false, rp);
                rad_pow_frac(radN, {1, B}, true, rn);
                auto hitR = [&](const Radical& x) { return x == rp || x == rn; };
                for (int m = 0; m < 5; ++m) {
                    // S^S == rp/rn
                    for (const auto& a : S[0][m]) {
                        if (a.num == 0 || (a.num == 1 && a.den == 1)) continue;
                        bool ar = false; Radical ra;
                        for (const auto& b : S[m+1][5]) {
                            if (b.num == 0) continue;
                            if (!ar) { ra = rad_from_frac(a); ar = true; }
                            if (rad_pow_frac(ra, b, false, tmpR) && hitR(tmpR)) return true;
                            if (rad_pow_frac(ra, b, true, tmpR) && hitR(tmpR)) return true;
                        }
                    }
                    for (const auto& a : R[0][m]) for (const auto& b : R[m+1][5]) {
                        if (rad_mul_div(a, b, false, tmpR) && hitR(tmpR)) return true;
                        if (rad_mul_div(a, b, true, tmpR) && hitR(tmpR)) return true;
                    }
                    for (const auto& a : S[0][m]) {
                        if (a.num == 0) continue;
                        Radical ra = rad_from_frac(a);
                        for (const auto& b : R[m+1][5]) {
                            if (rad_mul_div(ra, b, false, tmpR) && hitR(tmpR)) return true;
                            if (rad_mul_div(ra, b, true, tmpR) && hitR(tmpR)) return true;
                        }
                    }
                    for (const auto& a : R[0][m]) for (const auto& b : S[m+1][5]) {
                        if (b.num == 0) continue;
                        Radical rb = rad_from_frac(b);
                        if (rad_mul_div(a, rb, false, tmpR) && hitR(tmpR)) return true;
                        if (rad_mul_div(a, rb, true, tmpR) && hitR(tmpR)) return true;
                        if (rad_pow_frac(a, b, false, tmpR) && hitR(tmpR)) return true;
                        if (rad_pow_frac(a, b, true, tmpR) && hitR(tmpR)) return true;
                    }
                }
            }
        }
    }
    // m = 1, 2, 3, 4: BOTH sides have len <= 5!
    for (int m = 1; m <= 4; ++m) {
        const auto& L = S[0][m]; const auto& RR = S[m+1][6];
        Frac r;
        for (const auto& a : L) {
            if (frac_abs_diff(tN, a, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
            if (frac_add(tN, a, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
            if (a.num > 0) {
                if (frac_div(tN, a, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
                if (frac_div(a, tN, r) && std::binary_search(RR.begin(), RR.end(), r)) return true;
            }
        }
        // Rational powers S^S == tN via minimal_base_power
        {
            u128 nn = N; u64 kk = 1;
            static const u64 PR[] = {2,3,5,7,11,13,17,19,23};
            for (u64 pr : PR) { while (true) { u128 rt; if (exact_kth_root(nn, pr, rt)) { nn = rt; kk *= pr; } else break; } }
            Frac cur = {1, 1};
            for (u64 u = 1; u <= 25; ++u) {
                Frac next; if (!frac_mul(cur, {nn, 1}, next)) break; cur = next;
                Frac E = make_frac(kk, u);
                if (std::binary_search(RR.begin(), RR.end(), E)) {
                    if (std::binary_search(L.begin(), L.end(), cur)) return true;
                    if (std::binary_search(L.begin(), L.end(), Frac{cur.den, cur.num})) return true;
                }
            }
        }
        Radical tmpR;
        for (const auto& a : R[0][m]) for (const auto& b : R[m+1][6]) {
            if (rad_mul_div(a, b, false, tmpR) && tmpR == radN) return true;
            if (rad_mul_div(a, b, true, tmpR) && tmpR == radN) return true;
        }
        if (!R[m+1][6].empty()) {
            for (const auto& a : L) {
                if (a.num == 0) continue;
                Radical ra = rad_from_frac(a);
                for (const auto& b : R[m+1][6]) {
                    if (rad_mul_div(ra, b, false, tmpR) && tmpR == radN) return true;
                    if (rad_mul_div(ra, b, true, tmpR) && tmpR == radN) return true;
                }
            }
        }
        if (!R[0][m].empty()) {
            for (const auto& b : RR) {
                if (b.num == 0) continue;
                Radical rb = rad_from_frac(b);
                for (const auto& a : R[0][m]) {
                    if (rad_mul_div(a, rb, false, tmpR) && tmpR == radN) return true;
                    if (rad_mul_div(a, rb, true, tmpR) && tmpR == radN) return true;
                    if (rad_pow_frac(a, b, false, tmpR) && tmpR == radN) return true;
                    if (rad_pow_frac(a, b, true, tmpR) && tmpR == radN) return true;
                }
            }
        }
    }
    return false;
}


int run() {
    u64 self_tests[] = {1036324, 1225043, 1336336, 5378255};
    for (u64 n : self_tests) {
        bool ok = check_7_radical(n);
        std::cout << "[SELF-TEST] " << n << ": " << (ok ? "PASS" : "FAIL") << "\n" << std::flush;
        if (!ok) return 1;
    }
    u64 disputed[] = {6835927, 8397568, 9765595, 9765619, 9765631};
    for (u64 n : disputed) {
        bool ok = check_7_radical(n);
        std::cout << "[DISPUTED]  " << n << ": "
                  << (ok ? "FOUND" : "NO SOLUTION FOUND (u128-rat + mult-radical)")
                  << "\n" << std::flush;
    }
    return 0;
}

}  // namespace radical_chk

int main(int argc, char** argv) {
    std::string mode = "radical";
    int nthreads = default_threads();
    std::string out_file;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--audit") mode = "audit";
        else if (a == "--radical") mode = "radical";
        else if (a == "--threads" && i + 1 < argc) nthreads = std::max(1, std::stoi(argv[++i]));
        else if (a == "--out" && i + 1 < argc) out_file = argv[++i];
        else if (a == "--help" || a == "-h") {
            std::cout << "Usage: nice_7digit [--radical | --audit] [--threads N] [--out FILE]\n";
            return 0;
        }
    }

    if (mode == "audit") return audit_rat::run(nthreads, out_file);
    return radical_chk::run();
}
