// 6-digit nice Friedman number solver (all 900,000 six-digit integers).
// Modes:
//   --rat       128-bit exact rationals with integer exponents
//   --frac      128-bit exact rationals with fractional exponents
//   --radical   Symbolic prime-factorized multiplicative radicals and huge powers
//   --selftest  Run 7 built-in radical/huge-power self-tests
//   --lead0     Rule variant: allow leading zeros in concatenations
//   --00        Rule variant: allow 0^0 = 1
// Usage: nice_6digit [--rat | --frac | --radical | --selftest | --lead0 | --00] [--threads N] [--out FILE]

#include "common/frac.hpp"
#include "common/radical.hpp"

#include <algorithm>
#include <atomic>
#include <fstream>
#include <iostream>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using namespace fn;

namespace {

std::unordered_set<u64> load_known_6digit() {
    std::unordered_set<u64> known;
    std::ifstream kf("data/known_6digitnice.txt");
    if (!kf) {
        std::cerr << "Error: cannot open data/known_6digitnice.txt (run from repository root)\n";
        std::exit(1);
    }
    u64 x;
    while (kf >> x) known.insert(x);
    return known;
}

}  // namespace

namespace pass_rat {

static bool rational_log(u64 A, u64 N, bool allow_frac_exp, Frac& exp_out) {
    if (A <= 1 || N <= 1) return false;
    // Find minimal base g such that A = g^u
    u64 g = A, u = 1;
    for (u64 k = 2; k <= 4; ++k) {
        u128 r;
        if (exact_kth_root(A, k, r)) {
            g = (u64)r;
            u = k;
        }
    }
    // Check if N is a power of g
    u64 tmp = N, v = 0;
    while (tmp % g == 0) {
        tmp /= g;
        v++;
    }
    if (tmp != 1) return false;
    if (!allow_frac_exp && (v % u != 0)) return false;
    exp_out = make_frac(v, u);
    return true;
}

static inline void combine_into(const std::vector<Frac>& L, const std::vector<Frac>& R,
                                bool allow_frac_exp, std::vector<Frac>& dst) {
    Frac r, p[2];
    for (const auto& a : L) {
        for (const auto& b : R) {
            if (frac_add(a, b, r)) dst.push_back(r);
            if (frac_abs_diff(a, b, r)) dst.push_back(r);
            if (frac_mul(a, b, r)) dst.push_back(r);
            if (frac_div(a, b, r)) dst.push_back(r);
            int pc = frac_pow(a, b, p, allow_frac_exp);
            for (int i = 0; i < pc; ++i) dst.push_back(p[i]);
        }
    }
}

static inline bool check_hit_any(const std::vector<Frac>& L, const std::vector<Frac>& R,
                                 bool allow_frac_exp, const Frac* targets, int ntargets) {
    Frac r, p[2];
    for (const auto& a : L) {
        for (const auto& b : R) {
            if (frac_add(a, b, r)) {
                for (int t = 0; t < ntargets; ++t) if (r == targets[t]) return true;
            }
            if (frac_abs_diff(a, b, r)) {
                for (int t = 0; t < ntargets; ++t) if (r == targets[t]) return true;
            }
            if (frac_mul(a, b, r)) {
                for (int t = 0; t < ntargets; ++t) if (r == targets[t]) return true;
            }
            if (frac_div(a, b, r)) {
                for (int t = 0; t < ntargets; ++t) if (r == targets[t]) return true;
            }
            int pc = frac_pow(a, b, p, allow_frac_exp);
            for (int i = 0; i < pc; ++i) {
                for (int t = 0; t < ntargets; ++t) if (p[i] == targets[t]) return true;
            }
        }
    }
    return false;
}

static bool is_nice_friedman(u64 N, bool allow_frac_exp) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) {
        d[i] = tmp % 10;
        tmp /= 10;
    }

    std::vector<Frac> S[6][6];

    // Length 1
    for (int i = 0; i < 6; ++i) {
        S[i][i].push_back({(u128)d[i], 1});
    }

    // Lengths 2, 3, 4
    for (int len = 2; len <= 4; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& cur = S[i][j];
            if (len == 2) cur.reserve(10);
            else if (len == 3) cur.reserve(100);
            else cur.reserve(1500);

            // Concatenation (no leading zero)
            if (d[i] != 0) {
                u64 val = 0;
                for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                cur.push_back({val, 1});
            }

            for (int m = i; m < j; ++m) {
                combine_into(S[i][m], S[m + 1][j], allow_frac_exp, cur);
            }
            std::sort(cur.begin(), cur.end());
            cur.erase(std::unique(cur.begin(), cur.end()), cur.end());
        }
    }

    Frac targetN = {N, 1};

    // Split k = 2: [0,2] op [3,5] == N
    if (check_hit_any(S[0][2], S[3][5], allow_frac_exp, &targetN, 1)) return true;
    // Split k = 1: [0,1] op [2,5] == N
    if (check_hit_any(S[0][1], S[2][5], allow_frac_exp, &targetN, 1)) return true;
    // Split k = 3: [0,3] op [4,5] == N
    if (check_hit_any(S[0][3], S[4][5], allow_frac_exp, &targetN, 1)) return true;

    // Split k = 0: d[0] op [1,5] == N
    {
        Frac tgts[6];
        int nt = 0;
        u64 A = d[0]; // A >= 1
        tgts[nt++] = {N - A, 1};
        tgts[nt++] = {N + A, 1};
        tgts[nt++] = make_frac(N, A);
        tgts[nt++] = make_frac(A, N);
        Frac e;
        if (rational_log(A, N, allow_frac_exp, e)) {
            tgts[nt++] = e;
        }
        // Check 5-digit concat of [1,5]
        if (d[1] != 0) {
            u64 val = 0;
            for (int p = 1; p <= 5; ++p) val = val * 10 + d[p];
            Frac f = {val, 1};
            for (int t = 0; t < nt; ++t) if (f == tgts[t]) return true;
        }
        for (int m = 1; m < 5; ++m) {
            if (check_hit_any(S[1][m], S[m + 1][5], allow_frac_exp, tgts, nt)) return true;
        }
    }

    // Split k = 4: [0,4] op d[5] == N
    {
        Frac tgts[8];
        int nt = 0;
        u64 B = d[5];
        if (B == 0) {
            tgts[nt++] = {N, 1};
        } else {
            tgts[nt++] = {N - B, 1};
            tgts[nt++] = {N + B, 1};
            tgts[nt++] = make_frac(N, B);
            tgts[nt++] = {N * B, 1};
            if (B == 1) {
                tgts[nt++] = {N, 1};
                tgts[nt++] = {1, N};
            } else {
                u128 r;
                if (exact_kth_root(N, B, r)) {
                    tgts[nt++] = {r, 1};
                    tgts[nt++] = {1, r};
                }
            }
        }
        // Check 5-digit concat of [0,4]
        if (d[0] != 0) {
            u64 val = 0;
            for (int p = 0; p <= 4; ++p) val = val * 10 + d[p];
            Frac f = {val, 1};
            for (int t = 0; t < nt; ++t) if (f == tgts[t]) return true;
        }
        for (int m = 0; m < 4; ++m) {
            if (check_hit_any(S[0][m], S[m + 1][4], allow_frac_exp, tgts, nt)) return true;
        }
    }

    return false;
}

// Reconstructor for a specific hitting N (with full signed expressions!)
struct Expr {
    Frac val; // unsigned magnitude
    std::string pos_str;
    std::string neg_str;
};

struct Node {
    Frac val;
    int i, j, m; // if m == -1, leaf concat; else combine [i,m] and [m+1,j]
    int left_idx, right_idx;
    char op; // '+', '-', 'D' (R-L), '*', '/', '^', 'P' (L^(-R))
};

static std::string build_expr(const std::vector<Node> nodes[6][6], int i, int j, int idx, bool negated);

static std::string build_expr(const std::vector<Node> nodes[6][6], int i, int j, int idx, bool negated) {
    const Node& nd = nodes[i][j][idx];
    if (nd.m == -1) {
        std::string s = std::to_string((u64)nd.val.num);
        return negated ? ("-" + s) : s;
    }
    int m = nd.m;
    std::string L, R;
    if (nd.op == '+') {
        if (!negated) {
            L = build_expr(nodes, i, m, nd.left_idx, false);
            R = build_expr(nodes, m + 1, j, nd.right_idx, false);
            return "(" + L + " + " + R + ")";
        } else {
            L = build_expr(nodes, i, m, nd.left_idx, true);
            R = build_expr(nodes, m + 1, j, nd.right_idx, false);
            return "(" + L + " - " + R + ")";
        }
    } else if (nd.op == '-') { // L - R >= 0
        if (!negated) {
            L = build_expr(nodes, i, m, nd.left_idx, false);
            R = build_expr(nodes, m + 1, j, nd.right_idx, false);
            return "(" + L + " - " + R + ")";
        } else {
            L = build_expr(nodes, i, m, nd.left_idx, true);
            R = build_expr(nodes, m + 1, j, nd.right_idx, false);
            return "(" + L + " + " + R + ")";
        }
    } else if (nd.op == 'D') { // R - L >= 0 = (-L) + R
        if (!negated) {
            L = build_expr(nodes, i, m, nd.left_idx, true);
            R = build_expr(nodes, m + 1, j, nd.right_idx, false);
            return "(" + L + " + " + R + ")";
        } else {
            L = build_expr(nodes, i, m, nd.left_idx, false);
            R = build_expr(nodes, m + 1, j, nd.right_idx, false);
            return "(" + L + " - " + R + ")";
        }
    } else if (nd.op == '*') {
        L = build_expr(nodes, i, m, nd.left_idx, negated);
        R = build_expr(nodes, m + 1, j, nd.right_idx, false);
        return "(" + L + " * " + R + ")";
    } else if (nd.op == '/') {
        L = build_expr(nodes, i, m, nd.left_idx, negated);
        R = build_expr(nodes, m + 1, j, nd.right_idx, false);
        return "(" + L + " / " + R + ")";
    } else if (nd.op == '^') {
        L = build_expr(nodes, i, m, nd.left_idx, false);
        R = build_expr(nodes, m + 1, j, nd.right_idx, false);
        return negated ? ("(-" + L + "^" + R + ")") : ("(" + L + "^" + R + ")");
    } else { // 'P': L^(-R)
        L = build_expr(nodes, i, m, nd.left_idx, false);
        R = build_expr(nodes, m + 1, j, nd.right_idx, true);
        return negated ? ("(-" + L + "^" + R + ")") : ("(" + L + "^" + R + ")");
    }
}

static std::string reconstruct(u64 N, bool allow_frac_exp) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) { d[i] = tmp % 10; tmp /= 10; }

    std::vector<Node> nodes[6][6];
    for (int i = 0; i < 6; ++i) {
        nodes[i][i].push_back({{(u128)d[i], 1}, i, i, -1, -1, -1, '0'});
    }

    auto dedup = [](std::vector<Node>& v) {
        std::sort(v.begin(), v.end(), [](const Node& a, const Node& b) {
            return a.val < b.val;
        });
        v.erase(std::unique(v.begin(), v.end(), [](const Node& a, const Node& b) {
            return a.val == b.val;
        }), v.end());
    };

    for (int len = 2; len <= 5; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& cur = nodes[i][j];
            if (d[i] != 0) {
                u64 val = 0;
                for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                cur.push_back({{val, 1}, i, j, -1, -1, -1, '0'});
            }
            for (int m = i; m < j; ++m) {
                const auto& L = nodes[i][m];
                const auto& R = nodes[m + 1][j];
                Frac r, p[2];
                for (int li = 0; li < (int)L.size(); ++li) {
                    const auto& a = L[li].val;
                    for (int ri = 0; ri < (int)R.size(); ++ri) {
                        const auto& b = R[ri].val;
                        if (frac_add(a, b, r)) cur.push_back({r, i, j, m, li, ri, '+'});
                        if (frac_abs_diff(a, b, r)) {
                            // Check if a >= b
                            // Compare a.num * b.den >= b.num * a.den
                            u128 g = gcd128(a.den, b.den);
                            u128 t1 = a.num * (b.den / g);
                            u128 t2 = b.num * (a.den / g);
                            cur.push_back({r, i, j, m, li, ri, (t1 >= t2) ? '-' : 'D'});
                        }
                        if (frac_mul(a, b, r)) cur.push_back({r, i, j, m, li, ri, '*'});
                        if (frac_div(a, b, r)) cur.push_back({r, i, j, m, li, ri, '/'});
                        int pc = frac_pow(a, b, p, allow_frac_exp);
                        if (pc >= 1) cur.push_back({p[0], i, j, m, li, ri, '^'});
                        if (pc >= 2) cur.push_back({p[1], i, j, m, li, ri, 'P'});
                    }
                }
            }
            dedup(cur);
        }
    }

    Frac targetN = {N, 1};
    for (int m = 0; m < 5; ++m) {
        const auto& L = nodes[0][m];
        const auto& R = nodes[m + 1][5];
        Frac r, p[2];
        for (int li = 0; li < (int)L.size(); ++li) {
            const auto& a = L[li].val;
            for (int ri = 0; ri < (int)R.size(); ++ri) {
                const auto& b = R[ri].val;
                auto emit = [&](char op) {
                    nodes[0][5].push_back({targetN, 0, 5, m, li, ri, op});
                    return build_expr(nodes, 0, 5, 0, false);
                };
                if (frac_add(a, b, r) && r == targetN) return emit('+');
                if (frac_abs_diff(a, b, r) && r == targetN) {
                    u128 g = gcd128(a.den, b.den);
                    u128 t1 = a.num * (b.den / g);
                    u128 t2 = b.num * (a.den / g);
                    return emit((t1 >= t2) ? '-' : 'D');
                }
                if (frac_mul(a, b, r) && r == targetN) return emit('*');
                if (frac_div(a, b, r) && r == targetN) return emit('/');
                int pc = frac_pow(a, b, p, allow_frac_exp);
                if (pc >= 1 && p[0] == targetN) return emit('^');
                if (pc >= 2 && p[1] == targetN) return emit('P');
            }
        }
    }
    return "FAILED_RECONSTRUCT";
}


int run(bool allow_frac_exp, int nthreads, const std::string& out_file) {
    auto known = load_known_6digit();
    std::cout << "Loaded " << known.size() << " known 6-digit nice Friedman numbers.\n";
    std::cout << "Running 6-digit rational pass (allow_frac_exp="
              << (allow_frac_exp ? "true" : "false") << ", threads=" << nthreads << ")\n" << std::flush;

    std::atomic<u64> next_block{100000};
    constexpr u64 BLOCK = 1000;
    std::mutex mtx;
    std::vector<u64> found_all, found_new;

    auto worker = [&]() {
        std::vector<u64> local_all, local_new;
        while (true) {
            u64 start = next_block.fetch_add(BLOCK);
            if (start >= 1000000) break;
            u64 end = std::min<u64>(start + BLOCK, 1000000);
            for (u64 n = start; n < end; ++n) {
                if (is_nice_friedman(n, allow_frac_exp)) {
                    local_all.push_back(n);
                    if (!known.count(n)) local_new.push_back(n);
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        found_all.insert(found_all.end(), local_all.begin(), local_all.end());
        found_new.insert(found_new.end(), local_new.begin(), local_new.end());
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < nthreads; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    std::sort(found_all.begin(), found_all.end());
    std::sort(found_new.begin(), found_new.end());
    std::unordered_set<u64> found_set(found_all.begin(), found_all.end());
    std::vector<u64> missed;
    for (u64 k : known) if (!found_set.count(k)) missed.push_back(k);
    std::sort(missed.begin(), missed.end());

    std::cout << "Total found: " << found_all.size()
              << ", known missed: " << missed.size()
              << ", new: " << found_new.size() << "\n";
    for (u64 m : missed) std::cout << "  MISSED: " << m << "\n";
    for (u64 n : found_new) std::cout << "  NEW: " << n << " = " << reconstruct(n, allow_frac_exp) << "\n";
    if (!out_file.empty()) {
        std::ofstream of(out_file);
        for (u64 n : found_new) of << n << " = " << reconstruct(n, allow_frac_exp) << "\n";
    }
    return missed.empty() ? 0 : 1;
}

}  // namespace pass_rat

namespace pass_radical {

static bool rational_log(u64 A, u64 N, Frac& exp_out) {
    if (A <= 1 || N <= 1) return false;
    u64 g = A, u = 1;
    for (u64 k = 2; k <= 4; ++k) {
        u128 r;
        if (exact_kth_root(A, k, r)) { g = (u64)r; u = k; }
    }
    u64 tmp = N, v = 0;
    while (tmp % g == 0) { tmp /= g; v++; }
    if (tmp != 1) return false;
    exp_out = make_frac(v, u);
    return true;
}

static bool is_nice_friedman_radical_target(const int d[6], u64 N) {
    std::vector<Frac> S[6][6];
    std::vector<Radical> R[6][6];

    for (int i = 0; i < 6; ++i) S[i][i].push_back({(u128)d[i], 1});

    auto push_rad_or_frac = [](const Radical& rad, std::vector<Frac>& sdst, std::vector<Radical>& rdst) {
        Frac f;
        if (rad_to_frac(rad, f)) {
            sdst.push_back(f);
        } else {
            rdst.push_back(rad);
        }
    };

    for (int len = 2; len <= 4; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& curS = S[i][j];
            auto& curR = R[i][j];
            if (d[i] != 0) {
                u64 val = 0;
                for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                curS.push_back({val, 1});
            }

            for (int m = i; m < j; ++m) {
                // 1) Frac op Frac
                Frac fr, fp[2];
                for (const auto& a : S[i][m]) {
                    bool a_rad_ready = false;
                    Radical ra;
                    for (const auto& b : S[m + 1][j]) {
                        if (frac_add(a, b, fr)) curS.push_back(fr);
                        if (frac_abs_diff(a, b, fr)) curS.push_back(fr);
                        if (frac_mul(a, b, fr)) curS.push_back(fr);
                        if (frac_div(a, b, fr)) curS.push_back(fr);
                        int pc = frac_pow(a, b, fp);
                        if (pc > 0) {
                            for (int k = 0; k < pc; ++k) curS.push_back(fp[k]);
                        } else if (a.num > 0 && !(a.num == 1 && a.den == 1) && b.num > 0) {
                            // Irrational or u128-overflowing power!
                            if (!a_rad_ready) { ra = rad_from_frac(a); a_rad_ready = true; }
                            Radical r1, r2;
                            if (rad_pow_frac(ra, b, false, r1)) push_rad_or_frac(r1, curS, curR);
                            if (rad_pow_frac(ra, b, true, r2)) push_rad_or_frac(r2, curS, curR);
                        }
                    }
                }
                // 2) Frac (*, /) Radical
                if (!R[m + 1][j].empty()) {
                    for (const auto& a : S[i][m]) {
                        if (a.num == 0) { curS.push_back({0, 1}); continue; }
                        Radical ra = rad_from_frac(a);
                        for (const auto& rb : R[m + 1][j]) {
                            Radical r1, r2;
                            if (rad_mul_div(ra, rb, false, r1)) push_rad_or_frac(r1, curS, curR);
                            if (rad_mul_div(ra, rb, true, r2)) push_rad_or_frac(r2, curS, curR);
                        }
                    }
                }
                // 3) Radical (*, /, ^) Frac
                if (!R[i][m].empty()) {
                    for (const auto& b : S[m + 1][j]) {
                        if (b.num == 0) {
                            curS.push_back({0, 1}); // R * 0
                            curS.push_back({1, 1}); // R ^ 0
                            continue;
                        }
                        Radical rb = rad_from_frac(b);
                        for (const auto& ra : R[i][m]) {
                            Radical r1, r2, r3, r4;
                            if (rad_mul_div(ra, rb, false, r1)) push_rad_or_frac(r1, curS, curR);
                            if (rad_mul_div(ra, rb, true, r2)) push_rad_or_frac(r2, curS, curR);
                            if (rad_pow_frac(ra, b, false, r3)) push_rad_or_frac(r3, curS, curR);
                            if (rad_pow_frac(ra, b, true, r4)) push_rad_or_frac(r4, curS, curR);
                        }
                    }
                }
            }

            std::sort(curS.begin(), curS.end());
            curS.erase(std::unique(curS.begin(), curS.end()), curS.end());
            std::sort(curR.begin(), curR.end());
            curR.erase(std::unique(curR.begin(), curR.end()), curR.end());
        }
    }

    Frac targetN = {N, 1};
    Radical radN = rad_from_frac(targetN);

    auto check_frac_targets = [](const std::vector<Frac>& L, const std::vector<Frac>& RR,
                                 const Frac* tgts, int nt) -> bool {
        Frac r, p[2];
        for (const auto& a : L) {
            for (const auto& b : RR) {
                if (frac_add(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                if (frac_abs_diff(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                if (frac_mul(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                if (frac_div(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                int pc = frac_pow(a, b, p);
                for (int k = 0; k < pc; ++k) for (int t = 0; t < nt; ++t) if (p[k] == tgts[t]) return true;
            }
        }
        return false;
    };

    // k = 2: [0,2] op [3,5] == N
    if (check_frac_targets(S[0][2], S[3][5], &targetN, 1)) return true;
    // Rad[0][2] (*,/) Rad[3][5] == radN
    if (!R[0][2].empty() && !R[3][5].empty()) {
        Radical tmpR;
        for (const auto& a : R[0][2]) {
            for (const auto& b : R[3][5]) {
                if (rad_mul_div(a, b, false, tmpR) && tmpR == radN) return true;
                if (rad_mul_div(a, b, true, tmpR) && tmpR == radN) return true;
            }
        }
    }
    // Mixed S[0][2] (*,/) R[3][5] == radN and R[0][2] (*,/) S[3][5] == radN
    if (!R[3][5].empty()) {
        Radical tmpR;
        for (const auto& a : S[0][2]) {
            if (a.num == 0) continue;
            Radical ra = rad_from_frac(a);
            for (const auto& b : R[3][5]) {
                if (rad_mul_div(ra, b, false, tmpR) && tmpR == radN) return true;
                if (rad_mul_div(ra, b, true, tmpR) && tmpR == radN) return true;
            }
        }
    }
    if (!R[0][2].empty()) {
        Radical tmpR;
        for (const auto& b : S[3][5]) {
            if (b.num == 0) continue;
            Radical rb = rad_from_frac(b);
            for (const auto& a : R[0][2]) {
                if (rad_mul_div(a, rb, false, tmpR) && tmpR == radN) return true;
                if (rad_mul_div(a, rb, true, tmpR) && tmpR == radN) return true;
            }
        }
    }
    // Rad[0][2] ^ S[3][5] == radN
    if (!R[0][2].empty()) {
        Radical tmpR;
        for (const auto& a : R[0][2]) {
            for (const auto& b : S[3][5]) {
                if (b.num == 0) continue;
                if (rad_pow_frac(a, b, false, tmpR) && tmpR == radN) return true;
                if (rad_pow_frac(a, b, true, tmpR) && tmpR == radN) return true;
            }
        }
    }

    // k = 1: [0,1] op [2,5] == N
    if (check_frac_targets(S[0][1], S[2][5], &targetN, 1)) return true;

    // k = 3: [0,3] op [4,5] == N
    if (check_frac_targets(S[0][3], S[4][5], &targetN, 1)) return true;
    // Rad[0][3] ^ S[4][5] == radN
    if (!R[0][3].empty()) {
        Radical tmpR;
        for (const auto& a : R[0][3]) {
            for (const auto& b : S[4][5]) {
                if (b.num == 0) continue;
                if (rad_pow_frac(a, b, false, tmpR) && tmpR == radN) return true;
                if (rad_pow_frac(a, b, true, tmpR) && tmpR == radN) return true;
            }
        }
    }

    // Helper to check if a 5-digit interval [lo, hi] (hi = lo+4) can hit any Frac target
    // via Frac ops OR Radical ^ Frac ops!
    auto check_len5_frac = [&](int lo, int hi, const Frac* tgts, int nt) -> bool {
        if (d[lo] != 0) {
            u64 val = 0;
            for (int p = lo; p <= hi; ++p) val = val * 10 + d[p];
            Frac f = {val, 1};
            for (int t = 0; t < nt; ++t) if (f == tgts[t]) return true;
        }
        // Precompute Rad forms of positive non-zero targets
        std::vector<Radical> rad_tgts;
        for (int t = 0; t < nt; ++t) {
            if (tgts[t].num > 0) rad_tgts.push_back(rad_from_frac(tgts[t]));
        }
        for (int m = lo; m < hi; ++m) {
            if (check_frac_targets(S[lo][m], S[m + 1][hi], tgts, nt)) return true;
            if (!R[lo][m].empty()) {
                Radical tmpR;
                for (const auto& a : R[lo][m]) {
                    for (const auto& b : S[m + 1][hi]) {
                        if (b.num == 0) continue;
                        if (rad_pow_frac(a, b, false, tmpR)) {
                            for (const auto& rt : rad_tgts) if (tmpR == rt) return true;
                        }
                        if (rad_pow_frac(a, b, true, tmpR)) {
                            for (const auto& rt : rad_tgts) if (tmpR == rt) return true;
                        }
                    }
                }
            }
        }
        return false;
    };

    // k = 0: d[0] op [1,5] == N
    {
        Frac tgts[6];
        int nt = 0;
        u64 A = d[0];
        tgts[nt++] = {N - A, 1};
        tgts[nt++] = {N + A, 1};
        tgts[nt++] = make_frac(N, A);
        tgts[nt++] = make_frac(A, N);
        Frac e;
        if (rational_log(A, N, e)) tgts[nt++] = e;
        if (check_len5_frac(1, 5, tgts, nt)) return true;
    }

    // k = 4: [0,4] op d[5] == N
    {
        Frac tgts[8];
        int nt = 0;
        u64 B = d[5];
        bool need_rad_target = false;
        if (B == 0) {
            tgts[nt++] = {N, 1};
        } else {
            tgts[nt++] = {N - B, 1};
            tgts[nt++] = {N + B, 1};
            tgts[nt++] = make_frac(N, B);
            tgts[nt++] = {N * B, 1};
            if (B == 1) {
                tgts[nt++] = {N, 1};
                tgts[nt++] = {1, N};
            } else {
                u128 r;
                if (exact_kth_root(N, B, r)) {
                    tgts[nt++] = {r, 1};
                    tgts[nt++] = {1, r};
                } else {
                    need_rad_target = true;
                }
            }
        }
        if (check_len5_frac(0, 4, tgts, nt)) return true;

        // Also check if [0,4] can produce Rad(N)^(±1/B) (irrational root!)
        if (need_rad_target) {
            Radical rpos, rneg;
            Frac invB = {1, (u128)B};
            rad_pow_frac(radN, invB, false, rpos);
            rad_pow_frac(radN, invB, true, rneg);
            auto hit_rad = [&](const Radical& x) { return x == rpos || x == rneg; };

            Radical tmpR;
            for (int m = 0; m < 4; ++m) {
                // 1) S[0][m] ^ S[m+1][4] == rpos/rneg
                for (const auto& a : S[0][m]) {
                    if (a.num == 0 || (a.num == 1 && a.den == 1)) continue;
                    bool a_ready = false;
                    Radical ra;
                    for (const auto& b : S[m + 1][4]) {
                        if (b.num == 0 || b.den == 1) continue; // integer exp gives rational, not irrational rpos/rneg
                        if (!a_ready) { ra = rad_from_frac(a); a_ready = true; }
                        if (rad_pow_frac(ra, b, false, tmpR) && hit_rad(tmpR)) return true;
                        if (rad_pow_frac(ra, b, true, tmpR) && hit_rad(tmpR)) return true;
                    }
                }
                // 2) S[0][m] (*, /) R[m+1][4]
                if (!R[m + 1][4].empty()) {
                    for (const auto& a : S[0][m]) {
                        if (a.num == 0) continue;
                        Radical ra = rad_from_frac(a);
                        for (const auto& rb : R[m + 1][4]) {
                            if (rad_mul_div(ra, rb, false, tmpR) && hit_rad(tmpR)) return true;
                            if (rad_mul_div(ra, rb, true, tmpR) && hit_rad(tmpR)) return true;
                        }
                    }
                }
                // 3) R[0][m] (*, /, ^) S[m+1][4]
                if (!R[0][m].empty()) {
                    for (const auto& b : S[m + 1][4]) {
                        if (b.num == 0) continue;
                        Radical rb = rad_from_frac(b);
                        for (const auto& ra : R[0][m]) {
                            if (rad_mul_div(ra, rb, false, tmpR) && hit_rad(tmpR)) return true;
                            if (rad_mul_div(ra, rb, true, tmpR) && hit_rad(tmpR)) return true;
                            if (rad_pow_frac(ra, b, false, tmpR) && hit_rad(tmpR)) return true;
                            if (rad_pow_frac(ra, b, true, tmpR) && hit_rad(tmpR)) return true;
                        }
                    }
                }
            }
        }
    }

    return false;
}

static bool is_nice_friedman_radical(u64 N) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) { d[i] = tmp % 10; tmp /= 10; }
    return is_nice_friedman_radical_target(d, N);
}
struct RNode {
    bool is_rad;
    Frac fval;
    Radical rval;
    int i, j, m;
    bool left_is_rad, right_is_rad;
    int li, ri;
    char op; // '+', '-', 'D', '*', '/', '^', 'P'
};

static std::string build_rexpr(const std::vector<RNode> fN[6][6], const std::vector<RNode> rN[6][6],
                               int i, int j, bool is_rad, int idx, bool negated) {
    const RNode& nd = is_rad ? rN[i][j][idx] : fN[i][j][idx];
    if (nd.m == -1) {
        std::string s = std::to_string((u64)nd.fval.num);
        return negated ? ("-" + s) : s;
    }
    int m = nd.m;
    std::string L, R;
    if (nd.op == '+') {
        L = build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, negated);
        R = build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, false);
        return negated ? ("(" + L + " - " + R + ")") : ("(" + L + " + " + R + ")");
    } else if (nd.op == '-') {
        L = build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, negated);
        R = build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, false);
        return negated ? ("(" + L + " + " + R + ")") : ("(" + L + " - " + R + ")");
    } else if (nd.op == 'D') {
        L = build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, !negated);
        R = build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, false);
        return negated ? ("(" + L + " - " + R + ")") : ("(" + L + " + " + R + ")");
    } else if (nd.op == '*') {
        L = build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, negated);
        R = build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, false);
        return "(" + L + " * " + R + ")";
    } else if (nd.op == '/') {
        L = build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, negated);
        R = build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, false);
        return "(" + L + " / " + R + ")";
    } else if (nd.op == '^') {
        L = build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, false);
        R = build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, false);
        return negated ? ("(-" + L + "^" + R + ")") : ("(" + L + "^" + R + ")");
    } else { // 'P'
        L = build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, false);
        R = build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, true);
        return negated ? ("(-" + L + "^" + R + ")") : ("(" + L + "^" + R + ")");
    }
}

static std::string reconstruct_radical(u64 N) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) { d[i] = tmp % 10; tmp /= 10; }

    std::vector<RNode> fN[6][6], rN[6][6];
    for (int i = 0; i < 6; ++i) {
        fN[i][i].push_back({false, {(u128)d[i], 1}, {}, i, i, -1, false, false, -1, -1, '0'});
    }

    auto dedupF = [](std::vector<RNode>& v) {
        std::sort(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.fval < b.fval; });
        v.erase(std::unique(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.fval == b.fval; }), v.end());
    };
    auto dedupR = [](std::vector<RNode>& v) {
        std::sort(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.rval < b.rval; });
        v.erase(std::unique(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.rval == b.rval; }), v.end());
    };

    for (int len = 2; len <= 5; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& curF = fN[i][j];
            auto& curR = rN[i][j];
            if (d[i] != 0) {
                u64 val = 0;
                for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                curF.push_back({false, {val, 1}, {}, i, j, -1, false, false, -1, -1, '0'});
            }
            auto push_rf = [&](const Radical& rad, int m, bool lr, bool rr, int li, int ri, char op) {
                Frac f;
                if (rad_to_frac(rad, f)) {
                    curF.push_back({false, f, {}, i, j, m, lr, rr, li, ri, op});
                } else {
                    curR.push_back({true, {0, 1}, rad, i, j, m, lr, rr, li, ri, op});
                }
            };
            for (int m = i; m < j; ++m) {
                Frac fr, fp[2];
                for (int li = 0; li < (int)fN[i][m].size(); ++li) {
                    const auto& a = fN[i][m][li].fval;
                    bool a_ready = false;
                    Radical ra;
                    for (int ri = 0; ri < (int)fN[m + 1][j].size(); ++ri) {
                        const auto& b = fN[m + 1][j][ri].fval;
                        if (frac_add(a, b, fr)) curF.push_back({false, fr, {}, i, j, m, false, false, li, ri, '+'});
                        if (frac_abs_diff(a, b, fr)) {
                            u128 g = gcd128(a.den, b.den);
                            bool ge = a.num * (b.den / g) >= b.num * (a.den / g);
                            curF.push_back({false, fr, {}, i, j, m, false, false, li, ri, ge ? '-' : 'D'});
                        }
                        if (frac_mul(a, b, fr)) curF.push_back({false, fr, {}, i, j, m, false, false, li, ri, '*'});
                        if (frac_div(a, b, fr)) curF.push_back({false, fr, {}, i, j, m, false, false, li, ri, '/'});
                        int pc = frac_pow(a, b, fp);
                        if (pc >= 1) curF.push_back({false, fp[0], {}, i, j, m, false, false, li, ri, '^'});
                        if (pc >= 2) curF.push_back({false, fp[1], {}, i, j, m, false, false, li, ri, 'P'});
                        if (pc == 0 && a.num > 0 && !(a.num == 1 && a.den == 1) && b.num > 0) {
                            if (!a_ready) { ra = rad_from_frac(a); a_ready = true; }
                            Radical r1, r2;
                            if (rad_pow_frac(ra, b, false, r1)) push_rf(r1, m, false, false, li, ri, '^');
                            if (rad_pow_frac(ra, b, true, r2)) push_rf(r2, m, false, false, li, ri, 'P');
                        }
                    }
                }
                for (int li = 0; li < (int)fN[i][m].size(); ++li) {
                    const auto& a = fN[i][m][li].fval;
                    if (a.num == 0) continue;
                    Radical ra = rad_from_frac(a);
                    for (int ri = 0; ri < (int)rN[m + 1][j].size(); ++ri) {
                        const auto& rb = rN[m + 1][j][ri].rval;
                        Radical r1, r2;
                        if (rad_mul_div(ra, rb, false, r1)) push_rf(r1, m, false, true, li, ri, '*');
                        if (rad_mul_div(ra, rb, true, r2)) push_rf(r2, m, false, true, li, ri, '/');
                    }
                }
                for (int ri = 0; ri < (int)fN[m + 1][j].size(); ++ri) {
                    const auto& b = fN[m + 1][j][ri].fval;
                    if (b.num == 0) continue;
                    Radical rb = rad_from_frac(b);
                    for (int li = 0; li < (int)rN[i][m].size(); ++li) {
                        const auto& ra = rN[i][m][li].rval;
                        Radical r1, r2, r3, r4;
                        if (rad_mul_div(ra, rb, false, r1)) push_rf(r1, m, true, false, li, ri, '*');
                        if (rad_mul_div(ra, rb, true, r2)) push_rf(r2, m, true, false, li, ri, '/');
                        if (rad_pow_frac(ra, b, false, r3)) push_rf(r3, m, true, false, li, ri, '^');
                        if (rad_pow_frac(ra, b, true, r4)) push_rf(r4, m, true, false, li, ri, 'P');
                    }
                }
            }
            dedupF(curF);
            dedupR(curR);
        }
    }

    Frac targetN = {N, 1};
    Radical radN = rad_from_frac(targetN);
    auto emit = [&](int m, bool lr, bool rr, int li, int ri, char op) {
        fN[0][5].push_back({false, targetN, {}, 0, 5, m, lr, rr, li, ri, op});
        return build_rexpr(fN, rN, 0, 5, false, 0, false);
    };

    for (int m = 0; m < 5; ++m) {
        Frac fr, fp[2];
        for (int li = 0; li < (int)fN[0][m].size(); ++li) {
            const auto& a = fN[0][m][li].fval;
            for (int ri = 0; ri < (int)fN[m + 1][5].size(); ++ri) {
                const auto& b = fN[m + 1][5][ri].fval;
                if (frac_add(a, b, fr) && fr == targetN) return emit(m, false, false, li, ri, '+');
                if (frac_abs_diff(a, b, fr) && fr == targetN) {
                    u128 g = gcd128(a.den, b.den);
                    bool ge = a.num * (b.den / g) >= b.num * (a.den / g);
                    return emit(m, false, false, li, ri, ge ? '-' : 'D');
                }
                if (frac_mul(a, b, fr) && fr == targetN) return emit(m, false, false, li, ri, '*');
                if (frac_div(a, b, fr) && fr == targetN) return emit(m, false, false, li, ri, '/');
                int pc = frac_pow(a, b, fp);
                if (pc >= 1 && fp[0] == targetN) return emit(m, false, false, li, ri, '^');
                if (pc >= 2 && fp[1] == targetN) return emit(m, false, false, li, ri, 'P');
            }
        }
        Radical tmpR;
        for (int li = 0; li < (int)rN[0][m].size(); ++li) {
            for (int ri = 0; ri < (int)rN[m + 1][5].size(); ++ri) {
                if (rad_mul_div(rN[0][m][li].rval, rN[m + 1][5][ri].rval, false, tmpR) && tmpR == radN)
                    return emit(m, true, true, li, ri, '*');
                if (rad_mul_div(rN[0][m][li].rval, rN[m + 1][5][ri].rval, true, tmpR) && tmpR == radN)
                    return emit(m, true, true, li, ri, '/');
            }
        }
        for (int li = 0; li < (int)rN[0][m].size(); ++li) {
            for (int ri = 0; ri < (int)fN[m + 1][5].size(); ++ri) {
                const auto& b = fN[m + 1][5][ri].fval;
                if (b.num == 0) continue;
                if (rad_pow_frac(rN[0][m][li].rval, b, false, tmpR) && tmpR == radN)
                    return emit(m, true, false, li, ri, '^');
                if (rad_pow_frac(rN[0][m][li].rval, b, true, tmpR) && tmpR == radN)
                    return emit(m, true, false, li, ri, 'P');
            }
        }
    }
    return "FAILED_RECONSTRUCT";
}


int run_selftest() {
    struct TestCase { int d[6]; u64 target; const char* desc; };
    TestCase tests[] = {
        {{7,5,4,2,1,3}, 214375, "(7 * 5^(4/(2+1)))^3 = 214375"},
        {{2,3,4,3,6,0}, 390625, "((2+3)^(-4/3))^-6 + 0 = 390625"},
        {{2,1,2,8,5,2}, 512,    "2^(1/2) * 8^(5/2) = 512"},
        {{9,4,8,9,4,2}, 531441, "9^48 / 9^42 = 531441 (both > u128)"},
        {{9,4,2,9,3,6}, 531441, "9^42 / 9^36 = 531441 (mixed R/S)"},
        {{9,4,8,1,8,0}, 531441, "(9^48)^(1/8) + 0 = 531441"},
        {{5,3,1,2,4,0}, 1953125,"5^((3^(-1/2))^-4) + 0 = 1953125"},
    };
    bool ok = true;
    for (const auto& tc : tests) {
        bool res = is_nice_friedman_radical_target(tc.d, tc.target);
        std::cout << (res ? "[PASS] " : "[FAIL] ") << tc.desc << "\n";
        if (!res) ok = false;
    }
    return ok ? 0 : 1;
}

int run(int nthreads, const std::string& out_file) {
    auto known = load_known_6digit();
    std::cout << "Loaded " << known.size() << " known 6-digit nice Friedman numbers.\n";
    std::cout << "Running 6-digit multiplicative-radical pass, threads=" << nthreads << "\n" << std::flush;

    std::atomic<u64> next_block{100000};
    constexpr u64 BLOCK = 500;
    std::mutex mtx;
    std::vector<u64> found_all, found_new;

    auto worker = [&]() {
        std::vector<u64> local_all, local_new;
        while (true) {
            u64 start = next_block.fetch_add(BLOCK);
            if (start >= 1000000) break;
            u64 end = std::min<u64>(start + BLOCK, 1000000);
            for (u64 n = start; n < end; ++n) {
                if (is_nice_friedman_radical(n)) {
                    local_all.push_back(n);
                    if (!known.count(n)) local_new.push_back(n);
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        found_all.insert(found_all.end(), local_all.begin(), local_all.end());
        found_new.insert(found_new.end(), local_new.begin(), local_new.end());
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < nthreads; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    std::sort(found_all.begin(), found_all.end());
    std::sort(found_new.begin(), found_new.end());
    std::cout << "Total found: " << found_all.size() << ", new: " << found_new.size() << "\n";
    for (u64 n : found_new) std::cout << "  NEW: " << n << " = " << reconstruct_radical(n) << "\n";
    if (!out_file.empty()) {
        std::ofstream of(out_file);
        for (u64 n : found_new) of << n << " = " << reconstruct_radical(n) << "\n";
    }
    return 0;
}

}  // namespace pass_radical

namespace pass_variant {

static bool rational_log(u64 A, u64 N, Frac& exp_out) {
    if (A <= 1 || N <= 1) return false;
    u64 g = A, u = 1;
    for (u64 k = 2; k <= 4; ++k) { u128 r; if (exact_kth_root(A, k, r)) { g = (u64)r; u = k; } }
    u64 tmp = N, v = 0;
    while (tmp % g == 0) { tmp /= g; v++; }
    if (tmp != 1) return false;
    exp_out = make_frac(v, u);
    return true;
}

static bool solve_variant(u64 N, bool allow_00, bool allow_lead0) {
    int d[6]; u64 tmp = N;
    for (int i = 5; i >= 0; --i) { d[i] = tmp % 10; tmp /= 10; }
    std::vector<Frac> S[6][6];
    for (int i = 0; i < 6; ++i) S[i][i].push_back({(u128)d[i], 1});

    for (int len = 2; len <= 4; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& cur = S[i][j];
            if (allow_lead0 || d[i] != 0) {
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
                        int pc = frac_pow(a, b, p, true, allow_00);
                        for (int k = 0; k < pc; ++k) cur.push_back(p[k]);
                    }
                }
            }
            std::sort(cur.begin(), cur.end());
            cur.erase(std::unique(cur.begin(), cur.end()), cur.end());
        }
    }

    auto check = [&](const std::vector<Frac>& L, const std::vector<Frac>& R, const Frac* tgts, int nt) {
        Frac r, p[2];
        for (const auto& a : L) {
            for (const auto& b : R) {
                if (frac_add(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                if (frac_abs_diff(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                if (frac_mul(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                if (frac_div(a, b, r)) for (int t = 0; t < nt; ++t) if (r == tgts[t]) return true;
                int pc = frac_pow(a, b, p, true, allow_00);
                for (int k = 0; k < pc; ++k) for (int t = 0; t < nt; ++t) if (p[k] == tgts[t]) return true;
            }
        }
        return false;
    };

    Frac tN = {N, 1};
    if (check(S[0][2], S[3][5], &tN, 1)) return true;
    if (check(S[0][1], S[2][5], &tN, 1)) return true;
    if (check(S[0][3], S[4][5], &tN, 1)) return true;

    {
        Frac tgts[6]; int nt = 0; u64 A = d[0];
        tgts[nt++] = {N - A, 1}; tgts[nt++] = {N + A, 1};
        tgts[nt++] = make_frac(N, A); tgts[nt++] = make_frac(A, N);
        Frac e; if (rational_log(A, N, e)) tgts[nt++] = e;
        if (allow_lead0 || d[1] != 0) {
            u64 val = 0; for (int k = 1; k <= 5; ++k) val = val * 10 + d[k];
            for (int t = 0; t < nt; ++t) if (Frac{val, 1} == tgts[t]) return true;
        }
        for (int m = 1; m < 5; ++m) if (check(S[1][m], S[m + 1][5], tgts, nt)) return true;
    }
    {
        Frac tgts[8]; int nt = 0; u64 B = d[5];
        if (B == 0) { tgts[nt++] = {N, 1}; }
        else {
            tgts[nt++] = {N - B, 1}; tgts[nt++] = {N + B, 1};
            tgts[nt++] = make_frac(N, B); tgts[nt++] = {N * B, 1};
            if (B == 1) { tgts[nt++] = {N, 1}; tgts[nt++] = {1, N}; }
            else { u128 r; if (exact_kth_root(N, B, r)) { tgts[nt++] = {r, 1}; tgts[nt++] = {1, r}; } }
        }
        if (allow_lead0 || d[0] != 0) {
            u64 val = 0; for (int k = 0; k <= 4; ++k) val = val * 10 + d[k];
            for (int t = 0; t < nt; ++t) if (Frac{val, 1} == tgts[t]) return true;
        }
        for (int m = 0; m < 4; ++m) if (check(S[0][m], S[m + 1][4], tgts, nt)) return true;
    }
    return false;
}


int run(bool allow_00, bool allow_lead0, int nthreads) {
    auto known = load_known_6digit();
    std::atomic<u64> next_block{100000};
    std::mutex mtx;
    std::vector<u64> found_new;

    auto worker = [&]() {
        std::vector<u64> loc;
        while (true) {
            u64 s = next_block.fetch_add(1000);
            if (s >= 1000000) break;
            u64 e = std::min<u64>(s + 1000, 1000000);
            for (u64 n = s; n < e; ++n) {
                if (known.count(n)) continue;
                if (allow_lead0 && !allow_00) {
                    u64 t = n; bool has0 = false;
                    while (t) { if (t % 10 == 0) { has0 = true; break; } t /= 10; }
                    if (!has0) continue;
                }
                if (solve_variant(n, allow_00, allow_lead0)) loc.push_back(n);
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        found_new.insert(found_new.end(), loc.begin(), loc.end());
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    std::sort(found_new.begin(), found_new.end());
    std::cout << "Variant (allow_00=" << allow_00 << ", allow_lead0=" << allow_lead0
              << "): new count = " << found_new.size() << "\n";
    for (u64 x : found_new) std::cout << "  " << x << "\n";
    return 0;
}

}  // namespace pass_variant

int main(int argc, char** argv) {
    std::string mode = "frac";
    bool allow_00 = false, allow_lead0 = false;
    int nthreads = default_threads();
    std::string out_file;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--rat") mode = "rat";
        else if (a == "--frac") mode = "frac";
        else if (a == "--radical") mode = "radical";
        else if (a == "--selftest") mode = "selftest";
        else if (a == "--00") { mode = "variant"; allow_00 = true; }
        else if (a == "--lead0") { mode = "variant"; allow_lead0 = true; }
        else if (a == "--threads" && i + 1 < argc) nthreads = std::max(1, std::stoi(argv[++i]));
        else if (a == "--out" && i + 1 < argc) out_file = argv[++i];
        else if (a == "--help" || a == "-h") {
            std::cout << "Usage: nice_6digit [--rat | --frac | --radical | --selftest | --lead0 | --00] [--threads N] [--out FILE]\n";
            return 0;
        }
    }

    if (mode == "selftest") return pass_radical::run_selftest();
    if (mode == "rat") return pass_rat::run(false, nthreads, out_file);
    if (mode == "frac") return pass_rat::run(true, nthreads, out_file);
    if (mode == "radical") return pass_radical::run(nthreads, out_file);
    return pass_variant::run(allow_00, allow_lead0, nthreads);
}
