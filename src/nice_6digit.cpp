// 6-digit nice Friedman number solver (all 900,000 six-digit integers).
// Modes:
//   --rat       128-bit exact rationals with integer exponents
//   --frac      128-bit exact rationals with fractional exponents
//   --radical   Symbolic prime-factorized multiplicative radicals and huge powers
//   --selftest  Check radicals, large powers and rule variants
//   --lead0     Rule variant: allow leading zeros in concatenations
//   --00        Rule variant: allow 0^0 = 1
// Usage: nice_6digit [--rat | --frac | --radical | --selftest | --lead0 | --00] [--threads N] [--out FILE]

#include "common/cli.hpp"
#include "common/expression.hpp"
#include "common/frac.hpp"
#include "common/intervals.hpp"
#include "common/radical.hpp"

#include <algorithm>
#include <atomic>
#include <cstdlib>
#include <fstream>
#include <iostream>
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

// Invert the final operation when one side is a single digit. At most
// four arithmetic targets and two roots can occur.
struct Targets {
    Frac values[6];
    int count = 0;
    bool irrational_root = false;

    void add(Frac value) { values[count++] = value; }
};

Targets left_digit(u64 digit, u64 n, bool fractional) {
    Targets targets{};
    targets.add({n - digit, 1});
    targets.add({n + digit, 1});
    targets.add(make_frac(n, digit));
    targets.add(make_frac(digit, n));
    Frac exponent;
    if (digit_log(digit, n, exponent) && (fractional || exponent.den == 1)) targets.add(exponent);
    return targets;
}

Targets right_digit(u64 digit, u64 n) {
    Targets targets{};
    if (digit == 0) {
        targets.add({n, 1});
        return targets;
    }
    targets.add({n - digit, 1});
    targets.add({n + digit, 1});
    targets.add(make_frac(n, digit));
    targets.add({n * digit, 1});
    u128 root;
    if (exact_kth_root(n, digit, root)) {
        targets.add({root, 1});
        targets.add({1, root});
    } else {
        targets.irrational_root = true;
    }
    return targets;
}

namespace pass_rat {

struct Rules {
    bool fractional = true;
    bool zero_to_zero = false;
    bool leading_zero = false;
};

static inline void combine_into(const std::vector<Frac>& L, const std::vector<Frac>& R, Rules rules,
                                std::vector<Frac>& dst) {
    Frac r, p[2];
    for (const auto& a : L) {
        for (const auto& b : R) {
            if (frac_add(a, b, r)) dst.push_back(r);
            if (frac_abs_diff(a, b, r)) dst.push_back(r);
            if (frac_mul(a, b, r)) dst.push_back(r);
            if (frac_div(a, b, r)) dst.push_back(r);
            int pc = frac_pow(a, b, p, rules.fractional, rules.zero_to_zero);
            for (int i = 0; i < pc; ++i) dst.push_back(p[i]);
        }
    }
}

static inline bool check_hit_any(const std::vector<Frac>& L, const std::vector<Frac>& R, Rules rules,
                                 const Frac* targets, int ntargets) {
    auto matches = [&](const Frac& x) {
        return std::find(targets, targets + ntargets, x) != targets + ntargets;
    };
    for (const auto& a : L) {
        for (const auto& b : R) {
            Frac r, powers[2];
            if (frac_add(a, b, r) && matches(r)) return true;
            if (frac_abs_diff(a, b, r) && matches(r)) return true;
            if (frac_mul(a, b, r) && matches(r)) return true;
            if (frac_div(a, b, r) && matches(r)) return true;
            int count = frac_pow(a, b, powers, rules.fractional, rules.zero_to_zero);
            for (int i = 0; i < count; ++i)
                if (matches(powers[i])) return true;
        }
    }
    return false;
}

static bool is_nice_friedman(u64 N, Rules rules) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) {
        d[i] = tmp % 10;
        tmp /= 10;
    }

    std::vector<Frac> S[6][6];

    // Length 1
    for (int i = 0; i < 6; ++i) {
        S[i][i].push_back({static_cast<u128>(d[i]), 1});
    }

    // Lengths 2, 3, 4
    for (int len = 2; len <= 4; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& cur = S[i][j];
            if (len == 2) cur.reserve(10);
            else if (len == 3) cur.reserve(100);
            else cur.reserve(1500);

            if (rules.leading_zero || d[i] != 0) {
                u64 val = 0;
                for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                cur.push_back({val, 1});
            }

            for (int m = i; m < j; ++m) {
                combine_into(S[i][m], S[m + 1][j], rules, cur);
            }
            std::sort(cur.begin(), cur.end());
            cur.erase(std::unique(cur.begin(), cur.end()), cur.end());
        }
    }

    Frac targetN = {N, 1};

    // Split k = 2: [0,2] op [3,5] == N
    if (check_hit_any(S[0][2], S[3][5], rules, &targetN, 1)) return true;
    // Split k = 1: [0,1] op [2,5] == N
    if (check_hit_any(S[0][1], S[2][5], rules, &targetN, 1)) return true;
    // Split k = 3: [0,3] op [4,5] == N
    if (check_hit_any(S[0][3], S[4][5], rules, &targetN, 1)) return true;

    auto check_five = [&](int lo, int hi, const Targets& targets) {
        if (rules.leading_zero || d[lo] != 0) {
            u64 value = 0;
            for (int k = lo; k <= hi; ++k) value = value * 10 + d[k];
            for (int i = 0; i < targets.count; ++i) {
                if (targets.values[i] == Frac{value, 1}) return true;
            }
        }
        for (int m = lo; m < hi; ++m) {
            if (check_hit_any(S[lo][m], S[m + 1][hi], rules, targets.values, targets.count)) return true;
        }
        return false;
    };
    return check_five(1, 5, left_digit(d[0], N, rules.fractional)) || check_five(0, 4, right_digit(d[5], N));
}

struct Node {
    Frac val;
    int m; // if m == -1, leaf concat; else combine [i,m] and [m+1,j]
    int left_idx, right_idx;
    char op; // '+', '-', 'D' (R-L), '*', '/', '^', 'P' (L^(-R))
};

static std::string build_expr(const std::vector<Node> nodes[6][6], int i, int j, int idx, bool negated) {
    const Node& nd = nodes[i][j][idx];
    if (nd.m == -1) {
        std::string s = std::to_string(static_cast<u64>(nd.val.num));
        return negated ? ("-" + s) : s;
    }
    int m = nd.m;
    return render_binary(
        nd.op, negated, [&](bool neg) { return build_expr(nodes, i, m, nd.left_idx, neg); },
        [&](bool neg) { return build_expr(nodes, m + 1, j, nd.right_idx, neg); });
}

static std::string reconstruct(u64 N, bool allow_frac_exp) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) {
        d[i] = tmp % 10;
        tmp /= 10;
    }

    std::vector<Node> nodes[6][6];
    for (int i = 0; i < 6; ++i) {
        nodes[i][i].push_back({{static_cast<u128>(d[i]), 1}, -1, -1, -1, '0'});
    }

    auto dedup = [](std::vector<Node>& v) {
        std::sort(v.begin(), v.end(), [](const Node& a, const Node& b) { return a.val < b.val; });
        v.erase(std::unique(v.begin(), v.end(), [](const Node& a, const Node& b) { return a.val == b.val; }),
                v.end());
    };

    for (int len = 2; len <= 5; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& cur = nodes[i][j];
            if (d[i] != 0) {
                u64 val = 0;
                for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                cur.push_back({{val, 1}, -1, -1, -1, '0'});
            }
            for (int m = i; m < j; ++m) {
                const auto& L = nodes[i][m];
                const auto& R = nodes[m + 1][j];
                Frac r, p[2];
                for (int li = 0; li < static_cast<int>(L.size()); ++li) {
                    const auto& a = L[li].val;
                    for (int ri = 0; ri < static_cast<int>(R.size()); ++ri) {
                        const auto& b = R[ri].val;
                        if (frac_add(a, b, r)) cur.push_back({r, m, li, ri, '+'});
                        bool ge;
                        if (frac_abs_diff(a, b, r, ge)) cur.push_back({r, m, li, ri, ge ? '-' : 'D'});
                        if (frac_mul(a, b, r)) cur.push_back({r, m, li, ri, '*'});
                        if (frac_div(a, b, r)) cur.push_back({r, m, li, ri, '/'});
                        int pc = frac_pow(a, b, p, allow_frac_exp);
                        if (pc >= 1) cur.push_back({p[0], m, li, ri, '^'});
                        if (pc >= 2) cur.push_back({p[1], m, li, ri, 'P'});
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
        for (int li = 0; li < static_cast<int>(L.size()); ++li) {
            const auto& a = L[li].val;
            for (int ri = 0; ri < static_cast<int>(R.size()); ++ri) {
                const auto& b = R[ri].val;
                auto emit = [&](char op) {
                    nodes[0][5].push_back({targetN, m, li, ri, op});
                    return build_expr(nodes, 0, 5, 0, false);
                };
                if (frac_add(a, b, r) && r == targetN) return emit('+');
                bool ge;
                if (frac_abs_diff(a, b, r, ge) && r == targetN) return emit(ge ? '-' : 'D');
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

} // namespace pass_rat

namespace pass_radical {

static bool is_nice_friedman_radical_target(const int d[6], u64 N) {
    std::vector<Frac> S[6][6];
    std::vector<Radical> R[6][6];

    build_radical_tables(d, S, R);

    Frac targetN = {N, 1};
    Radical radN = rad_from_frac(targetN);

    // k = 2: [0,2] op [3,5] == N
    if (pass_rat::check_hit_any(S[0][2], S[3][5], {}, &targetN, 1)) return true;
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
    if (pass_rat::check_hit_any(S[0][1], S[2][5], {}, &targetN, 1)) return true;

    // k = 3: [0,3] op [4,5] == N
    if (pass_rat::check_hit_any(S[0][3], S[4][5], {}, &targetN, 1)) return true;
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

    // A rational target can also arise by raising a radical to a rational power.
    auto check_len5_frac = [&](int lo, int hi, const Frac* tgts, int nt) -> bool {
        if (d[lo] != 0) {
            u64 val = 0;
            for (int p = lo; p <= hi; ++p) val = val * 10 + d[p];
            Frac f = {val, 1};
            for (int t = 0; t < nt; ++t)
                if (f == tgts[t]) return true;
        }
        // Convert the positive targets once for all splits.
        std::vector<Radical> rad_tgts;
        for (int t = 0; t < nt; ++t) {
            if (tgts[t].num > 0) rad_tgts.push_back(rad_from_frac(tgts[t]));
        }
        for (int m = lo; m < hi; ++m) {
            if (pass_rat::check_hit_any(S[lo][m], S[m + 1][hi], {}, tgts, nt)) return true;
            if (!R[lo][m].empty()) {
                Radical tmpR;
                for (const auto& a : R[lo][m]) {
                    for (const auto& b : S[m + 1][hi]) {
                        if (b.num == 0) continue;
                        if (rad_pow_frac(a, b, false, tmpR)) {
                            for (const auto& rt : rad_tgts)
                                if (tmpR == rt) return true;
                        }
                        if (rad_pow_frac(a, b, true, tmpR)) {
                            for (const auto& rt : rad_tgts)
                                if (tmpR == rt) return true;
                        }
                    }
                }
            }
        }
        return false;
    };

    const auto left = left_digit(d[0], N, true);
    if (check_len5_frac(1, 5, left.values, left.count)) return true;
    const auto right = right_digit(d[5], N);
    if (check_len5_frac(0, 4, right.values, right.count)) return true;

    // Check both signs of the exponent when the root is irrational.
    if (right.irrational_root) {
        Radical rpos, rneg;
        Frac invB = {1, static_cast<u128>(d[5])};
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
                    if (b.num == 0 || b.den == 1)
                        continue; // integer exp gives rational, not irrational rpos/rneg
                    if (!a_ready) {
                        ra = rad_from_frac(a);
                        a_ready = true;
                    }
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

    return false;
}

static bool is_nice_friedman_radical(u64 N) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) {
        d[i] = tmp % 10;
        tmp /= 10;
    }
    return is_nice_friedman_radical_target(d, N);
}

struct RNode {
    Frac fval;
    Radical rval;
    int m;
    bool left_is_rad, right_is_rad;
    int li, ri;
    char op; // '+', '-', 'D', '*', '/', '^', 'P'
};

static std::string build_rexpr(const std::vector<RNode> fN[6][6], const std::vector<RNode> rN[6][6], int i,
                               int j, bool is_rad, int idx, bool negated) {
    const RNode& nd = is_rad ? rN[i][j][idx] : fN[i][j][idx];
    if (nd.m == -1) {
        std::string s = std::to_string(static_cast<u64>(nd.fval.num));
        return negated ? ("-" + s) : s;
    }
    int m = nd.m;
    return render_binary(
        nd.op, negated, [&](bool neg) { return build_rexpr(fN, rN, i, m, nd.left_is_rad, nd.li, neg); },
        [&](bool neg) { return build_rexpr(fN, rN, m + 1, j, nd.right_is_rad, nd.ri, neg); });
}

static std::string reconstruct_radical(u64 N) {
    int d[6];
    u64 tmp = N;
    for (int i = 5; i >= 0; --i) {
        d[i] = tmp % 10;
        tmp /= 10;
    }

    std::vector<RNode> fN[6][6], rN[6][6];
    for (int i = 0; i < 6; ++i) {
        fN[i][i].push_back({{static_cast<u128>(d[i]), 1}, {}, -1, false, false, -1, -1, '0'});
    }

    auto dedupF = [](std::vector<RNode>& v) {
        std::sort(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.fval < b.fval; });
        v.erase(
            std::unique(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.fval == b.fval; }),
            v.end());
    };
    auto dedupR = [](std::vector<RNode>& v) {
        std::sort(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.rval < b.rval; });
        v.erase(
            std::unique(v.begin(), v.end(), [](const RNode& a, const RNode& b) { return a.rval == b.rval; }),
            v.end());
    };

    for (int len = 2; len <= 5; ++len) {
        for (int i = 0; i + len <= 6; ++i) {
            int j = i + len - 1;
            auto& curF = fN[i][j];
            auto& curR = rN[i][j];
            if (d[i] != 0) {
                u64 val = 0;
                for (int k = i; k <= j; ++k) val = val * 10 + d[k];
                curF.push_back({{val, 1}, {}, -1, false, false, -1, -1, '0'});
            }
            auto push_rf = [&](const Radical& rad, int m, bool lr, bool rr, int li, int ri, char op) {
                Frac f;
                if (rad_to_frac(rad, f)) {
                    curF.push_back({f, {}, m, lr, rr, li, ri, op});
                } else {
                    curR.push_back({{0, 1}, rad, m, lr, rr, li, ri, op});
                }
            };
            for (int m = i; m < j; ++m) {
                Frac fr, fp[2];
                for (int li = 0; li < static_cast<int>(fN[i][m].size()); ++li) {
                    const auto& a = fN[i][m][li].fval;
                    bool a_ready = false;
                    Radical ra;
                    for (int ri = 0; ri < static_cast<int>(fN[m + 1][j].size()); ++ri) {
                        const auto& b = fN[m + 1][j][ri].fval;
                        if (frac_add(a, b, fr)) curF.push_back({fr, {}, m, false, false, li, ri, '+'});
                        bool ge;
                        if (frac_abs_diff(a, b, fr, ge)) {
                            curF.push_back({fr, {}, m, false, false, li, ri, ge ? '-' : 'D'});
                        }
                        if (frac_mul(a, b, fr)) curF.push_back({fr, {}, m, false, false, li, ri, '*'});
                        if (frac_div(a, b, fr)) curF.push_back({fr, {}, m, false, false, li, ri, '/'});
                        int pc = frac_pow(a, b, fp);
                        if (pc >= 1) curF.push_back({fp[0], {}, m, false, false, li, ri, '^'});
                        if (pc >= 2) curF.push_back({fp[1], {}, m, false, false, li, ri, 'P'});
                        if (pc == 0 && a.num > 0 && !(a.num == 1 && a.den == 1) && b.num > 0) {
                            if (!a_ready) {
                                ra = rad_from_frac(a);
                                a_ready = true;
                            }
                            Radical r1, r2;
                            if (rad_pow_frac(ra, b, false, r1)) push_rf(r1, m, false, false, li, ri, '^');
                            if (rad_pow_frac(ra, b, true, r2)) push_rf(r2, m, false, false, li, ri, 'P');
                        }
                    }
                }
                for (int li = 0; li < static_cast<int>(fN[i][m].size()); ++li) {
                    const auto& a = fN[i][m][li].fval;
                    if (a.num == 0) continue;
                    Radical ra = rad_from_frac(a);
                    for (int ri = 0; ri < static_cast<int>(rN[m + 1][j].size()); ++ri) {
                        const auto& rb = rN[m + 1][j][ri].rval;
                        Radical r1, r2;
                        if (rad_mul_div(ra, rb, false, r1)) push_rf(r1, m, false, true, li, ri, '*');
                        if (rad_mul_div(ra, rb, true, r2)) push_rf(r2, m, false, true, li, ri, '/');
                    }
                }
                for (int ri = 0; ri < static_cast<int>(fN[m + 1][j].size()); ++ri) {
                    const auto& b = fN[m + 1][j][ri].fval;
                    if (b.num == 0) continue;
                    Radical rb = rad_from_frac(b);
                    for (int li = 0; li < static_cast<int>(rN[i][m].size()); ++li) {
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
        fN[0][5].push_back({targetN, {}, m, lr, rr, li, ri, op});
        return build_rexpr(fN, rN, 0, 5, false, 0, false);
    };

    for (int m = 0; m < 5; ++m) {
        Frac fr, fp[2];
        for (int li = 0; li < static_cast<int>(fN[0][m].size()); ++li) {
            const auto& a = fN[0][m][li].fval;
            for (int ri = 0; ri < static_cast<int>(fN[m + 1][5].size()); ++ri) {
                const auto& b = fN[m + 1][5][ri].fval;
                if (frac_add(a, b, fr) && fr == targetN) return emit(m, false, false, li, ri, '+');
                bool ge;
                if (frac_abs_diff(a, b, fr, ge) && fr == targetN) {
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
        for (int li = 0; li < static_cast<int>(rN[0][m].size()); ++li) {
            for (int ri = 0; ri < static_cast<int>(rN[m + 1][5].size()); ++ri) {
                if (rad_mul_div(rN[0][m][li].rval, rN[m + 1][5][ri].rval, false, tmpR) && tmpR == radN)
                    return emit(m, true, true, li, ri, '*');
                if (rad_mul_div(rN[0][m][li].rval, rN[m + 1][5][ri].rval, true, tmpR) && tmpR == radN)
                    return emit(m, true, true, li, ri, '/');
            }
        }
        for (int li = 0; li < static_cast<int>(rN[0][m].size()); ++li) {
            for (int ri = 0; ri < static_cast<int>(fN[m + 1][5].size()); ++ri) {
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
    struct TestCase {
        int d[6];
        u64 target;
        const char* desc;
    };
    TestCase tests[] = {
        {{7, 5, 4, 2, 1, 3}, 214375, "(7 * 5^(4/(2+1)))^3 = 214375"},
        {{2, 3, 4, 3, 6, 0}, 390625, "((2+3)^(-4/3))^-6 + 0 = 390625"},
        {{2, 1, 2, 8, 5, 2}, 512, "2^(1/2) * 8^(5/2) = 512"},
        {{9, 4, 8, 9, 4, 2}, 531441, "9^48 / 9^42 = 531441 (both > u128)"},
        {{9, 4, 2, 9, 3, 6}, 531441, "9^42 / 9^36 = 531441 (mixed R/S)"},
        {{9, 4, 8, 1, 8, 0}, 531441, "(9^48)^(1/8) + 0 = 531441"},
        {{5, 3, 1, 2, 4, 0}, 1953125, "5^((3^(-1/2))^-4) + 0 = 1953125"},
    };
    bool ok = true;
    for (const auto& tc : tests) {
        bool res = is_nice_friedman_radical_target(tc.d, tc.target);
        std::cout << (res ? "[PASS] " : "[FAIL] ") << tc.desc << "\n";
        if (!res) ok = false;
    }
    bool variant = !pass_rat::is_nice_friedman(470600, {})
                   && !pass_rat::is_nice_friedman(470600, {.leading_zero = true})
                   && pass_rat::is_nice_friedman(470600, {.zero_to_zero = true});
    std::cout << (variant ? "[PASS] " : "[FAIL] ") << "470600 requires the 0^0 rule\n";
    return ok && variant ? 0 : 1;
}

} // namespace pass_radical

template <class Match> std::vector<u64> search(int nthreads, Match matches) {
    std::atomic<u64> next{100000};
    constexpr u64 block = 500;
    constexpr u64 limit = 1000000;
    std::vector<std::vector<u64>> hits(nthreads);
    std::vector<std::thread> workers;
    for (int i = 0; i < nthreads; ++i) {
        workers.emplace_back([&, i] {
            for (u64 start = next.fetch_add(block); start < limit; start = next.fetch_add(block)) {
                for (u64 n = start; n < std::min(start + block, limit); ++n) {
                    if (matches(n)) hits[i].push_back(n);
                }
            }
        });
    }
    for (auto& worker : workers) worker.join();

    std::vector<u64> found;
    for (const auto& local : hits) found.insert(found.end(), local.begin(), local.end());
    std::sort(found.begin(), found.end());
    return found;
}

int run_variant(bool allow_00, bool allow_lead0, int nthreads) {
    const auto known = load_known_6digit();
    const pass_rat::Rules rules{.zero_to_zero = allow_00, .leading_zero = allow_lead0};
    auto found = search(nthreads, [&](u64 n) {
        if (known.contains(n)) return false;
        if (!allow_00) {
            // Leading zeros can only change a number that contains a zero.
            u64 t = n;
            while (t % 10 != 0) t /= 10;
            if (t == 0) return false;
        }
        return pass_rat::is_nice_friedman(n, rules);
    });
    std::cout << "Variant (allow_00=" << allow_00 << ", allow_lead0=" << allow_lead0
              << "): new count = " << found.size() << "\n";
    for (u64 n : found) std::cout << "  " << n << "\n";
    return 0;
}

int run(const std::string& mode, int nthreads, const std::string& out_file) {
    const auto known = load_known_6digit();
    const bool radical = mode == "radical";
    const bool fractional = mode == "frac";
    std::cout << "Loaded " << known.size() << " known 6-digit nice Friedman numbers.\n"
              << "Running 6-digit search, mode=" << mode << ", threads=" << nthreads << "\n"
              << std::flush;
    auto found = search(nthreads, [&](u64 n) {
        return radical ? pass_radical::is_nice_friedman_radical(n)
                       : pass_rat::is_nice_friedman(n, {.fractional = fractional});
    });

    std::vector<u64> missed, added;
    for (u64 n : known) {
        if (!std::binary_search(found.begin(), found.end(), n)) missed.push_back(n);
    }
    for (u64 n : found)
        if (!known.contains(n)) added.push_back(n);
    std::sort(missed.begin(), missed.end());
    std::cout << "Total found: " << found.size() << ", known missed: " << missed.size()
              << ", new: " << added.size() << "\n";
    for (u64 n : missed) std::cout << "  MISSED: " << n << "\n";
    std::ofstream output;
    if (!out_file.empty()) {
        output.open(out_file);
        if (!output) {
            std::cerr << "Cannot open " << out_file << "\n";
            return 1;
        }
    }
    for (u64 n : added) {
        auto expression = radical ? pass_radical::reconstruct_radical(n) : pass_rat::reconstruct(n, fractional);
        std::cout << "  NEW: " << n << " = " << expression << "\n";
        if (output.is_open()) output << n << " = " << expression << "\n";
    }
    return missed.empty() ? 0 : 1;
}

} // namespace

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
        else if (a == "--00") {
            mode = "variant";
            allow_00 = true;
        } else if (a == "--lead0") {
            mode = "variant";
            allow_lead0 = true;
        } else if (a == "--threads" && i + 1 < argc) nthreads = positive_int(a, argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_file = argv[++i];
        else if (a == "--help" || a == "-h") {
            std::cout << "Usage: nice_6digit [--rat | --frac | --radical | --selftest | --lead0 | --00] "
                         "[--threads N] [--out FILE]\n";
            return 0;
        } else {
            std::cerr << "Unknown option or missing value: " << a << "\n";
            return 1;
        }
    }

    if (mode == "selftest") return pass_radical::run_selftest();
    if (mode == "variant") return run_variant(allow_00, allow_lead0, nthreads);
    return run(mode, nthreads, out_file);
}
