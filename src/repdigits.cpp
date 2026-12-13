// Base-10 repdigit Friedman number solver (centroid-peeled meet-in-the-middle).
// Searches all expressions within 128-bit exact rationals for R(d, n) = d..d.
// Usage: repdigits [--d 1..9] [--maxk K] [--maxn N]

#include "common/frac.hpp"

#include <algorithm>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace fn;

namespace {

std::mutex g_io_mtx;
constexpr int RECORD[10] = {0, 11, 14, 9, 15, 10, 16, 14, 14, 8};

u128 make_repdigit(int d, int n) {
    u128 v = 0;
    for (int i = 0; i < n; ++i) v = v * 10 + d;
    return v;
}

struct Entry {
    Frac val;
    int cost;
    int li, ri;
    char op;
};

std::string expr_of(const std::vector<Entry>& pool, int idx, bool neg = false) {
    const Entry& e = pool[idx];
    if (e.li == -1) {
        std::string s = u128_str(e.val.num);
        return neg ? ("-" + s) : s;
    }
    if (e.op == '+') {
        std::string L = expr_of(pool, e.li, neg);
        std::string R = expr_of(pool, e.ri, false);
        return neg ? ("(" + L + " - " + R + ")") : ("(" + L + " + " + R + ")");
    }
    if (e.op == '-') {
        std::string L = expr_of(pool, e.li, neg);
        std::string R = expr_of(pool, e.ri, false);
        return neg ? ("(" + L + " + " + R + ")") : ("(" + L + " - " + R + ")");
    }
    if (e.op == 'D') {
        std::string L = expr_of(pool, e.li, !neg);
        std::string R = expr_of(pool, e.ri, false);
        return neg ? ("(" + L + " - " + R + ")") : ("(" + L + " + " + R + ")");
    }
    if (e.op == '*') return "(" + expr_of(pool, e.li, neg) + " * " + expr_of(pool, e.ri, false) + ")";
    if (e.op == '/') return "(" + expr_of(pool, e.li, neg) + " / " + expr_of(pool, e.ri, false) + ")";
    if (e.op == '^') {
        std::string s = "(" + expr_of(pool, e.li, false) + "^" + expr_of(pool, e.ri, false) + ")";
        return neg ? ("-(" + s + ")") : s;
    }
    std::string s = "(" + expr_of(pool, e.li, false) + "^" + expr_of(pool, e.ri, true) + ")";
    return neg ? ("-(" + s + ")") : s;
}

struct RepdigitSolver {
    int d;
    int max_k;
    std::vector<Entry> pool;
    std::unordered_map<Frac, int, FracHash> best;
    std::vector<std::vector<int>> by_cost;

    RepdigitSolver(int digit, int mk) : d(digit), max_k(mk), by_cost(mk + 1) {}

    void build() {
        pool.reserve(600000);
        best.reserve(600000);
        auto add_entry = [&](const Frac& f, int cost, int li, int ri, char op) {
            if (best.find(f) != best.end()) return;
            int idx = static_cast<int>(pool.size());
            pool.push_back({f, cost, li, ri, op});
            best.emplace(f, idx);
            by_cost[cost].push_back(idx);
        };

        for (int k = 1; k <= max_k; ++k) {
            add_entry({make_repdigit(d, k), 1}, k, -1, -1, '0');
            for (int a = 1; a < k; ++a) {
                int b = k - a;
                for (int li : by_cost[a]) {
                    const Frac fv = pool[li].val;
                    for (int ri : by_cost[b]) {
                        const Frac gv = pool[ri].val;
                        Frac r, p[2];
                        bool ge;
                        if (a <= b) {
                            if (frac_add(fv, gv, r)) add_entry(r, k, li, ri, '+');
                            if (frac_mul(fv, gv, r)) add_entry(r, k, li, ri, '*');
                            if (frac_abs_diff(fv, gv, r, ge)) add_entry(r, k, li, ri, ge ? '-' : 'D');
                        }
                        if (frac_div(fv, gv, r)) add_entry(r, k, li, ri, '/');
                        int pc = frac_pow(fv, gv, p);
                        if (pc >= 1) add_entry(p[0], k, li, ri, '^');
                        if (pc >= 2) add_entry(p[1], k, li, ri, 'P');
                    }
                }
            }
            std::lock_guard<std::mutex> lk(g_io_mtx);
            std::cout << "  [d=" << d << "] k=" << k << ": new=" << by_cost[k].size()
                      << ", total=" << pool.size() << "\n" << std::flush;
        }
    }

    int lookup(const Frac& f, int& idx_out) const {
        auto it = best.find(f);
        if (it == best.end()) return 999;
        idx_out = it->second;
        return pool[idx_out].cost;
    }

    bool check_2way(const Frac& target, int budget, int& used_out, std::string& expr_out,
                    bool forbid_trivial_leaf = false) const {
        int idx = -1;
        int c0 = lookup(target, idx);
        if (c0 <= budget && !(forbid_trivial_leaf && pool[idx].li == -1)) {
            used_out = c0;
            expr_out = expr_of(pool, idx);
            return true;
        }
        if (budget > 2 * max_k) return false;

        if (target.num > 0 && !(target.num == 1 && target.den == 1)) {
            Frac G;
            u64 k;
            minimal_base_power(target, G, k);
            Frac cur = {1, 1};
            for (u64 u = 1; u <= 127; ++u) {
                Frac next;
                if (!frac_mul(cur, G, next)) break;
                cur = next;
                Frac E = make_frac(k, u);
                int ei = -1, cE = lookup(E, ei);
                if (cE < budget) {
                    int ai = -1;
                    int cA = lookup(cur, ai);
                    if (cA + cE <= budget) {
                        used_out = cA + cE;
                        expr_out = "(" + expr_of(pool, ai) + "^" + expr_of(pool, ei) + ")";
                        return true;
                    }
                    int cAi = lookup({cur.den, cur.num}, ai);
                    if (cAi + cE <= budget) {
                        used_out = cAi + cE;
                        expr_out = "(" + expr_of(pool, ai) + "^" + expr_of(pool, ei, true) + ")";
                        return true;
                    }
                }
            }
        }

        int half = std::min(max_k, budget / 2);
        for (int ca = 1; ca <= half; ++ca) {
            int rem = std::min(max_k, budget - ca);
            for (int ai : by_cost[ca]) {
                const Frac& a = pool[ai].val;
                Frac need;
                int bi = -1;
                bool ge = false;
                if (frac_abs_diff(target, a, need, ge) && lookup(need, bi) <= rem) {
                    used_out = ca + pool[bi].cost;
                    expr_out = "(" + expr_of(pool, ai) + (ge ? " + " : " - ") + expr_of(pool, bi) + ")";
                    return true;
                }
                if (frac_add(target, a, need) && lookup(need, bi) <= rem) {
                    used_out = ca + pool[bi].cost;
                    expr_out = "(-" + expr_of(pool, ai) + " + " + expr_of(pool, bi) + ")";
                    return true;
                }
                if (a.num > 0) {
                    if (frac_div(target, a, need) && lookup(need, bi) <= rem) {
                        used_out = ca + pool[bi].cost;
                        expr_out = "(" + expr_of(pool, ai) + " * " + expr_of(pool, bi) + ")";
                        return true;
                    }
                    if (target.num > 0 && frac_div(a, target, need) && lookup(need, bi) <= rem) {
                        used_out = ca + pool[bi].cost;
                        expr_out = "(" + expr_of(pool, ai) + " / " + expr_of(pool, bi) + ")";
                        return true;
                    }
                    if (frac_mul(target, a, need) && lookup(need, bi) <= rem) {
                        used_out = ca + pool[bi].cost;
                        expr_out = "(" + expr_of(pool, bi) + " / " + expr_of(pool, ai) + ")";
                        return true;
                    }
                }
            }
        }
        return false;
    }

    // Exhaustive centroid-peeled search for n <= 2 * max_k.
    bool solve(const Frac& target, int budget, int& used_out, std::string& expr_out,
               bool is_root = false) const {
        if (check_2way(target, budget, used_out, expr_out, is_root)) return true;
        int max_peel = budget - max_k - 1;
        if (max_peel <= 0) return false;

        int lim = std::min(max_peel, max_k);
        for (int cX = 1; cX <= lim; ++cX) {
            int rem = budget - cX;
            for (int xi : by_cost[cX]) {
                const Frac& x = pool[xi].val;
                Frac y;
                bool ge = false;
                int sub_used = 0;
                std::string sub_expr;

                if (frac_abs_diff(target, x, y, ge) && solve(y, rem, sub_used, sub_expr)) {
                    used_out = cX + sub_used;
                    expr_out = "(" + expr_of(pool, xi) + (ge ? " + " : " - ") + sub_expr + ")";
                    return true;
                }
                if (frac_add(target, x, y) && solve(y, rem, sub_used, sub_expr)) {
                    used_out = cX + sub_used;
                    expr_out = "(-" + expr_of(pool, xi) + " + " + sub_expr + ")";
                    return true;
                }
                if (x.num > 0) {
                    if (frac_div(target, x, y) && solve(y, rem, sub_used, sub_expr)) {
                        used_out = cX + sub_used;
                        expr_out = "(" + expr_of(pool, xi) + " * " + sub_expr + ")";
                        return true;
                    }
                    if (target.num > 0 && frac_div(x, target, y) && solve(y, rem, sub_used, sub_expr)) {
                        used_out = cX + sub_used;
                        expr_out = "(" + expr_of(pool, xi) + " / " + sub_expr + ")";
                        return true;
                    }
                    if (frac_mul(target, x, y) && solve(y, rem, sub_used, sub_expr)) {
                        used_out = cX + sub_used;
                        expr_out = "(" + sub_expr + " / " + expr_of(pool, xi) + ")";
                        return true;
                    }
                    if (target.num > 0 && !(target.num == 1 && target.den == 1)) {
                        Frac pw[2];
                        int pc = frac_pow(target, {x.den, x.num}, pw);
                        if (pc >= 1 && solve(pw[0], rem, sub_used, sub_expr)) {
                            used_out = cX + sub_used;
                            expr_out = "(" + sub_expr + "^" + expr_of(pool, xi) + ")";
                            return true;
                        }
                        if (pc >= 2 && solve(pw[1], rem, sub_used, sub_expr)) {
                            used_out = cX + sub_used;
                            expr_out = "(" + sub_expr + "^" + expr_of(pool, xi, true) + ")";
                            return true;
                        }
                        if (!(x.num == 1 && x.den == 1)) {
                            Frac Gt, Gx;
                            u64 kt, kx;
                            minimal_base_power(target, Gt, kt);
                            minimal_base_power(x, Gx, kx);
                            if (Gt == Gx && solve(make_frac(kt, kx), rem, sub_used, sub_expr)) {
                                used_out = cX + sub_used;
                                expr_out = "(" + expr_of(pool, xi) + "^" + sub_expr + ")";
                                return true;
                            }
                            if (Gt.num == Gx.den && Gt.den == Gx.num &&
                                solve(make_frac(kt, kx), rem, sub_used, sub_expr)) {
                                used_out = cX + sub_used;
                                expr_out = "(" + expr_of(pool, xi) + "^(-" + sub_expr + "))";
                                return true;
                            }
                        }
                    }
                }
            }
        }
        return false;
    }
};

}  // namespace

int main(int argc, char** argv) {
    int only_d = 0;
    int max_k = 8;
    int max_n = 15;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--d" && i + 1 < argc) only_d = std::stoi(argv[++i]);
        else if (a == "--maxk" && i + 1 < argc) max_k = std::stoi(argv[++i]);
        else if (a == "--maxn" && i + 1 < argc) max_n = std::stoi(argv[++i]);
        else if (a == "--help" || a == "-h") {
            std::cout << "Usage: repdigits [--d 1..9] [--maxk K] [--maxn N]\n";
            return 0;
        }
    }

    auto run_digit = [&](int d) {
        int mk = max_k;
        if (d == 1 && mk < 10) mk = 10;
        if ((d == 4 || d == 6) && mk < 9) mk = 9;
        RepdigitSolver solver(d, mk);
        solver.build();

        std::vector<int> targets;
        for (int n = 1; n <= RECORD[d] && n <= max_n; ++n) targets.push_back(n);
        if (d == 3 && 10 <= max_n) targets.push_back(10);

        for (int n : targets) {
            Frac R = {make_repdigit(d, n), 1};
            int used = 0;
            std::string expr;
            bool hit = solver.solve(R, n, used, expr, true);
            std::lock_guard<std::mutex> lk(g_io_mtx);
            bool is_rec = (n == RECORD[d]);
            if (hit) {
                std::cout << (is_rec ? "  [RECORD RECOVERED] " : "  [HIT] ")
                          << "R(" << d << "," << n << ") = " << u128_str(R.num)
                          << " [used=" << used << "/" << n << "]: " << expr << "\n" << std::flush;
            } else {
                std::cout << (is_rec ? "  [RECORD NOT FOUND] " : "  [IMPOSSIBLE (u128-rat)] ")
                          << "R(" << d << "," << n << ") = " << u128_str(R.num) << "\n" << std::flush;
            }
        }
    };

    if (only_d >= 1 && only_d <= 9) {
        run_digit(only_d);
    } else {
        std::vector<std::thread> ths;
        for (int d = 1; d <= 9; ++d) ths.emplace_back(run_digit, d);
        for (auto& th : ths) th.join();
    }
    return 0;
}
