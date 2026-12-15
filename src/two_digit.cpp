// 2-different-digit Friedman number solver (7- and 8-digit, 128-bit exact rationals).
// Usage: two_digit [--digits 7|8|both] [--threads N] [--out FILE]

#include "common/cli.hpp"
#include "common/expression.hpp"
#include "common/frac.hpp"

#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace fn;

namespace {

struct Node {
    Frac val;
    int la, lb, li;
    int ra, rb, ri;
    char op;
};

struct PairSolver {
    int A, B; // 0 <= A < B <= 9
    static constexpr int MAXK = 5;
    std::vector<Node> V[MAXK + 1][MAXK + 1];
    std::unordered_map<Frac, int, FracHash> M[MAXK + 1][MAXK + 1];

    PairSolver(int a, int b) : A(a), B(b) {}

    std::string expr_of(int ca, int cb, int idx, bool neg = false) const {
        const Node& nd = V[ca][cb][idx];
        if (nd.op == '0') {
            std::string s = std::to_string(static_cast<u64>(nd.val.num));
            return neg ? ("-" + s) : s;
        }
        return render_binary(
            nd.op, neg, [&](bool negative) { return expr_of(nd.la, nd.lb, nd.li, negative); },
            [&](bool negative) { return expr_of(nd.ra, nd.rb, nd.ri, negative); });
    }

    void add_concats(int ca, int cb, u64 cur, std::vector<u64>& out) const {
        if (ca == 0 && cb == 0) {
            out.push_back(cur);
            return;
        }
        if (ca > 0 && !(cur == 0 && A == 0 && ca + cb > 1)) add_concats(ca - 1, cb, cur * 10 + A, out);
        if (cb > 0) add_concats(ca, cb - 1, cur * 10 + B, out);
    }

    void build() {
        for (int s = 1; s <= MAXK; ++s) {
            for (int ca = 0; ca <= s; ++ca) {
                int cb = s - ca;
                auto& vec = V[ca][cb];
                auto& mp = M[ca][cb];
                auto add_node = [&](const Frac& f, int la, int lb, int li, int ra, int rb, int ri, char op) {
                    int idx = static_cast<int>(vec.size());
                    if (!mp.try_emplace(f, idx).second) return;
                    vec.push_back({f, la, lb, li, ra, rb, ri, op});
                };

                std::vector<u64> concats;
                add_concats(ca, cb, 0, concats);
                for (u64 c : concats) add_node({c, 1}, -1, -1, -1, -1, -1, -1, '0');

                for (int la = 0; la <= ca; ++la) {
                    for (int lb = 0; lb <= cb; ++lb) {
                        int ls = la + lb;
                        if (ls == 0 || ls == s) continue;
                        int ra = ca - la, rb = cb - lb;
                        bool sym = (la < ra) || (la == ra && lb <= rb);
                        const auto& L = V[la][lb];
                        const auto& R = V[ra][rb];
                        for (int li = 0; li < static_cast<int>(L.size()); ++li) {
                            const Frac fv = L[li].val;
                            for (int ri = 0; ri < static_cast<int>(R.size()); ++ri) {
                                const Frac gv = R[ri].val;
                                combine_unordered(fv, gv, sym, [&](const Frac& value, char op) {
                                    add_node(value, la, lb, li, ra, rb, ri, op);
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    bool check_split(int la, int lb, int ra, int rb, const Frac& T, std::string& expr_out) const {
        const auto& L = V[la][lb];
        const auto& R = V[ra][rb];
        const auto& MR = M[ra][rb];
        if (L.size() > R.size()) return check_split(ra, rb, la, lb, T, expr_out);

        Frac need;
        bool ge = false;
        for (int li = 0; li < static_cast<int>(L.size()); ++li) {
            const Frac& a = L[li].val;
            if (frac_abs_diff(T, a, need, ge)) {
                auto it = MR.find(need);
                if (it != MR.end()) {
                    expr_out =
                        "(" + expr_of(la, lb, li) + (ge ? " + " : " - ") + expr_of(ra, rb, it->second) + ")";
                    return true;
                }
            }
            if (frac_add(T, a, need)) {
                auto it = MR.find(need);
                if (it != MR.end()) {
                    expr_out = "(" + expr_of(la, lb, li, true) + " + " + expr_of(ra, rb, it->second) + ")";
                    return true;
                }
            }
            if (a.num == 0) {
                if (T.num == 0 && !R.empty()) {
                    expr_out = "(" + expr_of(la, lb, li) + " * " + expr_of(ra, rb, 0) + ")";
                    return true;
                }
            } else {
                if (frac_div(T, a, need)) {
                    auto it = MR.find(need);
                    if (it != MR.end()) {
                        expr_out = "(" + expr_of(la, lb, li) + " * " + expr_of(ra, rb, it->second) + ")";
                        return true;
                    }
                }
                if (T.num > 0 && frac_div(a, T, need)) {
                    auto it = MR.find(need);
                    if (it != MR.end()) {
                        expr_out = "(" + expr_of(la, lb, li) + " / " + expr_of(ra, rb, it->second) + ")";
                        return true;
                    }
                }
                if (frac_mul(T, a, need)) {
                    auto it = MR.find(need);
                    if (it != MR.end()) {
                        expr_out = "(" + expr_of(ra, rb, it->second) + " / " + expr_of(la, lb, li) + ")";
                        return true;
                    }
                }
            }
        }

        auto check_pow_dir = [&](int pa, int pb, int qa, int qb) -> bool {
            const auto& MP = M[pa][pb];
            const auto& MQ = M[qa][qb];
            if (T.num == 0) {
                auto it0 = MP.find({0, 1});
                if (it0 != MP.end()) {
                    for (int qi = 0; qi < static_cast<int>(V[qa][qb].size()); ++qi) {
                        if (V[qa][qb][qi].val.num > 0) {
                            expr_out = "(" + expr_of(pa, pb, it0->second) + "^" + expr_of(qa, qb, qi) + ")";
                            return true;
                        }
                    }
                }
                return false;
            }
            if (T.num == 1 && T.den == 1) {
                auto it1 = MP.find({1, 1});
                if (it1 != MP.end() && !V[qa][qb].empty()) {
                    expr_out = "(" + expr_of(pa, pb, it1->second) + "^" + expr_of(qa, qb, 0) + ")";
                    return true;
                }
                auto it0 = MQ.find({0, 1});
                if (it0 != MQ.end()) {
                    for (int pi = 0; pi < static_cast<int>(V[pa][pb].size()); ++pi) {
                        if (V[pa][pb][pi].val.num > 0) {
                            expr_out = "(" + expr_of(pa, pb, pi) + "^" + expr_of(qa, qb, it0->second) + ")";
                            return true;
                        }
                    }
                }
                return false;
            }
            Frac G;
            u64 k;
            minimal_base_power(T, G, k);
            Frac cur = {1, 1};
            for (u64 u = 1; u <= 127; ++u) {
                Frac next;
                if (!frac_mul(cur, G, next)) break;
                cur = next;
                auto itE = MQ.find(make_frac(k, u));
                if (itE != MQ.end()) {
                    auto itA = MP.find(cur);
                    if (itA != MP.end()) {
                        expr_out =
                            "(" + expr_of(pa, pb, itA->second) + "^" + expr_of(qa, qb, itE->second) + ")";
                        return true;
                    }
                    auto itAi = MP.find({cur.den, cur.num});
                    if (itAi != MP.end()) {
                        expr_out = "(" + expr_of(pa, pb, itAi->second) + "^"
                                   + expr_of(qa, qb, itE->second, true) + ")";
                        return true;
                    }
                }
            }
            return false;
        };

        if (check_pow_dir(la, lb, ra, rb)) return true;
        if (!(la == ra && lb == rb) && check_pow_dir(ra, rb, la, lb)) return true;
        return false;
    }

    bool solve(int ca, int cb, const Frac& T, std::string& expr_out, bool is_root = false) const {
        int s = ca + cb;
        // The root has 7 or 8 digits. Each recursive peel leaves more than MAXK.
        if (!is_root && T.den == 1 && T.num <= UINT64_MAX) {
            u64 v = static_cast<u64>(T.num), tmp = v;
            int na = 0, nb = 0;
            while (tmp > 0) {
                int dg = static_cast<int>(tmp % 10);
                if (dg == A) na++;
                else if (dg == B) nb++;
                else break;
                tmp /= 10;
            }
            if (tmp == 0 && na == ca && nb == cb) {
                expr_out = std::to_string(v);
                return true;
            }
        }

        for (int la = 0; la <= ca; ++la) {
            for (int lb = 0; lb <= cb; ++lb) {
                int ls = la + lb, ra = ca - la, rb = cb - lb, rs = ra + rb;
                if (ls == 0 || rs == 0 || ls > MAXK || rs > MAXK) continue;
                if (la > ra || (la == ra && lb > rb)) continue;
                if (check_split(la, lb, ra, rb, T, expr_out)) return true;
            }
        }

        int max_peel = s - MAXK - 1;
        if (max_peel <= 0) return false;
        for (int xa = 0; xa <= ca; ++xa) {
            for (int xb = 0; xb <= cb; ++xb) {
                int xs = xa + xb;
                if (xs < 1 || xs > max_peel) continue;
                int ya = ca - xa, yb = cb - xb;
                const auto& X = V[xa][xb];
                Frac y;
                bool ge = false;
                std::string sub;
                for (int xi = 0; xi < static_cast<int>(X.size()); ++xi) {
                    const Frac& x = X[xi].val;
                    if (frac_abs_diff(T, x, y, ge) && solve(ya, yb, y, sub)) {
                        expr_out = "(" + expr_of(xa, xb, xi) + (ge ? " + " : " - ") + sub + ")";
                        return true;
                    }
                    if (frac_add(T, x, y) && solve(ya, yb, y, sub)) {
                        expr_out = "(" + expr_of(xa, xb, xi, true) + " + " + sub + ")";
                        return true;
                    }
                    if (x.num > 0) {
                        if (frac_div(T, x, y) && solve(ya, yb, y, sub)) {
                            expr_out = "(" + expr_of(xa, xb, xi) + " * " + sub + ")";
                            return true;
                        }
                        if (T.num > 0 && frac_div(x, T, y) && solve(ya, yb, y, sub)) {
                            expr_out = "(" + expr_of(xa, xb, xi) + " / " + sub + ")";
                            return true;
                        }
                        if (frac_mul(T, x, y) && solve(ya, yb, y, sub)) {
                            expr_out = "(" + sub + " / " + expr_of(xa, xb, xi) + ")";
                            return true;
                        }
                        if (T.num > 0 && !(T.num == 1 && T.den == 1)) {
                            Frac pw[2];
                            int pc = frac_pow(T, {x.den, x.num}, pw);
                            if (pc >= 1 && solve(ya, yb, pw[0], sub)) {
                                expr_out = "(" + sub + "^" + expr_of(xa, xb, xi) + ")";
                                return true;
                            }
                            if (pc >= 2 && solve(ya, yb, pw[1], sub)) {
                                expr_out = "(" + sub + "^" + expr_of(xa, xb, xi, true) + ")";
                                return true;
                            }
                            if (!(x.num == 1 && x.den == 1)) {
                                Frac Gt, Gx;
                                u64 kt, kx;
                                minimal_base_power(T, Gt, kt);
                                minimal_base_power(x, Gx, kx);
                                if (Gt == Gx && solve(ya, yb, make_frac(kt, kx), sub)) {
                                    expr_out = "(" + expr_of(xa, xb, xi) + "^" + sub + ")";
                                    return true;
                                }
                                if (Gt.num == Gx.den && Gt.den == Gx.num
                                    && solve(ya, yb, make_frac(kt, kx), sub)) {
                                    expr_out = "(" + expr_of(xa, xb, xi) + "^(-" + sub + "))";
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        return false;
    }
};

} // namespace

int main(int argc, char** argv) {
    bool do7 = true, do8 = true;
    int nthreads = default_threads();
    std::string out_file;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--digits" && i + 1 < argc) {
            std::string v = argv[++i];
            if (v != "7" && v != "8" && v != "both") {
                std::cerr << "--digits expects 7, 8 or both\n";
                return 1;
            }
            do7 = (v == "7" || v == "both");
            do8 = (v == "8" || v == "both");
        } else if (a == "--threads" && i + 1 < argc) {
            nthreads = positive_int(a, argv[++i]);
        } else if (a == "--out" && i + 1 < argc) {
            out_file = argv[++i];
        } else if (a == "--help" || a == "-h") {
            std::cout << "Usage: two_digit [--digits 7|8|both] [--threads N] [--out FILE]\n";
            return 0;
        } else {
            std::cerr << "Unknown option or missing value: " << a << "\n";
            return 1;
        }
    }

    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a <= 9; ++a)
        for (int b = a + 1; b <= 9; ++b) pairs.push_back({a, b});

    std::atomic<std::size_t> next_idx{0};
    std::mutex mtx;
    std::vector<std::pair<u64, std::string>> results7, results8;

    std::vector<int> lengths;
    if (do7) lengths.push_back(7);
    if (do8) lengths.push_back(8);

    auto worker = [&]() {
        while (true) {
            std::size_t idx = next_idx.fetch_add(1);
            if (idx >= pairs.size()) break;
            int A = pairs[idx].first, B = pairs[idx].second;
            PairSolver ps(A, B);
            ps.build();

            for (int len : lengths) {
                for (int ca = 1; ca < len; ++ca) {
                    int cb = len - ca;
                    std::vector<u64> nums;
                    ps.add_concats(ca, cb, 0, nums);
                    for (u64 N : nums) {
                        std::string expr;
                        if (ps.solve(ca, cb, {N, 1}, expr, true)) {
                            std::lock_guard<std::mutex> lk(mtx);
                            if (len == 7) results7.push_back({N, expr});
                            else results8.push_back({N, expr});
                            std::cout << "FOUND (" << len << "-digit, {" << A << "," << B << "}): " << N
                                      << " = " << expr << "\n"
                                      << std::flush;
                        }
                    }
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    std::sort(results7.begin(), results7.end());
    std::sort(results8.begin(), results8.end());

    std::cout << "\n=== 2-different-digit summary ===\n";
    if (do7) {
        std::cout << "7-digit count: " << results7.size() << "\n";
        for (const auto& [n, e] : results7) std::cout << "  " << n << " = " << e << "\n";
    }
    if (do8) {
        std::cout << "8-digit count: " << results8.size() << "\n";
        for (const auto& [n, e] : results8) std::cout << "  " << n << " = " << e << "\n";
    }
    if (!out_file.empty()) {
        std::ofstream of(out_file);
        if (!of) {
            std::cerr << "Cannot open " << out_file << "\n";
            return 1;
        }
        for (const auto& [n, e] : results7) of << n << " = " << e << "\n";
        for (const auto& [n, e] : results8) of << n << " = " << e << "\n";
    }
    return 0;
}
