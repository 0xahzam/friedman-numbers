#pragma once

#include "radical.hpp"

#include <algorithm>
#include <vector>

namespace fn {

// For a decimal digit a, solve a^exponent = target with a rational exponent.
// Only 4, 8 and 9 are nontrivial powers among the eligible digits.
inline bool digit_log(u64 a, u64 target, Frac& exponent) {
    if (a <= 1 || target <= 1) return false;
    u64 base = a, degree = 1;
    if (a == 4 || a == 8) {
        base = 2;
        degree = a == 4 ? 2 : 3;
    } else if (a == 9) {
        base = 3;
        degree = 2;
    }
    u64 count = 0;
    while (target % base == 0) {
        target /= base;
        ++count;
    }
    if (target != 1) return false;
    exponent = make_frac(count, degree);
    return true;
}

// Both solvers tabulate intervals up to length N - 2. They handle the
// remaining splits by solving for the value of the longer operand.
template <int N>
void build_radical_tables(const int* d, std::vector<Frac> (&S)[N][N], std::vector<Radical> (&R)[N][N]) {
    for (int i = 0; i < N; ++i) S[i][i].push_back({static_cast<u128>(d[i]), 1});

    auto push_rad_or_frac = [](const Radical& rad, std::vector<Frac>& sdst, std::vector<Radical>& rdst) {
        Frac f;
        if (rad_to_frac(rad, f)) {
            sdst.push_back(f);
        } else {
            rdst.push_back(rad);
        }
    };

    for (int len = 2; len <= N - 2; ++len) {
        for (int i = 0; i + len <= N; ++i) {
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
                            // Keep powers that do not fit a rational in factored form.
                            if (!a_rad_ready) {
                                ra = rad_from_frac(a);
                                a_rad_ready = true;
                            }
                            Radical r1, r2;
                            if (rad_pow_frac(ra, b, false, r1)) push_rad_or_frac(r1, curS, curR);
                            if (rad_pow_frac(ra, b, true, r2)) push_rad_or_frac(r2, curS, curR);
                        }
                    }
                }
                // 2) Frac (*, /) Radical
                if (!R[m + 1][j].empty()) {
                    for (const auto& a : S[i][m]) {
                        if (a.num == 0) {
                            curS.push_back({0, 1});
                            continue;
                        }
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
}

} // namespace fn
