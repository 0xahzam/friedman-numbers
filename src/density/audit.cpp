// Independent check of Table 1 using GMP. The input to each parse is a
// digit string in written order, with '?' marking the variable, if present.
#include <gmp.h>
#include <gmpxx.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
using Integer = mpz_class;
using Count = std::uint64_t;
using Sums = std::array<Count, 4>;
using Samples = std::pair<Integer, Integer>; // values at 0 and 1
using Set = std::set<Integer>;
constexpr int max_multiplier = 10'000;
using Weights = std::array<Count, max_multiplier + 1>;

struct Case {
    int b;
    std::string left;
    std::string right;
    int two;
    int three;
};

std::string prefix(const std::string& period, int start, int size, bool reverse) {
    std::string word;
    for (int i = 0; i < size; ++i) word += period[(start + i) % 3];
    if (reverse) std::reverse(word.begin(), word.end());
    return word;
}

class Parser {
    const int base;
    const Integer limit = Integer(1) << 1024;
    std::map<std::string, Set> numbers;
    std::map<std::string, std::set<Samples>> functions;

  public:
    explicit Parser(int b) : base(b) {}

    const Set& constants(const std::string& word) {
        auto [pos, fresh] = numbers.try_emplace(word);
        Set& result = pos->second;
        if (!fresh) return result;
        result.emplace(word, base);
        for (std::size_t split = 1; split < word.size(); ++split) {
            const auto& left = constants(word.substr(0, split));
            const auto& right = constants(word.substr(split));
            for (const auto& x : left) {
                for (const auto& y : right) {
                    result.insert(x >= y ? x - y : y - x);
                    if (x + y < limit) result.insert(x + y);
                    if (x * y < limit) result.insert(x * y);
                    if (x < 2 || y < 2 || y >= 1024) continue;
                    // Saturate at the cutoff to avoid constructing huge powers.
                    Integer z = 1;
                    for (unsigned long n = y.get_ui(); n > 0 && z < limit; --n) z *= x;
                    if (z < limit) result.insert(z);
                }
            }
        }
        return result;
    }

    const std::set<Samples>& parse(const std::string& word) {
        auto [pos, fresh] = functions.try_emplace(word);
        auto& result = pos->second;
        if (!fresh) return result;
        if (word == "?") result.emplace(0, 1);
        for (std::size_t split = 1; split < word.size(); ++split) {
            auto first = word.substr(0, split);
            auto second = word.substr(split);
            if (first.find('?') == std::string::npos) std::swap(first, second);
            const auto& offsets = constants(second);
            for (const auto& [u, v] : parse(first)) {
                for (const auto& z : offsets) {
                    if (z == 0) continue;
                    result.emplace(u + z, v + z);
                    result.emplace(u - z, v - z);
                    if ((v - u) * z <= max_multiplier) result.emplace(u * z, v * z);
                }
            }
        }
        return result;
    }

    void clear_samples() { functions.clear(); }
};

// For each new constant, subtract its contribution at all forbidden slopes.
Weights weights(Parser& parser, const Case& row, int start, bool power) {
    Weights rejected{};
    Count total = 0;
    Set used;
    Count unit = 1;
    for (int i = 0; i < 7; ++i) unit *= row.b;
    for (int n = 1; n <= (power ? 7 : 5); ++n) {
        unit /= row.b;
        auto word = prefix(power ? row.right : row.left, start, n, power);
        for (const auto& z : parser.constants(word)) {
            if (z < 2 || !used.insert(z).second) continue;
            if (!power) {
                if (z != row.two && z != row.three && (z < 5 || mpz_perfect_power_p(z.get_mpz_t()))) continue;
                if (z <= max_multiplier) {
                    for (auto m = z.get_ui(); m <= max_multiplier; m += z.get_ui()) rejected[m] += unit;
                }
            } else if (z < 14) {
                std::array<bool, max_multiplier + 1> marked{};
                for (int t = 2; t * t <= max_multiplier; ++t) {
                    int divisor = 1;
                    for (unsigned long k = 0; k < z.get_ui() && divisor <= max_multiplier; ++k) divisor *= t;
                    if (divisor > max_multiplier) break;
                    for (int m = divisor; m <= max_multiplier; m += divisor) marked[m] = true;
                }
                for (int m = 1; m <= max_multiplier; ++m)
                    if (marked[m]) rejected[m] += unit;
            }
            total += unit;
        }
    }
    for (auto& value : rejected) value = total - value;
    return rejected;
}

void audit(const Case& row) {
    Parser parser(row.b);
    std::array<Weights, 3> exp, pow;
    for (int i = 0; i < 3; ++i) {
        exp[i] = weights(parser, row, i, false);
        pow[i] = weights(parser, row, i, true);
    }
    Sums minima{};
    minima.fill(UINT64_MAX);
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            Sums sums{};
            std::set<Samples> seen;
            Count unit = 1;
            for (int k = 0; k < 6; ++k) unit *= row.b;
            for (int n = 0; n <= 6; ++n, unit /= row.b) {
                for (int u = 0; u <= n; ++u) {
                    int v = n - u;
                    auto word = prefix(row.left, i, u, false) + "?" + prefix(row.right, j, v, true);
                    for (const auto& pair : parser.parse(word)) {
                        if (!seen.insert(pair).second) continue;
                        Integer slope = pair.second - pair.first;
                        if (slope < 1 || slope > max_multiplier) throw std::logic_error("bad slope");
                        auto m = slope.get_ui();
                        Count a = unit * exp[(i + u) % 3][m];
                        Count b = unit * pow[(j + v) % 3][m];
                        sums[0] += a;
                        sums[1] += b;
                        if (pair.first != 0) {
                            sums[2] += a;
                            sums[3] += b;
                        }
                    }
                }
            }
            std::cout << row.b << ' ' << i << ' ' << j << ' ' << seen.size();
            for (int k = 0; k < 4; ++k) {
                minima[k] = std::min(minima[k], sums[k]);
                std::cout << ' ' << sums[k];
            }
            std::cout << std::endl;
            parser.clear_samples();
        }
    }
    Integer denominator = 1;
    for (int i = 0; i < 13; ++i) denominator *= row.b;
    std::array<mpq_class, 4> w;
    for (int i = 0; i < 4; ++i) w[i] = Integer(std::to_string(minima[i])) / mpq_class(denominator);
    mpq_class growth = w[0] + w[1] * w[2] * (1 + w[3] * (1 + w[3] * (1 + w[3])));
    if (growth <= 1) throw std::logic_error("weight at most one");
}
} // namespace

int main() {
    for (const Case& row : std::array<Case, 6>{{{10, "975", "863", 8, 9},
                                                {9, "875", "643", 8, 3},
                                                {8, "756", "432", 4, 3},
                                                {7, "565", "432", 4, 3},
                                                {6, "543", "232", 4, 3},
                                                {5, "343", "222", 4, 3}}})
        audit(row);
}
