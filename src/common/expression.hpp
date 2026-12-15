#pragma once

#include "frac.hpp"

#include <string>

namespace fn {

// D preserves digit order by writing right - left as -left + right.
// P uses the negative exponent. Keep a minus outside a power unambiguous.
template <class Left, class Right> std::string render_binary(char op, bool negative, Left left, Right right) {
    if (op == '^' || op == 'P') {
        auto power = "(" + left(false) + "^" + right(op == 'P') + ")";
        return negative ? "-" + power : power;
    }
    bool negate_left = negative;
    if (op == 'D') {
        negate_left = !negative;
        op = '+';
    }
    if (negative && (op == '+' || op == '-')) op = op == '+' ? '-' : '+';
    return "(" + left(negate_left) + " " + op + " " + right(false) + ")";
}

// Unordered searches visit both orientations of each split. Only division
// and powers need both orders.
template <class Emit> void combine_unordered(Frac a, Frac b, bool include_symmetric, Emit emit) {
    Frac result, powers[2];
    if (include_symmetric) {
        bool ge;
        if (frac_add(a, b, result)) emit(result, '+');
        if (frac_mul(a, b, result)) emit(result, '*');
        if (frac_abs_diff(a, b, result, ge)) emit(result, ge ? '-' : 'D');
    }
    if (frac_div(a, b, result)) emit(result, '/');
    int count = frac_pow(a, b, powers);
    if (count >= 1) emit(powers[0], '^');
    if (count == 2) emit(powers[1], 'P');
}

} // namespace fn
