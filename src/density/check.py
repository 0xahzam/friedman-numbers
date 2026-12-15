"""Finite calculation for the density note. Requires Python 3.9 or newer."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path

# Base, left period, right period read inwards, representatives of 2 and 3.
CASES = [
    (5, "343", "222", 4, 3),
    (6, "543", "232", 4, 3),
    (7, "565", "432", 4, 3),
    (8, "756", "432", 4, 3),
    (9, "875", "643", 8, 3),
    (10, "975", "863", 8, 9),
]
BITS = 1024
MAX_M = 10_000
AFFINE = 6
LEFT = 5
RIGHT = 7
SCALE = AFFINE + max(LEFT, RIGHT)


def perfect_power(x):
    """Test all possible exponents by integer binary search, for x >= 2."""
    for exponent in range(2, x.bit_length()):
        lo = 2
        hi = 1 << ((x.bit_length() + exponent - 1) // exponent)
        while lo <= hi:
            mid = (lo + hi) // 2
            power = mid**exponent
            if power == x:
                return True
            if power < x:
                lo = mid + 1
            else:
                hi = mid - 1
    return False


def read_audit(path):
    records = {}
    for line in path.read_text().splitlines():
        base, i, j, pairs, a, b, c, d = map(int, line.split())
        key = base, i, j
        if key in records:
            raise ValueError(f"Duplicate audit row {key}")
        records[key] = [pairs, a, b, c, d]
    return records


def check(case, cross_check=False, verbose=False, audit=None):
    base, left, right, two, three = case
    if any(not 0 < int(d) < base for d in left + right):
        raise ValueError("Both periods must consist of nonzero base digits")

    @cache
    def values(word):
        result = {int(word, base)}
        for k in range(1, len(word)):
            for x in values(word[:k]):
                for y in values(word[k:]):
                    result.update((x + y, abs(x - y), x * y))
                    if x > 1 and y > 1 and (x.bit_length() - 1) * y < BITS:
                        result.add(x**y)
        return {x for x in result if x.bit_length() <= BITS}

    @cache
    def block(side, start, length):
        period = right if side else left
        word = "".join(period[(start + k) % 3] for k in range(length))
        return values(word[::-1] if side else word) - {0}

    @cache
    def affine(i, j, u, v, backwards):
        """Pairs (m,c) using exactly u left and v right digits starting at i,j."""
        if u + v == 0:
            return {(1, 0)}
        result = set()
        for side, size in enumerate((u, v)):
            for k in range(1, size + 1):
                a, b = (0, k) if side else (k, 0)
                start = j if side else i
                if backwards:
                    # Remove the innermost operation and substitute it into mx+c.
                    rest = affine(i, j, u - a, v - b, True)
                    for z in block(side, (start + size - k) % 3, k):
                        for m, c in rest:
                            result.add((m, c + m * z))
                            result.add((m, c - m * z))
                            if m * z <= MAX_M:
                                result.add((m * z, c))
                else:
                    # Remove the outermost operation and apply it to mx+c.
                    rest = affine((i + a) % 3, (j + b) % 3, u - a, v - b, False)
                    for z in block(side, start, k):
                        for m, c in rest:
                            result.add((m, c + z))
                            result.add((m, c - z))
                            if m * z <= MAX_M:
                                result.add((m * z, c * z))
        return result

    @cache
    def choices(side, start):
        weights = {}
        for k in range(1, 1 + (RIGHT if side else LEFT)):
            for z in block(side, start, k):
                if z < 2 or z in weights:
                    continue
                if side or z in (two, three) or (z >= 5 and not perfect_power(z)):
                    weights[z] = base ** (SCALE - AFFINE - k)
        # A divisor of m is at most MAX_M. If 2**q > MAX_M, m is q-th-power-free.
        limit = MAX_M.bit_length() - 1 if side else MAX_M
        return sum(weights.values()), {z: w for z, w in weights.items() if z <= limit}

    @cache
    def allowed_weight(side, start, m):
        total, small = choices(side, start)
        if not side:
            return total - sum(w for a, w in small.items() if m % a == 0)
        for q, w in small.items():
            d = 2
            while d**q <= m:
                if m % d**q == 0:
                    total -= w
                    break
                d += 1
        return total

    rows = []
    for i, j in product(range(3), repeat=2):
        seen = set()
        row = [0] * 4
        for n in range(AFFINE + 1):
            for u in range(n + 1):
                v = n - u
                pairs = affine(i, j, u, v, False)
                if cross_check and pairs != affine(i, j, u, v, True):
                    raise ArithmeticError((base, i, j, u, v))
                # Keep the first digit allocation in lexicographic order (n,u).
                counts = Counter((m, c != 0) for m, c in pairs - seen)
                seen.update(pairs)
                for (m, shifted), count in counts.items():
                    for side, phase in enumerate(((i + u) % 3, (j + v) % 3)):
                        weight = count * base ** (AFFINE - n) * allowed_weight(side, phase, m)
                        row[side] += weight
                        if shifted:
                            row[side + 2] += weight
        if verbose:
            print(f"  {i} {j}  {len(seen)} pairs ", *row)
        if audit is not None:
            expected = audit.get((base, i, j))
            if expected != [len(seen), *row]:
                raise ArithmeticError(f"Audit mismatch at {(base, i, j)}: "
                                      f"{expected} vs {[len(seen), *row]}")
        rows.append(row)
        affine.cache_clear()

    minima = list(map(min, zip(*rows)))
    a, b, c, d = (Fraction(w, base**SCALE) for w in minima)
    growth = a + b * c * (1 + d + d**2 + d**3)
    scaled = growth.numerator * 10**6 // growth.denominator
    print(f"base {base:2d} ", *minima, f"  floor(10^6 W) = {scaled}", flush=True)
    if growth <= 1:
        raise ArithmeticError(f"Insufficient weight in base {base}")
    values.cache_clear()
    block.cache_clear()
    choices.cache_clear()
    allowed_weight.cache_clear()
    return minima, growth


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, choices=range(5, 11), help="check one base")
    parser.add_argument("--cross-check", action="store_true", help="also peel from the inside")
    parser.add_argument("--verbose", action="store_true", help="print all nine initial phases")
    parser.add_argument("--audit", type=Path, help="compare every state with density-audit output")
    args = parser.parse_args()
    audit = read_audit(args.audit) if args.audit else None
    for case in CASES:
        if args.base is None or args.base == case[0]:
            check(case, args.cross_check, args.verbose, audit)
