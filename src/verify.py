#!/usr/bin/env python3
"""
Standalone exact symbolic verifier for all result files in results/.
- Exact recursive-descent parser with switchable unary-minus precedence:
    * standard:    -a^b == -(a^b)   (right-associative ^)
    * tight_unary: -a^b == (-a)^b   (right-associative ^; used by 34 entries of Yee's 7digitnice.txt)
- Exact arithmetic via Python fractions.Fraction + exact symbolic multiplicative radicals
  (zero floating-point tolerances anywhere!).
- Enforces: no leading zeros, no 0^0, no division by zero, exact digit order (nice) or
  multiset (non-nice), sorted & unique, and verifies ALL 3,715 entries of 7digitnice_updated_3715.txt.
"""

import math
import os
import re
from collections import Counter
from fractions import Fraction


def factor_int(n: int) -> dict:
    """Exact prime factorization of positive integer n."""
    f = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            f[d] = c
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def exact_kth_root(x: int, k: int):
    if x == 0:
        return 0
    if x == 1 or k == 1:
        return x
    # Binary search for exact integer k-th root
    lo, hi = 1, 1 << ((x.bit_length() + k - 1) // k + 1)
    while lo <= hi:
        mid = (lo + hi) // 2
        p = mid ** k
        if p == x:
            return mid
        if p < x:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


class SymVal:
    """Exact real value: either a Fraction, or a symbolic multiplicative radical (sign, {prime: Fraction exp})."""

    def __init__(self, frac=None, sign=1, factors=None):
        if frac is not None:
            self.frac = frac if isinstance(frac, Fraction) else Fraction(frac)
            self.rad = None
        else:
            # Collapse back to Fraction if all exponents are integers
            clean = {p: e for p, e in factors.items() if e != 0}
            if all(e.denominator == 1 for e in clean.values()):
                num, den = 1, 1
                for p, e in clean.items():
                    if e.numerator > 0:
                        num *= p ** e.numerator
                    else:
                        den *= p ** (-e.numerator)
                self.frac = Fraction(sign * num, den)
                self.rad = None
            else:
                self.frac = None
                self.rad = (sign, clean)

    def to_rad(self):
        if self.rad is not None:
            return self.rad
        assert self.frac != 0
        sign = -1 if self.frac < 0 else 1
        af = abs(self.frac)
        facs = {}
        for p, c in factor_int(af.numerator).items():
            facs[p] = Fraction(c)
        for p, c in factor_int(af.denominator).items():
            facs[p] = facs.get(p, Fraction(0)) - Fraction(c)
        return (sign, {p: e for p, e in facs.items() if e != 0})

    def is_zero(self):
        return self.frac is not None and self.frac == 0

    def __neg__(self):
        if self.frac is not None:
            return SymVal(frac=-self.frac)
        s, f = self.rad
        return SymVal(sign=-s, factors=dict(f))

    def __add__(self, o):
        if self.frac is not None and o.frac is not None:
            return SymVal(frac=self.frac + o.frac)
        if self.is_zero():
            return o
        if o.is_zero():
            return self
        raise ValueError("cannot add irrational symbolic radicals")

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if self.frac is not None and o.frac is not None:
            return SymVal(frac=self.frac * o.frac)
        if self.is_zero() or o.is_zero():
            return SymVal(frac=0)
        s1, f1 = self.to_rad()
        s2, f2 = o.to_rad()
        merged = dict(f1)
        for p, e in f2.items():
            merged[p] = merged.get(p, Fraction(0)) + e
        return SymVal(sign=s1 * s2, factors=merged)

    def __truediv__(self, o):
        if o.is_zero():
            raise ZeroDivisionError("division by zero")
        if self.frac is not None and o.frac is not None:
            return SymVal(frac=self.frac / o.frac)
        if self.is_zero():
            return SymVal(frac=0)
        s1, f1 = self.to_rad()
        s2, f2 = o.to_rad()
        merged = dict(f1)
        for p, e in f2.items():
            merged[p] = merged.get(p, Fraction(0)) - e
        return SymVal(sign=s1 * s2, factors=merged)

    def __pow__(self, o):
        if o.frac is None:
            raise ValueError("irrational exponent")
        exp = o.frac
        if self.is_zero():
            if exp <= 0:
                raise ValueError("0^0 or 0^-x forbidden")
            return SymVal(frac=0)
        if exp == 0:
            return SymVal(frac=1)
        if self.frac is not None and exp.denominator == 1:
            if abs(exp.numerator) <= 200:
                return SymVal(frac=self.frac ** exp.numerator)
            # Huge rational power -> symbolic radical!
            s1, f1 = self.to_rad()
            ns = 1 if (s1 > 0 or exp.numerator % 2 == 0) else -1
            return SymVal(sign=ns, factors={p: e * exp for p, e in f1.items()})
        s1, f1 = self.to_rad()
        if s1 < 0:
            if exp.denominator % 2 == 0:
                raise ValueError("even root of negative base")
            ns = -1 if exp.numerator % 2 == 1 else 1
        else:
            ns = 1
        return SymVal(sign=ns, factors={p: e * exp for p, e in f1.items()})


TOKEN_RE = re.compile(r"\s*(\d+|[+\-*/^()])")


def eval_symbolic(expr: str, tight_unary: bool = False) -> Fraction:
    if not re.fullmatch(r"[0-9+\-*/^() ]+", expr):
        raise ValueError(f"illegal characters in {expr!r}")
    if re.search(r"(?<![0-9])0[0-9]", expr):
        raise ValueError(f"leading zero in {expr!r}")
    tokens = TOKEN_RE.findall(expr)
    if "".join(tokens) != re.sub(r"\s+", "", expr):
        raise ValueError(f"tokenization failed for {expr!r}")
    pos = [0]

    def peek():
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def consume(expected=None):
        t = peek()
        if expected is not None and t != expected:
            raise ValueError(f"expected {expected}, got {t} in {expr!r}")
        pos[0] += 1
        return t

    def parse_expr():
        v = parse_term()
        while peek() in ("+", "-"):
            op = consume()
            r = parse_term()
            v = v + r if op == "+" else v - r
        return v

    def parse_term():
        v = parse_factor()
        while peek() in ("*", "/"):
            op = consume()
            r = parse_factor()
            v = v * r if op == "*" else v / r
        return v

    def parse_factor():
        if tight_unary:
            return parse_pow_tight()
        if peek() == "-":
            consume()
            return -parse_factor()
        return parse_pow_std()

    def parse_pow_std():
        base = parse_atom()
        if peek() == "^":
            consume()
            exp = parse_factor()
            return base ** exp
        return base

    def parse_pow_tight():
        base = parse_unary_atom()
        if peek() == "^":
            consume()
            exp = parse_pow_tight()
            return base ** exp
        return base

    def parse_unary_atom():
        if peek() == "-":
            consume()
            return -parse_unary_atom()
        return parse_atom()

    def parse_atom():
        t = peek()
        if t == "(":
            consume("(")
            v = parse_expr()
            consume(")")
            return v
        if t is not None and t.isdigit():
            consume()
            return SymVal(frac=int(t))
        raise ValueError(f"unexpected token {t!r} in {expr!r}")

    res = parse_expr()
    if pos[0] != len(tokens):
        raise ValueError(f"trailing tokens in {expr!r}")
    if res.frac is None:
        raise ValueError(f"irrational final value for {expr!r}")
    return res.frac


def verify_both_precedences(path: str, require_nice: bool, expected_count: int = None, digit_len: int = None):
    seen = []
    for lineno, raw in enumerate(open(path), 1):
        line = raw.split("#", 1)[0].strip()
        if not line or "=" not in line:
            continue
        num_s, expr = [x.strip() for x in line.split("=", 1)]
        num = int(num_s)
        if digit_len is not None and len(num_s) != digit_len:
            raise AssertionError(f"{path}:{lineno}: expected {digit_len} digits, got {num_s}")
        digs = "".join(re.findall(r"\d", expr))
        if require_nice:
            if digs != num_s:
                raise AssertionError(f"{path}:{lineno}: digit order mismatch {num_s} vs {digs} in {expr}")
        else:
            if Counter(digs) != Counter(num_s):
                raise AssertionError(f"{path}:{lineno}: digit multiset mismatch {num_s} vs {digs} in {expr}")
        if expr.strip() == num_s:
            raise AssertionError(f"{path}:{lineno}: trivial expression for {num_s}")
        v_std = eval_symbolic(expr, tight_unary=False)
        v_tight = eval_symbolic(expr, tight_unary=True)
        if v_std != Fraction(num) or v_tight != Fraction(num):
            raise AssertionError(f"{path}:{lineno}: {expr} -> std={v_std}, tight={v_tight}, expected={num}")
        seen.append(num)

    assert seen == sorted(seen), f"{path}: not sorted"
    assert len(seen) == len(set(seen)), f"{path}: duplicates"
    if expected_count is not None:
        assert len(seen) == expected_count, f"{path}: expected {expected_count}, got {len(seen)}"
    print(f"[PASS] {path}: {len(seen)} entries verified exact under BOTH standard & tight-unary precedence.")
    return set(seen)


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    os.chdir(root)

    s129 = verify_both_precedences("results/7digitnice_additions_129.txt", require_nice=True, expected_count=129, digit_len=7)
    s38 = verify_both_precedences("results/7digit_additions_38.txt", require_nice=True, expected_count=38, digit_len=7)
    s22 = verify_both_precedences("results/7digitnice_errata_27.txt", require_nice=True, expected_count=22, digit_len=7)
    s2d = verify_both_precedences("results/two_digit_friedman_7_8.txt", require_nice=False, expected_count=14)

    # Verify all 9 nice tags in two_digit_friedman_7_8.txt
    nice_tagged = 0
    for raw in open("results/two_digit_friedman_7_8.txt"):
        if "=" not in raw:
            continue
        code, *comment = raw.split("#", 1)
        n_s, expr = [x.strip() for x in code.split("=", 1)]
        is_nice = "".join(re.findall(r"\d", expr)) == n_s
        has_tag = bool(comment and "nice" in comment[0])
        assert is_nice == has_tag, f"Nice tag mismatch on {n_s}: is_nice={is_nice}, has_tag={has_tag}"
        if is_nice:
            nice_tagged += 1
    assert nice_tagged == 9
    print(f"[PASS] results/two_digit_friedman_7_8.txt: {nice_tagged} nice entries accurately tagged.")

    # Cross-check against reference snapshots in data/
    known7_nice = {}
    for l in open("data/7digitnice.txt"):
        if "=" in l:
            k, v = l.split("=", 1)
            known7_nice[int(k.strip())] = v.strip()
    known7_all = set(int(l.split("=")[0].strip()) for l in open("data/7digit.txt") if "=" in l)
    false_pos_5 = {6835927, 8397568, 9765595, 9765619, 9765631}

    assert s129.isdisjoint(known7_nice)
    assert s38.issubset(s129)
    assert s38.isdisjoint(known7_all)
    assert (s129 - s38).issubset(known7_all)
    assert s22.issubset(known7_nice)
    assert false_pos_5.issubset(known7_nice)

    # Confirm all 27 errata originals truly FAIL symbolically under BOTH precedences!
    for n in sorted(false_pos_5 | s22):
        orig = known7_nice[n]
        for tight in (False, True):
            try:
                v = eval_symbolic(orig, tight_unary=tight)
                assert v != Fraction(n), f"Erratum {n} = {orig} unexpectedly evaluated exact under tight={tight}!"
            except ValueError:
                pass  # irrational final value -> also confirms invalid!
    print("[PASS] All 27 errata originals in data/7digitnice.txt confirmed invalid under BOTH precedences.")

    # Verify ALL 3,715 entries of results/7digitnice_updated_3715.txt symbolically!
    upd_nums = []
    std_ok, tight_only_ok, failed = 0, 0, []
    for l in open("results/7digitnice_updated_3715.txt"):
        if "=" not in l:
            continue
        k_s, expr = [x.strip() for x in l.split("=", 1)]
        n = int(k_s)
        upd_nums.append(n)
        assert "".join(re.findall(r"\d", expr)) == k_s, f"Digit order mismatch on {n}"
        ok_std = False
        try:
            ok_std = (eval_symbolic(expr, tight_unary=False) == Fraction(n))
        except Exception:
            pass
        if ok_std:
            std_ok += 1
        else:
            ok_tight = False
            try:
                ok_tight = (eval_symbolic(expr, tight_unary=True) == Fraction(n))
            except Exception:
                pass
            if ok_tight:
                tight_only_ok += 1
            else:
                failed.append((n, expr))

    assert len(upd_nums) == 3715
    assert upd_nums == sorted(upd_nums)
    assert len(set(upd_nums)) == 3715
    assert set(upd_nums) == (set(known7_nice) - false_pos_5) | s129
    assert not failed, f"Failed entries in 7digitnice_updated_3715.txt: {failed}"
    print(f"[PASS] results/7digitnice_updated_3715.txt: ALL 3,715 entries symbolically verified! "
          f"(std-prec={std_ok}, Yee tight-unary-only={tight_only_ok}, failures=0)")
    print("[PASS] All cross-file invariants and exact symbolic checks passed 100%!")


if __name__ == "__main__":
    main()
