# New results and errata on Friedman numbers

Exact-arithmetic searches on four Friedman number problems from Erich Friedman's [August 2000 *Math Magic*](https://erich-friedman.github.io/mathmagic/0800.html) page and [Unsolved Problem #4](https://erich-friedman.github.io/mathmagic/unsolved.html).

Read the full 4-page write-up in [preprint/paper.pdf](preprint/paper.pdf) (LaTeX source in [preprint/build/paper.tex](preprint/build/paper.tex)).

## Summary of results

### 1. 7-digit nice Friedman numbers

A 128-bit exact rational search over all integers from 1,000,000 to 9,999,999 against [7digitnice.txt](https://erich-friedman.github.io/mathmagic/0800/7digitnice.txt) (3,591 entries) and [7digit.txt](https://erich-friedman.github.io/mathmagic/0800/7digit.txt) (114,455 entries) found:

- **129 new 7-digit nice Friedman numbers** omitted from `7digitnice.txt` ([results/7digitnice_additions_129.txt](results/7digitnice_additions_129.txt)).
- **38 of those 129 are also missing from `7digit.txt`** ([results/7digit_additions_38.txt](results/7digit_additions_38.txt)), including:
  - `1092592 = (109^2 - 5) * 92`
  - `1285000 = (1 + 2^8) * 5000`
  - `2091045 = 209 * (10^4 + 5)`
  - `7022457 = 702^2 / (4 / 57)`
  - `8066448 = 806 * ((6 + 4)^4 + 8)`
- **27 floating-point rounding errors** in `7digitnice.txt` ([results/7digitnice_errata_27.txt](results/7digitnice_errata_27.txt)):
  - **5 invalid entries** (`6835927`, `8397568`, `9765595`, `9765619`, `9765631`) whose published formulas are off by $6^{-8}$ or $9^{-7}$. Searches across 128-bit rationals, 4,096-bit rationals, and multiplicative radicals found no alternate nice expression (additive radicals and nested irrational exponents remain unchecked). All five remain valid non-nice Friedman numbers in `7digit.txt`.
  - **22 valid numbers with broken formulas** (including `4782970..4782979` using $4^{(7^8)^{-2}} \ne 1$, `7529536` using $7^{5^{-512}} \ne 1$, `3764768`, and `9765625`), paired with exact nice replacements.
- **Updated count:** `3,591 - 5 + 129 = 3,715` ([results/7digitnice_updated_3715.txt](results/7digitnice_updated_3715.txt)).

In `7digitnice.txt`, 34 existing entries assume tight unary-minus precedence (`-a^b = (-a)^b`, as in `1310720 = (1+3)^(-1^0+7)*20`), whereas standard precedence reads `-a^b = -(a^b)`. Every formula contributed here wraps unary minus on powers as `-(a^b)`, so both conventions yield the same integer.

### 2. 2-different-digit Friedman numbers

On [0800.html](https://erich-friedman.github.io/mathmagic/0800.html), the sequence of Friedman numbers with exactly two distinct digits stops at `699966`. A 128-bit rational search over all 45 digit pairs gives all 7- and 8-digit terms in that domain ([results/two_digit_friedman_7_8.txt](results/two_digit_friedman_7_8.txt)): 1 seven-digit term and 13 eight-digit terms, of which 9 are nice.

| Digits | N | Exact expression | Nice |
| ---: | ---: | :--- | :---: |
| 7 | `9999991` | `-9 + (9 + 1)^(9 - (9 + 9) / 9)` | No |
| 8 | `11333311` | `(1 + 1 + 3 * 33)^3 * 11` | Yes |
| 8 | `33999933` | `33 * (9 + (-9 / 9 + 93))^3` | Yes |
| 8 | `83883883` | `(8 - 3) * 8^8 - (-3 + 8 + 8)^3` | Yes |
| 8 | `84884444` | `-4 + (-4 + 8^4) * (8 + (8 + 4)^4)` | No |
| 8 | `84884448` | `(-4 + 8^4) * (8 + (8 + 4)^(8 - 4))` | No |
| 8 | `99999889` | `-999 / 9 + (9 + 9 - 8)^8` | No |
| 8 | `99999919` | `9 * (-9 + (9 + 9 / 9)^(9 - 1) / 9)` | Yes |
| 8 | `99999955` | `-9 * 5 + (99 + 9 / 9)^(9 - 5)` | No |
| 8 | `99999988` | `(-9 - 99) / 9 + (9 + 9 - 8)^8` | Yes |
| 8 | `99999989` | `-(9 + 9) / 9 + (9 + 9 / 9)^8 - 9` | Yes |
| 8 | `99999991` | `9 - (9 + 9) + (9 + 9 / 9)^(9 - 1)` | Yes |
| 8 | `99999995` | `(9 + 9 / 9)^9 / (9 + 9 / 9) - 5` | Yes |
| 8 | `99999998` | `-99 / 9 + 9 + (9 + 9 / 9)^8` | Yes |

### 3. Base-10 repdigit Friedman numbers

Let $R(d, n)$ denote the $n$-digit repdigit of $d$'s. Using centroid-peeled meet-in-the-middle over 128-bit exact rationals (with fractional exponents and unary minus, omitting irrational intermediates and values at least $2^{128}$; see [results/repdigit_optimality.txt](results/repdigit_optimality.txt)):

- No shorter repdigit exists below any of the 9 current records on [repdigits.html](https://erich-friedman.github.io/mathmagic/0800/repdigits.html).
- Bruno Curfs' conjectured non-Friedman repdigit $R(3, 10) = 3333333333$ has no solution in this domain.
- Bruno Curfs' $R(1, n)$ formula on `repdigits.html` is stated for $n > 12$, though it works at $n = 12$ too.

| Digit $d$ | Current record $n$ | Table limit $K$ | Checked impossible (128-bit rationals) | Sanity check |
| :---: | :---: | :---: | :---: | :--- |
| 1 | 11 | 10 | $1 \le n \le 10$ | $R(1, 11)$ recovered |
| 2 | 14 | 8 | $1 \le n \le 13$ | not run |
| 3 | 9 | 8 | $1 \le n \le 8$ and $n = 10$ | $R(3, 9)$ recovered |
| 4 | 15 | 9 | $1 \le n \le 14$ | $R(4, 15)$ recovered |
| 5 | 10 | 8 | $1 \le n \le 9$ | $R(5, 10)$ recovered |
| 6 | 16 | 9 | $1 \le n \le 15$ | not run |
| 7 | 14 | 8 | $1 \le n \le 13$ | not run |
| 8 | 14 | 8 | $1 \le n \le 13$ | not run |
| 9 | 8 | 8 | $1 \le n \le 7$ | $R(9, 8) = 99999999$ recovered |

### 4. 6-digit nice Friedman numbers (Unsolved Problem #4)

Searching all 900,000 six-digit integers across 128-bit rationals, fractional exponents, symbolic multiplicative radicals, and intermediate powers above $2^{128}$ recovered all 541 entries in [6digitnice.html](https://erich-friedman.github.io/mathmagic/0800/6digitnice.html) with 0 missed and 0 new ([results/6digitnice_errata.txt](results/6digitnice_errata.txt)). Separate checks ruled out differences of two 3-digit powers above $2^{128}$, near-power roots $(a^k \pm d)^{1/q}$ for $d \le 99$, real additive radicals, and Gaussian or Eisenstein complex powers. This confirms Max Thrasher's completeness result on [Unsolved Problem #4](https://erich-friedman.github.io/mathmagic/unsolved.html) and matches [OEIS A080035](https://oeis.org/A080035) (3, 11, 93, and 541 terms of lengths 3 to 6; 648 total).

- Rule variants: allowing leading zeros adds 0 numbers; allowing $0^0 = 1$ adds 1 number, `470600 = 4 * ((7 + 0)^6 + 0^0)` (absent from [6digit.txt](https://erich-friedman.github.io/mathmagic/0800/6digit.txt)).
- Errata on `6digitnice.html`: `419904` reads `4 * (9 + 9 + 0)^4` and omits the digit `1` (fix: `4 * 1 * (9 + 9 + 0)^4`); `117644` appears before `117643`.
- Errata on `0800.html`: the summary table still lists `530` six-digit nice Friedman numbers instead of `541`, and `114,445` seven-digit Friedman numbers instead of `114,455` (before the 38 additions above).

## Method

All searches enforce the standard rules: no leading zeros in multi-digit concatenations, no $0^0$, and unary minus allowed on any subexpression. Because every reachable value $v$ on a digit block appears with $-v$, the C++20 solvers store only unsigned reduced rationals $p/q \ge 0$ with $\gcd(p, q) = 1$ and $p, q < 2^{128}$, verify rational-valued fractional powers $(p/q)^{r/s}$ via exact integer $s$-th roots, and resolve top-level splits by meet-in-the-middle lookup. For 6-digit nice numbers and the 5 disputed 7-digit entries, a second solver represents irrational roots and powers above $2^{128}$ as exact prime factorizations $\prod p_i^{e_i}$ with $e_i \in \mathbb{Q}$.

## Repository layout

- `Makefile`: builds all C++20 solvers into `build/`, runs tests (`make test`), verifies all result files (`make verify`), and rebuilds the preprint (`make paper`).
- `preprint/`: 4-page write-up ([paper.pdf](preprint/paper.pdf)), LaTeX source ([build/paper.tex](preprint/build/paper.tex)), and build instructions ([README.md](preprint/README.md)).
- `results/`: verified additions, errata, repdigit bounds, two-digit terms, and the merged 3,715-entry 7-digit nice list.
- `src/`:
  - `common/frac.hpp`: shared unsigned 128-bit exact rational arithmetic, exact integer $k$-th roots, and minimal base-power decomposition.
  - `common/radical.hpp`: shared symbolic prime-factorized multiplicative radicals (deterministic 64-bit Miller-Rabin and Pollard rho).
  - `nice_7digit.cpp`: 7-digit nice Friedman audit (`--audit` over 1,000,000 to 9,999,999; `--radical` for 4 self-tests and the 5 disputed entries).
  - `two_digit.cpp`: 7- and 8-digit Friedman numbers with 2 distinct digits (`--digits 7|8|both`).
  - `repdigits.cpp`: centroid-peeled meet-in-the-middle solver for base-10 repdigits (`--d 1..9`, `--maxk`, `--maxn`).
  - `nice_6digit.cpp`: 6-digit nice Friedman search (`--rat`, `--frac`, `--radical`, `--selftest`, `--lead0`, `--00`).
  - `verify.py`: exact symbolic verifier checking all result files under both standard and tight unary-minus precedence, plus all 3,715 entries of `results/7digitnice_updated_3715.txt`.
- `data/`: reference snapshots (`known_6digitnice.txt`, `7digitnice.txt`, `7digit.txt`) from Erich Friedman's site used by the verifier and solvers.

## Verification and build

Build all four C++20 solvers and run all fast checks (4 seven-digit radical self-tests, the 5 disputed 7-digit targets, 7 six-digit radical self-tests, and exact symbolic verification of all result files):

```bash
make all
make test
```

Verify all result files symbolically without compiling C++:

```bash
make verify
```

Rebuild `preprint/paper.pdf` from LaTeX (see [preprint/README.md](preprint/README.md)):

```bash
make paper
```

## References

- Erich Friedman, [Problem of the Month (August 2000): Friedman numbers](https://erich-friedman.github.io/mathmagic/0800.html)
- Erich Friedman, [Unsolved Problems from Math Magic (Problem #4)](https://erich-friedman.github.io/mathmagic/unsolved.html)
- Erich Friedman, [6-digit nice Friedman numbers](https://erich-friedman.github.io/mathmagic/0800/6digitnice.html)
- Erich Friedman, [7-digit nice Friedman numbers](https://erich-friedman.github.io/mathmagic/0800/7digitnice.txt) and [7-digit Friedman numbers](https://erich-friedman.github.io/mathmagic/0800/7digit.txt)
- Erich Friedman, [Repdigit Friedman numbers](https://erich-friedman.github.io/mathmagic/0800/repdigits.html)
- OEIS [A080035](https://oeis.org/A080035) (Nice Friedman numbers)
