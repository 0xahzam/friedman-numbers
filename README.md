# Friedman numbers

A Friedman number has an arithmetic expression that uses its own digits exactly once. A *nice* Friedman number keeps the digits in order. For example, $127=-1+2^7$.

## Papers

| Paper | LaTeX | Supporting work |
| --- | --- | --- |
| [Nice Friedmans have density 1 in bases 5 through 10](papers/density.pdf) | [density.tex](papers/build/density.tex) | [Finite calculation and independent audit](src/density/) |
| [New results and errata on Friedman numbers](papers/errata.pdf) | [errata.tex](papers/build/errata.tex) | [Search results and corrections](results/) |

## Reproduce the results

Run these commands at the repository root.

| Command | What it does |
| --- | --- |
| `make papers` | Build both papers with pdfLaTeX. |
| `make verify` | Check the published corrections and the 3,715 entries with Python. |
| `make all` | Build the four Rust [search programs](src/bin/) in `build/`. |
| `make test` | Run unit tests, solver self-tests, check the five disputed entries and run `make verify`. |
| `make density-check` | Recompute the density table in Python using two recurrences. |
| `make density-audit` | Compare all 54 cases against the independent Rust calculation. |

Use Python 3.9 or later and a Rust 2024 toolchain. Both [the formula verifier](src/verify.py) and [the density checker](src/density/check.py) use the standard library. The Rust programs have no external C dependencies.

## Density in bases 5 through 10

The proof uses integer intermediate values, exact divisions and positive integer exponents. Corollary 6 bounds the number of exceptions. The calculation in Section 6 supplies lower bounds for the count in Section 5. Lemma 4 explains why the same starting integer works at every depth.

Run `python3 src/density/check.py --base 10 --verbose` to inspect the nine decimal starting positions. Each row lists the left and right indices, the number of distinct affine pairs and four sums scaled by $10^{13}$. The checker takes the minimum of each column.

```text
base 10  5633779256300 7744468157359 3295889706200 4512981390070   floor(10^6 W) = 1009268
```

State `(0,1)` gives all four minima and retains 269,697 pairs. Read inwards, the next digits are `975` on the left and `638` on the right. The first two right digits appear as `36` in written order. Both `x + (3 - 6)` and `(-9) + x + 6` give `x - 3`. The checker breaks the tie in total length by keeping the first expression, which uses fewer left digits.

`make density-check` builds the affine pairs twice by removing either the outermost or the innermost operation. It compares the sets for each digit allocation and checks (5.1) with exact fractions. The two recurrences share block values and divisibility tests.

`make density-audit` checks all 54 rows before taking minima. The [Rust audit](src/bin/density_audit.rs) parses words with a `?` for the vacancy and represents each affine function `m * x + c` by its intercept `c` and slope `m`. It uses fixed-width 1024-bit and 1088-bit integer arithmetic for block values and perfect powers, and a sieve for forbidden multipliers. Checked arithmetic guards the 64-bit counts. The audit writes `build/density-audit.txt`.

## Search results

The searches compare against [local copies](data/) of Erich Friedman's [Math Magic lists](https://erich-friedman.github.io/mathmagic/0800.html). Run the programs at the repository root so they can read those files.

| Search | Command |
| --- | --- |
| Seven-digit nice numbers | `build/nice_7digit --audit` for the full range or `--radical` for the disputed entries |
| Six-digit nice numbers | `build/nice_6digit --frac`, `--rat` for integer exponents, or `--radical` for multiplicative radicals |
| Six-digit rule variants | `build/nice_6digit --lead0` for leading zeros or `--00` for $0^0=1$ |
| Two distinct digits | `build/two_digit --digits both` or select `7` or `8` |
| Repdigits | `build/repdigits --d 9 --maxk 8 --maxn 8` sets the digit, table size in digits and maximum length to check |

The [rational arithmetic](src/frac.rs) stores nonnegative reduced fractions and handles signs separately. It checks fractional powers by exact integer roots and caches all base-10 digit substrings up to length 4 across candidates. The default rules allow unary minus and exclude leading zeros and $0^0$. The searches skip operations that overflow 128 bits. The [radical arithmetic](src/radical.rs) can also represent products of factors raised to rational powers. Negative search results apply only within the stated limits.

### Seven-digit nice numbers

The [revised list](results/7digitnice_updated_3715.txt) has 3,715 entries. Starting with [3,591 entries](https://erich-friedman.github.io/mathmagic/0800/7digitnice.txt), we added [129 nice numbers](results/7digitnice_additions_129.txt) and removed five. Of the 129 additions, [38](results/7digit_additions_38.txt) were also missing from the [unrestricted list](https://erich-friedman.github.io/mathmagic/0800/7digit.txt). One example is $1092592=(109^2-5)\times 92$.

Of the [27 incorrect formulas](results/7digitnice_errata_27.txt), 22 have exact replacements. For the other five, the rational and multiplicative radical searches found no nice expression. All five have unrestricted solutions. Additive radicals and nested irrational exponents remain open for these cases.

The verifier checks both conventions for unary minus. In the original list, 34 formulas require `-a^b` to mean `(-a)^b`. New formulas write `-(a^b)` when the minus applies to the power.

### Six-digit nice numbers

The search recovered all 541 numbers on the [six-digit list](https://erich-friedman.github.io/mathmagic/0800/6digitnice.html), in agreement with [OEIS A080035](https://oeis.org/A080035) and Max Thrasher's result for [Problem 4](https://erich-friedman.github.io/mathmagic/unsolved.html). Leading zeros added none. Allowing $0^0=1$ added $470600=4\times((7+0)^6+0^0)$. The [errata](results/6digitnice_errata.txt) cover the missing digit in the formula for 419904, the list order and the summary counts.

### Two distinct digits and repdigits

The search over all 45 digit pairs found [one seven-digit term and 13 eight-digit terms](results/two_digit_friedman_7_8.txt). Nine keep their digits in order.

The [repdigit search](results/repdigit_optimality.txt) found no shorter example for any of the [nine records](https://erich-friedman.github.io/mathmagic/0800/repdigits.html) and no solution for Bruno Curfs' conjectured exception, 3333333333, within the rational search limits. The results file gives the table sizes and lengths checked for each digit.

## Building the papers

Run `make papers/density.pdf` or `make papers/errata.pdf` to build one paper. Use `make -B papers` to rebuild both. The [LaTeX sources](papers/build/) share [paperstyle.sty](papers/build/paperstyle.sty), adapted from *Depositing More Should Not Earn Less* under the [Apache 2.0 license](papers/build/paperstyle.LICENSE). Temporary files go to `build/papers/`.

Both papers use pdfLaTeX with Latin Modern, the AMS packages, microtype, geometry, booktabs, array, enumitem, xcolor, hyperref, bookmark, parskip, etoolbox and caption.

## Citations

```bibtex
@misc{Khan:NiceFriedmans2026,
  author = {Ahzam Khan},
  title = {{Nice Friedmans have density 1 in bases 5 through 10}},
  howpublished = {Preprint, \url{https://github.com/0xahzam/friedman-numbers/blob/main/papers/density.pdf}},
  year = {2026},
  month = {December}
}

@misc{Khan:FriedmanNumbers2026,
  author = {Ahzam Khan},
  title = {{New results and errata on Friedman numbers}},
  howpublished = {\url{https://github.com/0xahzam/friedman-numbers}},
  year = {2026},
  month = {December}
}
```
