# [New results and errata on Friedman numbers](paper.pdf)

Ahzam Khan, December 13, 2026

## Build

Requires `pdflatex` with `lmodern`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `enumitem`, `xcolor`, `hyperref`, and `bookmark`:

```bash
cd build
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
mv paper.pdf ..
rm -f paper.aux paper.log paper.out
```

## Citation

```bibtex
@misc{Khan:FriedmanNumbers2026,
  author = {Ahzam Khan},
  title = {{New results and errata on Friedman numbers}},
  howpublished = {\url{https://github.com/0xahzam/friedman-numbers}},
  year = {2026},
  month = {December}
}
```
