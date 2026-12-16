# Time cost of first-order detuning compensation for qubit π gates

**Tingyu Zhang and Yan Cen** · Department of Physics, Fudan University

- [English manuscript (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex)
- [中文论文（PDF）](paper/manuscript_zh.pdf) · [LaTeX 源码](paper/manuscript_zh.tex)
- [Figures and figure data](paper/assets/) · [Figure captions](paper/figure_captions.tex) · [Bibliography](paper/references.bib)

Under a bound on the total transverse drive amplitude, the paper gives the
shortest duration of a full qubit π gate for each prescribed level of
first-order detuning compensation. The minimum time to halve the quadratic
detuning coefficient of average gate infidelity is about 1.70 times the
shortest resonant gate duration. The minimum time for complete first-order
cancellation is 7/3 times that duration. The same bound determines how
much compensation minimizes the leading gate error when weak,
drive-independent dissipation competes with quasistatic detuning.

## Reproduce the manuscripts

Use a TeX distribution with pdfLaTeX, XeLaTeX, BibTeX, natbib, Latin Modern,
booktabs and ctex. The IOP document class, bibliography style and seven PDF figures
are included. Run these commands from the repository root.

```sh
cd paper
latexmk -pdf manuscript.tex
latexmk -xelatex manuscript_zh.tex
```

## Redraw the figures

The English and Chinese manuscripts use the same figures. Figures 2–4 are
geometric constructions. Figures 1 and 5–7 use the [duration and sensitivity
data](paper/assets/frontier_working_point.json) and [finite-noise channel
data](paper/assets/frontier_full_channel.json). To redraw them, run the
following commands from the repository root.

```sh
python -m pip install -r requirements.txt
python paper/build_figure.py
python paper/plot_frontier_figures.py
```

The [original research archive, v1.0.0](https://doi.org/10.5281/zenodo.24154006)
accompanies the earlier manuscript.
