# Limits on gate duration and detuning sensitivity for qubit rotations

**Tingyu Zhang and Yan Cen** · Department of Physics, Fudan University

- [English manuscript (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex)
- [中文论文（PDF）](paper/manuscript_zh.pdf) · [LaTeX 源码](paper/manuscript_zh.tex)
- [Figures](paper/assets/) · [TikZ sources](paper/figures/) · [Captions](paper/figure_captions.tex) · [Bibliography](paper/references.bib)

With a bound on the total transverse drive amplitude, the shortest π gate
that cancels the linear response to static detuning takes 7/3 times as long
as the fastest resonant π pulse. The short-CORPSE sequence attains the bound.
For every target angle the paper gives the minimum sensitivity at each
feasible duration and characterizes all optimal pulses up to and including
the shortest duration for full first-order compensation.

For a 90° gate, the minimum sensitivity increases until a reverse 270° pulse
becomes possible. It then drops to the sensitivity of the fastest pulse. If
the gate may finish early, the same time interval gives a plateau. The paper
also derives a sharp sensitivity gap for continuous angle sweeps at a common
duration and the gate duration that minimizes the leading error in the
joint limit of weak quasistatic detuning and weak Markovian dissipation.

## Reproduce the manuscripts

Use a TeX distribution with latexmk, pdfLaTeX, XeLaTeX, BibTeX, natbib, Latin
Modern, booktabs, amsthm, xpatch, enumitem, placeins, microtype and ctex.
The IOP document class, bibliography style and five PDF figures are included.
Run these commands from the repository root.

```sh
cd paper
latexmk -pdf manuscript.tex
latexmk -xelatex manuscript_zh.tex
```

## Redraw the figures

Both manuscripts use the same vector figures. With a recent LaTeX distribution,
TikZ and the standalone class, run the following commands from the repository
root. Then rebuild both manuscripts.

```sh
cd paper/figures
pdflatex -output-directory=../assets detuning_frontier.tex
pdflatex -output-directory=../assets unit_speed.tex
pdflatex -output-directory=../assets residual_geometry.tex
pdflatex -output-directory=../assets pareto.tex
pdflatex -output-directory=../assets optimal_duration.tex
```

The shared file `figstyle.tex` sets the palette and computes the threshold
for full compensation at 90°. Figure 5 solves the tangency condition by
bisection. PNG previews are optional and can be rendered from the PDFs.

The [original research archive, v1.0.0](https://doi.org/10.5281/zenodo.24154006)
accompanies the earlier manuscript on π gates.
