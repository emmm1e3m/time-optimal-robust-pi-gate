# Minimum detuning sensitivity of transverse qubit rotations at fixed duration

**Tingyu Zhang and Yan Cen** · Department of Physics, Fudan University

- [English manuscript (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex)
- [中文论文（PDF）](paper/manuscript_zh.pdf) · [LaTeX 源码](paper/manuscript_zh.tex)
- [Figures](paper/assets/) · [Figure captions](paper/figure_captions.tex) · [Bibliography](paper/references.bib)

How small can the quadratic detuning error of a qubit gate be at a prescribed
duration? The paper gives the exact minimum for rotations about any transverse
axis under a bound on the total drive amplitude. It characterizes all optimal
pulses up to and including the first cancellation of the linear response.

For a 90° gate, the minimum sensitivity increases until a reverse 270° pulse
becomes possible. It then drops to the sensitivity of the fastest pulse. If
the gate may finish early, the same time interval gives a plateau. The paper
also derives a sharp sensitivity gap for continuous angle sweeps at a common
duration and the optimal duration in the presence of weak dissipation.

## Reproduce the manuscripts

Use a TeX distribution with latexmk, pdfLaTeX, XeLaTeX, BibTeX, natbib, Latin
Modern, booktabs, capt-of, placeins, microtype and ctex. The IOP document class,
bibliography style and three PDF figures are included. Run these commands from
the repository root.

```sh
cd paper
latexmk -pdf manuscript.tex
latexmk -xelatex manuscript_zh.tex
```

## Redraw the figures

Both manuscripts use the same figures. The scripts evaluate the formulas in
the paper directly. The first draws the two projection geometries in figure 2.
The second plots the fixed-duration and deadline bounds in figure 1 and solves
for the transition in optimal duration in figure 3. Run from the repository root.

```sh
python -m pip install -r requirements.txt
python paper/build_figure.py
python paper/plot_frontier_figures.py
```

The [original research archive, v1.0.0](https://doi.org/10.5281/zenodo.24154006)
accompanies the earlier manuscript on π gates.
