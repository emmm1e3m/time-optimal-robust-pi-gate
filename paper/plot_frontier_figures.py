"""由定长最小灵敏度和主导阶选时公式生成图 1、3。"""
import argparse
from math import asin, cos, pi, sin
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt


BLUE, ORANGE, TEAL, PURPLE = "#2464A2", "#C2601C", "#087E78", "#7449A6"
INK, AXIS, GRID = "#152C42", "#607386", "#DAE2EA"
DURATION = r"Duration $T/T_\pi$"
SENSITIVITY = r"Detuning sensitivity $\chi$"
THETA = pi / 2
S = sin(THETA / 2)
D = 2 * pi - THETA
L_STAR = 2 * pi + THETA - 4 * asin(S / 2)
CHI_0 = 2 * S**2 / 3
FAST, REV, STAR = THETA / pi, D / pi, L_STAR / pi


def long_branch(length):
    """返回下降支的灵敏度和其关于 L 的负导数。"""
    q = (2 * pi + THETA - length) / 4
    g = 4 * sin(q) - 2 * S
    return g**2 / 6, g * cos(q) / 3


def transition():
    # 对 90° 门，Δ 从正到负严格递减。二分到双精度无法再细分。
    left, right = D, L_STAR
    while True:
        mid = (left + right) / 2
        chi, p = long_branch(mid)
        if mid == left or mid == right:
            return mid, chi, p
        if chi + (mid - THETA) * p > CHI_0:
            left = mid
        else:
            right = mid


def panels(title_a, title_b):
    fig, axes = plt.subplots(1, 2, figsize=(153 / 25.4, 2.95))
    fig.subplots_adjust(left=.103, right=.978, bottom=.176, top=.886, wspace=.36)
    for ax, title in zip(axes, ("(a)  " + title_a, "(b)  " + title_b)):
        ax.set_title(title, loc="left", fontsize=10, pad=7)
        ax.grid(axis="y", color=GRID, lw=.5)
    return fig, axes


def mark(ax, x, y, shape, color, *, hollow=False):
    ax.plot(x, y, shape, ms=5.4 if shape == "^" else 5,
            mfc="white" if hollow else color, mec=color if hollow else "white",
            mew=1.2 if hollow else .55, zorder=5, clip_on=False)


def frontier(ax, end):
    # 分开作图，跳点处同一横坐标上的两个值分别是左极限和实际值。
    short = np.linspace(THETA, D, 301)
    chi = (4 * np.sin((short + THETA) / 4) - 2 * S)**2 / 6
    ax.plot(short / pi, chi, color=BLUE)
    length = np.linspace(D, L_STAR, 301)
    values = [long_branch(t)[0] for t in length]
    ax.plot([*length / pi, end], [*values, 0], color=BLUE)
    mark(ax, REV, chi[-1], "o", BLUE, hollow=True)
    mark(ax, REV, CHI_0, "o", BLUE)
    mark(ax, FAST, CHI_0, "s", PURPLE)
    mark(ax, STAR, 0, "^", TEAL)
    ax.set(ylabel=SENSITIVITY, ylim=(-.064, 1.214))
    ax.set_yticks([0, 1/3, 2/3, 1], ["0", "1/3", "2/3", "1"])


def plot_frontier():
    fig, (ax, angles) = panels(r"Sensitivity of $X_{\pi/2}$", "Duration thresholds")
    for panel in ax, angles:
        panel.set(xlim=(-.07, 2.5), xlabel=r"Time in units of $T_\pi$")
        panel.set_xticks([0, .5, 1, 1.5, 2, 2.5], ["0", "0.5", "1", "1.5", "2", "2.5"])

    frontier(ax, 2.5)
    ax.plot([FAST, REV], [CHI_0, CHI_0], color=ORANGE, ls=(0, (3.5, 2)))
    ax.text(.07, .945, "Fixed\nduration", color=BLUE, va="top")
    ax.text(1.08, .399, "By deadline", ha="center", color=ORANGE)
    ax.text(FAST, .207, r"$T_{\mathrm{fast}}$", ha="center", color=PURPLE)
    ax.text(REV - .10, .207, r"$T_{\mathrm{rev}}$", ha="center", color=BLUE)
    ax.text(STAR + .04, .085, r"$T_*$", ha="center", color=TEAL)
    ax.text(1.60, 1.114, f"{(4 - 2*S)**2 / 6:.3f}", va="center", color=BLUE)

    theta = np.linspace(0, pi, 501)
    star = 2 * pi + theta - 4 * np.arcsin(np.sin(theta / 2) / 2)
    degrees = np.rad2deg(theta)
    angles.plot(theta / pi, degrees, color=PURPLE)
    angles.plot(2 - theta / pi, degrees, color=BLUE)
    angles.plot(star / pi, degrees, color=TEAL)
    for x, shape, color in [(FAST, "s", PURPLE), (REV, "o", BLUE), (STAR, "^", TEAL)]:
        mark(angles, x, 90, shape, color)
    for x in (0, 2):
        mark(angles, x, 0, "o", INK, hollow=True)
    for x in (1, 7/3):
        mark(angles, x, 180, "o", INK)
    angles.text(.20, 111, r"$T_{\mathrm{fast}}$", color=PURPLE)
    angles.text(1.56, 111, r"$T_{\mathrm{rev}}$", color=BLUE)
    angles.text(2.18, 111, r"$T_*$", color=TEAL)
    angles.text(2.20, 180, "7/3", va="center", ha="right",
                bbox=dict(facecolor="white", edgecolor="none", pad=.8))
    angles.set(ylabel=r"Rotation angle $\theta$ (°)", ylim=(-8, 192),
               yticks=[0, 45, 90, 135, 180])
    fig.align_xlabels()
    return fig


def plot_optimum():
    critical, chi_c, ratio_c = transition()
    time_c = critical / pi
    fig, (ax, cost) = panels("Optimal duration", r"Tangency at $\lambda_c$")
    # 用 L 参数化单调分支 λ = p(L)，无需对每个 λ 重新求根。
    lengths = np.linspace(L_STAR, critical, 201)
    ratios = [long_branch(t)[1] for t in lengths]
    ax.plot(ratios, lengths / pi, color=TEAL)
    ax.plot([ratio_c, .12], [FAST, FAST], color=PURPLE)
    ax.plot([ratio_c, ratio_c], [.34, time_c], color=AXIS, lw=.7, ls=(0, (3, 3)))
    ax.annotate("", (0, 2.26), (0, STAR), arrowprops=dict(
        arrowstyle="-|>", color=TEAL, lw=1.25, shrinkA=0, shrinkB=0, mutation_scale=8))
    mark(ax, 0, STAR, "^", TEAL)
    mark(ax, ratio_c, time_c, "D", INK)
    mark(ax, ratio_c, FAST, "s", PURPLE)
    ax.text(.007, 2.116, r"$T_*$", color=TEAL)
    ax.text(.078, time_c, r"$T_c$", va="center")
    ax.text(.065, 1.755, "Partial\ncompensation", color=TEAL, va="center", ha="right")
    ax.text(.065, .65, "Fastest pulse", color=PURPLE, ha="right")
    ax.text(.078, .65, r"$T_{\mathrm{fast}}$", color=PURPLE)
    ax.text(.065, 1.21, rf"$\lambda_c \simeq {ratio_c:.5f}$", ha="right")
    ax.set(xlim=(-.006, .12), ylim=(.34, 2.35), xlabel=r"Noise ratio $\lambda$",
           ylabel=r"Optimal duration $T_{\mathrm{opt}}/T_\pi$")
    ax.set_xticks([0, .03, .06, .09, .12], ["0", "0.03", "0.06", "0.09", "0.12"])
    ax.set_yticks([.5, 1, 1.5, 2], ["0.5", "1", "1.5", "2"])

    # 横轴为 T/Tπ，等误差线的斜率多出因子 π。
    def tangent(panel, left, right):
        x = np.array([left, right])
        panel.plot(x, CHI_0 - pi * ratio_c * (x - FAST),
                   color=ORANGE, ls=(0, (3, 2)), lw=1.35)
        mark(panel, time_c, chi_c, "D", INK)

    frontier(cost, 2.5)
    tangent(cost, FAST, 2.5)
    cost.set(xlim=(.37, 2.5), ylim=(-.128, 1.214), xlabel=DURATION)
    cost.set_xticks([.5, 1, 1.5, 2, 2.5], ["0.5", "1", "1.5", "2", "2.5"])
    cost.text(.45, .157, r"$T_{\mathrm{fast}}$", color=PURPLE)
    cost.text(1.13, .804, r"$\chi_{\min}$", color=BLUE)
    cost.text(.855, .227, "Equal error", rotation=-18, rotation_mode="anchor",
              color=ORANGE, va="top")
    # 临界切点与首个零点相距仅约 0.08 Tπ，放大后分别标明。
    zoom = cost.inset_axes([.60, .574, .375, .377])
    x = np.linspace(1.875, STAR, 101)
    zoom.plot([*x, 2.1], [*(long_branch(pi * t)[0] for t in x), 0], color=BLUE)
    tangent(zoom, x[0], 2.1)
    mark(zoom, STAR, 0, "^", TEAL)
    zoom.set(xlim=(x[0], 2.1), ylim=(-.011, .043))
    zoom.set_xticks([1.9, 2.05], ["1.90", "2.05"])
    zoom.set_yticks([0, .02], ["0", "0.02"])
    zoom.tick_params(axis="both", labelsize=8, length=2, pad=2)
    zoom.text(time_c, .023, r"$T_c$", ha="center")
    zoom.text(STAR, .010, r"$T_*$", ha="center", color=TEAL)
    fig.align_xlabels()
    return fig


def build(output):
    output.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans", "font.size": 9,
        "axes.labelsize": 9, "xtick.labelsize": 8.5, "ytick.labelsize": 8.5,
        "text.color": INK, "axes.labelcolor": INK, "xtick.color": INK, "ytick.color": INK,
        "axes.edgecolor": AXIS, "axes.linewidth": .65, "axes.axisbelow": True,
        "xtick.major.width": .65, "ytick.major.width": .65, "lines.linewidth": 1.7,
        "lines.solid_capstyle": "round", "pdf.fonttype": 42, "path.simplify": False,
    })
    for name, plot in [("detuning_frontier", plot_frontier), ("optimal_duration", plot_optimum)]:
        fig = plot()
        fig.savefig(output / f"{name}.pdf", metadata={"CreationDate": None})
        fig.savefig(output / f"{name}.png", dpi=300)
        plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent / "assets")
    build(parser.parse_args().output_dir)
