"""从随稿数据绘制图 1 和图 5–7。"""
import argparse
import json
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

PI = np.pi
TEAL, ORANGE, PURPLE = "#087F8C", "#D87928", "#7357A5"
INK, GRAY, LIGHT = "#17212B", "#73808B", "#D7DDE1"


def chi(length):
    return (4 * np.cos((np.asarray(length) - PI) / 4) - 2) ** 2 / 6


def style():
    plt.rcParams.update({
        "font.family": "Arial", "mathtext.fontset": "dejavusans", "font.size": 10,
        "axes.labelsize": 10, "xtick.labelsize": 9.5, "ytick.labelsize": 9.5,
        "text.color": INK, "axes.labelcolor": INK, "xtick.color": INK,
        "ytick.color": INK, "axes.edgecolor": GRAY, "axes.spines.top": False,
        "axes.spines.right": False, "axes.linewidth": .65, "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def finish(fig, axes, output, name):
    for ax in axes:
        ax.tick_params(length=3, width=.65)
        ax.set_axisbelow(True)
        ax.grid(axis="y", color=LIGHT, lw=.55, alpha=.6)
    fig.savefig(output / f"{name}.pdf")
    fig.savefig(output / f"{name}.png", dpi=300)
    plt.close(fig)


def plot_frontier(report, output):
    duration = [point["L_over_pi"] for point in report["frontier"]]
    sensitivity = [point["chi_min"] for point in report["frontier"]]
    # 反解 χ=χ_rect/2，得到导读点的精确横坐标。
    half_time = 1 + 4 / PI * np.arccos((1 + 1 / np.sqrt(2)) / 2)
    fig, ax = plt.subplots(figsize=(5.5, 2.85))
    fig.subplots_adjust(left=.14, right=.96, bottom=.19, top=.95)
    ax.fill_between(duration, 0, sensitivity, color="#E4EBEE", zorder=0)
    ax.plot(duration, sensitivity, color=TEAL, lw=2.0, zorder=3,
            label="Same-axis three-segment pulses")
    ax.plot([1, half_time, half_time], [1 / 3, 1 / 3, 0],
            color=GRAY, lw=.9, ls=(0, (4, 3)))
    ax.scatter([1, 7 / 3], [2 / 3, 0], color=INK, s=29, zorder=4, clip_on=False)
    ax.scatter(half_time, 1 / 3, facecolors="white", edgecolors=TEAL,
               linewidths=1.5, s=36, zorder=4)
    ax.annotate(r"Rectangular $\pi$ pulse", (1, 2 / 3), xytext=(5, 5),
                textcoords="offset points", va="bottom")
    ax.annotate("Short-CORPSE", (7 / 3, 0), xytext=(-1, 29),
                textcoords="offset points", ha="right", va="bottom",
                arrowprops={"arrowstyle": "-", "color": GRAY, "lw": .7, "shrinkB": 4})
    ax.annotate("Half sensitivity", (half_time, 1 / 3), xytext=(8, 5),
                textcoords="offset points", va="bottom", color=TEAL)
    ax.text(1.085, .16, "Unattainable for all\nallowed transverse drives",
            fontsize=9.5, color="#4F5E68", va="center", linespacing=1.3)
    ax.set(xlim=(1, 7 / 3), ylim=(0, .76), xlabel=r"Gate duration $T/T_\pi$",
           ylabel=r"Detuning sensitivity $\chi$")
    ax.set_xticks([1, 1.5, half_time, 2, 7 / 3], ["1", "1.5", f"{half_time:.2f}", "2", r"$7/3$"])
    ax.set_yticks([0, 1 / 3, 2 / 3], ["0", r"$1/3$", r"$2/3$"])
    ax.legend(loc="upper right", frameon=False, fontsize=9.5, borderaxespad=.1)
    finish(fig, [ax], output, "detuning_frontier")


def plot_working_points(report, output):
    critical = report["transition"]
    rows = report["working_points"]
    ratios = np.array([row["lambda"] for row in rows])
    highlight = report["highlight"]
    xticks = [0, .04, .08, .12, .16, .20, .24]
    xticklabels = ["0", "0.04", "0.08", "0.12", "0.16", "0.20", "0.24"]

    lambda_c, length_c = critical["lambda"], critical["L_over_pi"]
    fig, (ax, frontier_ax) = plt.subplots(1, 2, figsize=(6.05, 2.40))
    fig.subplots_adjust(left=.115, right=.967, bottom=.22, top=.86, wspace=.54)

    # 横轴采用 L/π；与矩形脉冲等误差的直线斜率因此为 −πλ_c。
    duration = np.unique([point["L_over_pi"] for point in report["frontier"]] + [length_c])
    same_error = chi(PI) - PI * lambda_c * (duration - 1)
    rectangle = dict(marker="s", color=PURPLE, ms=5.7, mec="white", mew=.65,
                     linestyle="none", zorder=5, clip_on=False)
    interior = dict(marker="D", color=TEAL, ms=6.1, mec="white", mew=.65,
                    linestyle="none", zorder=5, clip_on=False)
    frontier_ax.plot(duration, chi(PI * duration), color=TEAL, lw=1.85,
                     label="Sensitivity frontier")
    frontier_ax.plot(duration, same_error, color=PURPLE, lw=1.45,
                     ls=(0, (4, 2.5)), label="Constant gate infidelity")
    frontier_ax.plot(1, chi(PI), **rectangle)
    frontier_ax.plot(length_c, chi(critical["L"]), **interior)
    frontier_ax.annotate(r"Rectangular $\pi$ pulse", (1, chi(PI)), xytext=(5, 5),
                         textcoords="offset points", va="bottom", color=PURPLE, fontsize=8.3)
    frontier_ax.text(2.08, .255, "Partial\ncompensation", ha="center", va="bottom",
                     color=TEAL, fontsize=8.3, linespacing=1.08,
                     bbox={"facecolor": "white", "edgecolor": "none", "pad": .8})
    frontier_ax.set(xlim=(1, 7 / 3), ylim=(-.095, .79), xlabel=r"Duration $L/\pi$",
                    ylabel=r"Detuning sensitivity $\chi$")
    frontier_ax.set_xticks([1, 1.5, length_c, 7 / 3], ["1", "1.5", r"$L_c/\pi$", r"$7/3$"])
    frontier_ax.set_yticks([0, 1 / 3, 2 / 3], ["0", r"$1/3$", r"$2/3$"])
    frontier_ax.legend(loc="lower left", bbox_to_anchor=(0, .055), frameon=False,
                       fontsize=8.3, handlelength=1.7, handletextpad=.5, labelspacing=.35)
    frontier_ax.set_title(r"(b) Tangency at $\lambda_c$", loc="left", fontsize=10, pad=7)

    partial = [row for row in rows if row["lambda"] <= lambda_c]
    ax.plot([lambda_c, lambda_c], [1, length_c], color=GRAY, lw=.85,
            ls=(0, (3, 3)), zorder=1)
    ax.plot([row["lambda"] for row in partial],
            [max(row["minimizer_L_over_pi"]) for row in partial], color=TEAL, lw=2)
    ax.plot([lambda_c, ratios[-1]], [1, 1], color=PURPLE, lw=2)
    ax.plot(lambda_c, 1, **rectangle)
    ax.plot(lambda_c, length_c, **interior)
    ax.text(.014, 1.94, "Partial compensation", color=TEAL, fontsize=8.3)
    ax.text(.209, 1.11, "Rectangular\n" + r"$\pi$ pulse", color=PURPLE, fontsize=8.3,
            ha="center", va="bottom", linespacing=1.1,
            bbox={"facecolor": "white", "edgecolor": "none", "pad": 1.1})
    ax.set(xlim=(0, ratios[-1]), ylim=(.87, 2.45), xlabel=r"Noise ratio $\lambda$",
           ylabel=r"Optimal duration $L_{\rm opt}/\pi$")
    ax.set_xticks([0, .08, lambda_c, .24], ["0", "0.08", r"$\lambda_c$", "0.24"])
    ax.set_yticks([1, 1.5, length_c, 7 / 3], ["1", "1.5", r"$L_c/\pi$", r"$7/3$"])
    ax.set_title("(a) Optimal gate duration", loc="left", fontsize=10, pad=7)
    finish(fig, [frontier_ax, ax], output, "optimal_duration")

    fig, ax = plt.subplots(figsize=(4.4, 2.45))
    fig.subplots_adjust(left=.16, right=.96, bottom=.21, top=.96)
    # 将两条端点虚线叠在实线上，重合区仍可辨认。
    ax.plot(ratios, [row["budget_over_s2"] for row in rows],
            color=TEAL, lw=2.2, label="Minimum over duration")
    ax.plot(ratios, [row["ordinary_pi_budget_over_s2"] for row in rows],
            color=PURPLE, lw=1.4, ls=(0, (4, 2.5)), label=r"Rectangular $\pi$ pulse")
    ax.plot(ratios, [row["short_corpse_budget_over_s2"] for row in rows],
            color=ORANGE, lw=1.4, ls=(0, (1.3, 2)), label="Short-CORPSE")
    ax.scatter(highlight["lambda"], highlight["budget_over_s2"], s=24,
               facecolor=TEAL, edgecolor=INK, linewidth=.5, zorder=4)
    ax.annotate(r"$\lambda_0=1/(2\pi)$" + f"\n{highlight['relative_gain']:.2%} below the better endpoint",
                (highlight["lambda"], highlight["budget_over_s2"]), xytext=(.163, .48),
                fontsize=9, linespacing=1.35, ha="center", va="top",
                arrowprops={"arrowstyle": "-", "color": GRAY, "lw": .8, "shrinkB": 4})
    ax.set(xlim=(0, ratios[-1]), ylim=(0, 1.82), xlabel=r"Noise ratio $\lambda$",
           ylabel=r"Leading error budget / $s^2$")
    ax.set_xticks(xticks, xticklabels)
    ax.set_yticks([0, .5, 1, 1.5], ["0", "0.5", "1.0", "1.5"])
    ax.legend(frameon=True, facecolor="white", edgecolor="none", framealpha=1,
              fontsize=9, loc="upper left", handlelength=2.4, borderaxespad=.2, labelspacing=.33)
    finish(fig, [ax], output, "optimal_budget")


def plot_channel(report, output):
    fig, axes = plt.subplots(1, 3, figsize=(7.2, 3.25))
    fig.subplots_adjust(left=.085, right=.972, bottom=.20, top=.80, wspace=.40)
    for index, (ax, row) in enumerate(zip(axes, report["rows"])):
        points = row["values"]
        length = [point["L_over_pi"] for point in points]
        full = [1000 * point["full_infidelity"] for point in points]
        budget = [1000 * point["leading_infidelity"] for point in points]
        ax.plot(length, full, color=TEAL, lw=1.7, zorder=2)
        ax.plot(length, budget, color=ORANGE, lw=1.3, ls=(0, (4, 2.5)), zorder=3)
        ax.plot(length[::8], full[::8], linestyle="none", marker="o", ms=3.5,
                mfc="white", mec=TEAL, mew=.9, zorder=4)
        for point in row["markers"]:
            is_optimum = any(abs(point["L_over_pi"] - optimum) < 1e-12
                             for optimum in row["analytic_minimizer_L_over_pi"])
            ax.plot(point["L_over_pi"], point["full_infidelity"] * 1000,
                    marker="D" if is_optimum else "s", ms=5.5 if is_optimum else 4.3,
                    color=INK, mfc=INK if is_optimum else "white", mew=.9,
                    linestyle="none", clip_on=False, zorder=6)
        if index == 0:
            ax.text(1.035, .72, r"Ordinary $\pi$", fontsize=9, va="top")
            ax.text(2.31, .35, "Short-\nCORPSE", fontsize=9, ha="right", linespacing=1.05)
            ax.text(1.66, .09, r"$L_{\rm opt}=2.30\pi$", fontsize=9.3)
            ax.set_ylim(.055, .80)
            ax.set_yticks([.1, .3, .5, .7])
        elif index == 1:
            ax.text(1.035, 1.085, r"Ordinary $\pi$", fontsize=9, va="top")
            ax.text(2.31, 1.20, "Short-\nCORPSE", fontsize=9, ha="right", va="bottom", linespacing=1.05)
            ax.text(2.22, 1.075, r"$L_c\simeq2.047\pi$", fontsize=9.3, ha="right", va="top")
            ax.text(1.66, 1.285, r"Ordinary $\pi$:" + "\n" + r"$0.234\%$ below partial",
                    fontsize=9, ha="center", va="center", linespacing=1.3)
            ax.set_ylim(1.035, 1.34)
            ax.set_yticks([1.05, 1.15, 1.25])
        else:
            ax.text(1.22, 1.265, r"Ordinary $\pi$" + "\n" + r"$L_{\rm opt}=\pi$", fontsize=9, va="top", linespacing=1.3)
            ax.text(2.31, 1.49, "Short-CORPSE", fontsize=9, ha="right")
            ax.set_ylim(1.20, 1.54)
            ax.set_yticks([1.2, 1.3, 1.4, 1.5])
        ax.set(xlim=(1, 7 / 3), xlabel=r"Duration $L/\pi$")
        ax.set_xticks([1, 1.5, 2, 7 / 3], ["1", "1.5", "2", r"$7/3$"])
        label = [r"$\lambda=0.025$", r"$\lambda=\lambda_c\simeq0.176$", r"$\lambda=0.22$"][index]
        ax.set_title(f"({chr(97 + index)}) " + label, loc="left", fontsize=10.5, pad=8)
    axes[0].set_ylabel(r"Average gate infidelity ($10^{-3}$)")
    handles = [Line2D([], [], color=TEAL, lw=1.7, marker="o", ms=3.5, mfc="white", label="Full channel"),
               Line2D([], [], color=ORANGE, lw=1.3, ls=(0, (4, 2.5)), label="Leading budget"),
               Line2D([], [], color=INK, marker="D", ms=5, ls="none", label="Leading-budget choice")]
    fig.legend(handles=handles, loc="upper center", bbox_to_anchor=(.54, .99),
               frameon=False, ncol=3, fontsize=9.5, handlelength=2, columnspacing=1.2)
    finish(fig, axes, output, "frontier_full_channel")


def build(data_dir, output):
    frontier = json.loads((data_dir / "frontier_working_point.json").read_text(encoding="utf-8"))
    channel = json.loads((data_dir / "frontier_full_channel.json").read_text(encoding="utf-8"))
    output.mkdir(parents=True, exist_ok=True)
    style()
    plot_frontier(frontier, output)
    plot_working_points(frontier, output)
    plot_channel(channel, output)


if __name__ == "__main__":
    assets = Path(__file__).resolve().parent / "assets"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=assets)
    parser.add_argument("--output-dir", type=Path, default=assets)
    args = parser.parse_args()
    build(args.data_dir, args.output_dir)
