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
TEAL, ORANGE, PURPLE = "#087F8C", "#B75910", "#7357A5"
INK, GRAY, LIGHT = "#17212B", "#73808B", "#D7DDE1"
DURATION = r"Gate duration $T/T_\pi$"


def chi(length):
    return (4 * np.cos((np.asarray(length) - PI) / 4) - 2) ** 2 / 6


def style():
    plt.rcParams.update({
        "font.family": "Arial", "mathtext.fontset": "cm", "font.size": 10,
        "axes.labelsize": 11, "text.color": INK, "axes.labelcolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.edgecolor": GRAY,
        "axes.spines.top": True, "axes.spines.right": True, "axes.linewidth": .65,
        "xtick.major.width": .65, "ytick.major.width": .65, "axes.axisbelow": True,
        "pdf.fonttype": 42, "ps.fonttype": 42,
    })


def finish(fig, output, name):
    for ax in fig.axes:
        ax.grid(axis="y", color=LIGHT, lw=.52, alpha=.75)
    fig.savefig(output / f"{name}.pdf")
    fig.savefig(output / f"{name}.png", dpi=300)
    plt.close(fig)


def plot_frontier(report, output):
    duration = [point["L_over_pi"] for point in report["frontier"]]
    sensitivity = [point["chi_min"] for point in report["frontier"]]
    # 反解 χ=χ_rect/2，得到半灵敏度点的精确横坐标。
    half = 1 + 4 / PI * np.arccos((1 + 1 / np.sqrt(2)) / 2)
    fig, ax = plt.subplots(figsize=(5.9, 3.03))
    fig.subplots_adjust(left=.13, right=.955, bottom=.19, top=.956)
    ax.fill_between(duration, 0, sensitivity, color="#E4EBEE", zorder=0)
    ax.plot(duration, sensitivity, color=TEAL, lw=2, label="Single-axis three-segment pulses")
    ax.plot([1, half, half], [1 / 3, 1 / 3, 0], color=GRAY, lw=.86, ls=(0, (4, 3)))
    ax.scatter(1, 2 / 3, marker="s", s=30, color=PURPLE, zorder=5, clip_on=False)
    ax.scatter(7 / 3, 0, s=32, color=ORANGE, zorder=5, clip_on=False)
    ax.scatter(half, 1 / 3, facecolors="white", edgecolors=TEAL, linewidths=1.5, s=34, zorder=5)
    ax.text(1.026, .707, r"Rectangular $\pi$ pulse", color=PURPLE)
    ax.text(7 / 3 - .022, .133, "Short-CORPSE", color=ORANGE, ha="right")
    ax.text(half + .033, .363, "Half sensitivity", color=TEAL)
    ax.text(1.075, .137, "Unattainable", color="#4F5E68")
    ax.legend(loc="upper right", frameon=False, fontsize=9.5, handlelength=1.7,
              handletextpad=.55, borderaxespad=.32)
    ax.set(xlim=(1, 7 / 3), ylim=(0, .79), xlabel=DURATION, ylabel=r"Detuning sensitivity $\chi$")
    ax.set_xticks([1, 1.5, half, 2, 7 / 3], ["1", "1.5", f"{half:.2f}", "2", r"$7/3$"])
    ax.set_yticks([0, 1 / 3, 2 / 3], ["0", r"$1/3$", r"$2/3$"])
    finish(fig, output, "detuning_frontier")


def plot_working_points(report, output):
    critical = report["transition"]
    rows = report["working_points"]
    ratios = np.array([row["lambda"] for row in rows])
    lambda_c, time_c = critical["lambda"], critical["L_over_pi"]
    fig, (ax, frontier_ax) = plt.subplots(1, 2, figsize=(7.05, 2.80))
    fig.subplots_adjust(left=.113, right=.965, bottom=.22, top=.855, wspace=.50)
    rectangle = dict(marker="s", color=PURPLE, ms=6, mec="white", mew=.65,
                     linestyle="none", zorder=5, clip_on=False)
    interior = dict(marker="D", color=TEAL, ms=6.3, mec="white", mew=.65,
                    linestyle="none", zorder=5, clip_on=False)

    # 临界点两个时长并列，较长者在部分补偿分支上。
    partial = [row for row in rows if row["lambda"] <= lambda_c]
    ax.plot([lambda_c, lambda_c], [1, time_c], color=GRAY, lw=.85, ls=(0, (3, 3)), zorder=1)
    ax.plot([row["lambda"] for row in partial],
            [max(row["minimizer_L_over_pi"]) for row in partial], color=TEAL, lw=2)
    ax.plot([lambda_c, ratios[-1]], [1, 1], color=PURPLE, lw=2)
    ax.plot(lambda_c, 1, **rectangle)
    ax.plot(lambda_c, time_c, **interior)
    ax.text(.014, 1.91, "Partial compensation", color=TEAL, fontsize=9.3)
    ax.annotate(r"Rectangular $\pi$ pulse", (lambda_c, 1), xytext=(-7, 5), ha="right",
                textcoords="offset points", va="bottom", color=PURPLE, fontsize=9.3)
    ax.set(xlim=(0, ratios[-1]), ylim=(.87, 2.45), xlabel=r"Noise ratio $\lambda$", ylabel=DURATION)
    ax.set_xticks([0, .08, lambda_c, .24], ["0", "0.08", r"$\lambda_c$", "0.24"])
    ax.set_yticks([1, 1.5, time_c, 7 / 3], ["1", "1.5", f"{time_c:.3f}", r"$7/3$"])
    ax.set_title("(a) Optimal gate duration", loc="left", fontsize=11.3, pad=7)

    # 横轴为 T/Tπ=L/π，与矩形脉冲等误差的直线斜率为 −πλ_c。
    duration = np.unique([point["L_over_pi"] for point in report["frontier"]] + [time_c])
    same_error = chi(PI) - PI * lambda_c * (duration - 1)
    frontier_ax.plot(duration, chi(PI * duration), color=TEAL, lw=2, label="Sensitivity frontier")
    frontier_ax.plot(duration, same_error, color=PURPLE, lw=1.45,
                     ls=(0, (4, 2.5)), label="Constant gate infidelity")
    frontier_ax.plot(1, chi(PI), **rectangle)
    frontier_ax.plot(time_c, chi(critical["L"]), **interior)
    frontier_ax.annotate(r"Rectangular $\pi$ pulse", (1, chi(PI)), xytext=(5, 5),
                         textcoords="offset points", va="bottom", color=PURPLE, fontsize=9.3)
    frontier_ax.text(time_c, .365, "Partial\ncompensation", ha="center", va="bottom",
                     color=TEAL, fontsize=9.3, linespacing=1.08)
    frontier_ax.set(xlim=(1, 7 / 3), ylim=(-.105, .81), xlabel=DURATION,
                    ylabel=r"Detuning sensitivity $\chi$")
    frontier_ax.set_xticks([1, 1.5, time_c, 7 / 3], ["1", "1.5", f"{time_c:.3f}", r"$7/3$"])
    frontier_ax.set_yticks([0, 1 / 3, 2 / 3], ["0", r"$1/3$", r"$2/3$"])
    frontier_ax.legend(loc="lower left", bbox_to_anchor=(0, .076), frameon=False,
                       fontsize=9.2, handlelength=1.7, handletextpad=.5, labelspacing=.35)
    frontier_ax.set_title(r"(b) Tangency at $\lambda_c$", loc="left", fontsize=11.3, pad=7)
    fig.align_xlabels()
    finish(fig, output, "optimal_duration")

    highlight = report["highlight"]
    fig, ax = plt.subplots(figsize=(5.05, 2.81))
    fig.subplots_adjust(left=.16, right=.954, bottom=.21, top=.96)
    # 将两条端点虚线叠在实线上，重合区仍可辨认。
    ax.plot(ratios, [row["budget_over_s2"] for row in rows],
            color=TEAL, lw=2.2, label="Minimum over duration")
    ax.plot(ratios, [row["ordinary_pi_budget_over_s2"] for row in rows],
            color=PURPLE, lw=1.4, ls=(0, (4, 2.5)), label=r"Rectangular $\pi$ pulse")
    ax.plot(ratios, [row["short_corpse_budget_over_s2"] for row in rows],
            color=ORANGE, lw=1.4, ls=(0, (1.3, 2)), label="Short-CORPSE")
    ax.scatter(highlight["lambda"], highlight["budget_over_s2"], s=28,
               facecolor=TEAL, edgecolor=INK, linewidth=.5, zorder=4)
    ax.annotate(r"$\lambda_0=1/(2\pi)$" + f"\n{highlight['relative_gain']:.2%} below the better endpoint",
                (highlight["lambda"], highlight["budget_over_s2"]), xytext=(.163, .48),
                fontsize=10, linespacing=1.35, ha="center", va="top",
                arrowprops={"arrowstyle": "-", "color": GRAY, "lw": .8, "shrinkB": 4})
    ax.set(xlim=(0, ratios[-1]), ylim=(0, 1.82), xlabel=r"Noise ratio $\lambda$",
           ylabel=r"Leading-order error / $s^2$")
    ax.set_xticks([0, .04, .08, .12, .16, .20, .24],
                  ["0", "0.04", "0.08", "0.12", "0.16", "0.20", "0.24"])
    ax.set_yticks([0, .5, 1, 1.5], ["0", "0.5", "1.0", "1.5"])
    ax.legend(frameon=True, facecolor="white", edgecolor="none", framealpha=1,
              fontsize=9.5, loc="upper left", handlelength=2.4, borderaxespad=.2, labelspacing=.33)
    finish(fig, output, "optimal_budget")


def plot_channel(report, output):
    fig, axes = plt.subplots(1, 3, figsize=(7.55, 3.10))
    fig.subplots_adjust(left=.083, right=.974, bottom=.194, top=.758, wspace=.36)
    titles = [r"(a)  $\lambda=0.025$", r"(b)  $\lambda=\lambda_c\simeq0.176$", r"(c)  $\lambda=0.22$"]
    scales = [((.025, .80), [.1, .3, .5, .7]), ((1.04, 1.30), [1.05, 1.15, 1.25]),
              ((1.16, 1.51), [1.2, 1.3, 1.4, 1.5])]
    for ax, row, title, (limits, ticks) in zip(axes, report["rows"], titles, scales):
        # 菱形的横坐标由主导阶选取，纵坐标与实线一样均取完整通道值。
        values = {p["L_over_pi"]: 1000 * p["full_infidelity"] for p in row["values"] + row["markers"]}
        duration, full = zip(*sorted(values.items()))
        ax.plot(duration, full, color=TEAL, lw=1.95, solid_capstyle="round")
        selected = row["analytic_minimizer_L_over_pi"]
        ax.plot(selected, [values[t] for t in selected], marker="D", ls="none",
                color=INK, ms=6, mec="white", mew=.62, clip_on=False, zorder=5)
        ax.set(xlim=(.946, 2.39), ylim=limits, yticks=ticks, xlabel=DURATION)
        ax.set_xticks([1, 1.5, 2, 7 / 3], ["1", "1.5", "2", r"$7/3$"])
        ax.set_title(title, loc="left", fontsize=11.3, pad=7)
    axes[0].text(2.31, .334, r"$2.30\,T_\pi$", ha="right", fontsize=11)
    axes[1].text(1.67, 1.259, r"The error at $T_\pi$ is $0.234\%$" + "\n" + r"lower than at $2.047\,T_\pi$",
                 fontsize=9.1, ha="center", va="center", linespacing=1.23,
                 bbox={"facecolor": "white", "edgecolor": "none", "pad": 1.0})
    axes[1].text(1.02, 1.061, r"$T_\pi$", fontsize=11)
    axes[1].text(2.05, 1.061, r"$2.047\,T_\pi$", ha="center", fontsize=11)
    axes[2].text(1.13, 1.226, r"$T_\pi$", fontsize=11)
    axes[0].set_ylabel(r"Average gate infidelity ($10^{-3}$)")
    handles = [Line2D([], [], color=TEAL, lw=1.95, label="Full channel"),
               Line2D([], [], color=INK, marker="D", ms=5.4, ls="none", label="Duration selected at leading order")]
    fig.legend(handles=handles, loc="upper center", bbox_to_anchor=(.53, .98),
               frameon=False, ncol=2, handletextpad=.65, columnspacing=1.2)
    finish(fig, output, "frontier_full_channel")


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
