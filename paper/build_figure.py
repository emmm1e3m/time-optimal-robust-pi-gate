"""绘制固定时长极值脉冲的方向轨道与投影，输出到脚本旁的 assets 目录。"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
import numpy as np

PI = np.pi
BLUE, ORANGE, TEAL = "#2464A2", "#C2601C", "#087E78"
INK, GRAY, LIGHT = "#152C42", "#607684", "#BDC9D1"
WIDTH, HEIGHT = 153 * 72 / 25.4, 229
RADIUS = 52
THETA = PI / 2
H = THETA / 2


def pulse(short):
    """用带符号转角给出各段首尾时刻及连续累计角，短支末段为证明所补回程。"""
    d = 2 * PI - THETA
    if short:
        a = (d - THETA) / 4
        angles = [-a, THETA + 2 * a, -a, -THETA]
    else:
        a = (2 * PI - d) / 4
        angles = [a, -d - 2 * a, a]
    return np.r_[0, np.cumsum(np.abs(angles))], np.r_[0, np.cumsum(angles)]


def marker(ax, x, y, turn=False):
    ax.plot(x, y, marker="D" if turn else "o", ms=4.3 if turn else 4.1,
            mfc="white" if turn else INK, mec=INK, mew=.95 if turn else 0,
            ls="none", zorder=6, clip_on=False)


def label(ax, x, y, text, ha="center", **style):
    ax.text(x, y, text, ha=ha, va="center", **style)


def direction(ax, short, phi):
    """在同一平面视角画两条大圆轨道，屏幕竖直向上对应两端的短弧中点。"""
    def xy(angle, radius=RADIUS):
        return radius * np.array([np.sin(angle - H), np.cos(angle - H)])

    def arc(start, end, radius=RADIUS, **style):
        ax.plot(*xy(np.linspace(start, end, 401), radius), **style)

    def head(angle, sign, color=BLUE, length=3.4):
        # 只画沿实际行进方向的三角箭头，避免用另加的箭杆盖住轨道。
        tangent = sign * xy(angle + PI / 2, 1)
        normal = xy(angle, 1)
        tip, half = length * tangent, 2.75 * normal
        triangle = xy(angle) + np.array([tip, -tip + half, -tip - half])
        ax.fill(*triangle.T, color=color, lw=0, zorder=5)

    up = 1 if short else -1
    axis = H if short else H - PI
    distance = PI / 2 if short else PI - H
    arc(0, 2 * PI, lw=.65, color=LIGHT)
    for side in (-1, 1):
        end = axis + side * distance
        ax.plot(*np.column_stack(([0, 0], xy(end))), color=GRAY, lw=.65)
        arc(axis, end, radius=21, lw=.65, color=GRAY)
        label(ax, *xy(axis + side * distance / 2, 34), r"$P/4$" if short else r"$m$")

    # 首尾两段各与中段的一部分重合，沿同一圆弧画成对反向箭头。
    arc(phi[1], phi[2], lw=1.7, color=BLUE)
    for j in (0, 2):
        start, delta = phi[j], phi[j+1] - phi[j]
        head(start + .33 * delta, -up, length=3.3 if short else 2.3)
        head(start + .67 * delta, up, length=3.3 if short else 2.3)
    if short:
        arc(THETA, 0, lw=1.7, color=ORANGE, ls=(0, (3.2, 2)))
        head(H + H / 2, 1)
        head(H - H / 2, -1, ORANGE)
    else:
        for side in (-1, 1):
            head(axis + side * 1.16, -1)
    for j in (1, 2):
        marker(ax, *xy(phi[j]), turn=True)
    marker(ax, *xy(0))
    marker(ax, *xy(THETA))
    ax.add_patch(FancyArrowPatch((0, 0), (0, up * RADIUS), arrowstyle="-|>",
                                 lw=1.35, mutation_scale=10, color=TEAL,
                                 shrinkA=0, shrinkB=0, zorder=7))
    ax.plot(0, 0, "o", color=INK, ms=2.5)
    start = r"$\mathbf{n}(0)=\mathbf{n}(P)$" if short else r"$\mathbf{n}(0)$"
    label(ax, -42, 41, start, ha="right")
    label(ax, 42, 41, r"$\mathbf{n}(L)$", ha="left")
    label(ax, 0, up * 61, r"Arc midpoint $\mathbf{v}$" if short else
          r"$\mathbf{v}=\mathbf{n}(L/2)$", color=TEAL)
    if short:
        label(ax, 0, -23, r"$U(P)=+I$")
    else:
        label(ax, 0, 61, r"$m=\pi-\theta/2$")


def projection(ax, short, times, phi):
    axis = H if short else H - PI
    ax.set_xlim(0, 2 * PI)
    ax.set_ylim(-1.24, 1)
    ax.spines[["top", "right"]].set_visible(False)
    ax.set_yticks([-1, 0, 1])
    ax.set_ylabel(r"$\mathbf{n}(t)\cdot\mathbf{v}$", labelpad=3)
    ax.axhline(0, lw=.65, color=LIGHT)
    if short:
        ax.set_xticks([0, times[3], times[4]], ["0", "$L$", "$P$"])
        ax.axvline(times[3], color=GRAY, lw=.65, ls=(0, (2, 2)))
        label(ax, .75 * PI, -.61, "Applied pulse", color=BLUE, fontsize=8.5)
        label(ax, 1.75 * PI, -.61, "Added\nreturn", color=ORANGE, fontsize=8.5)
    else:
        ax.set_xticks([0, times[3] / 2, times[3]], ["0", "$L/2$", "$L$"])
        ax.axvline(times[3] / 2, color=GRAY, lw=.65, ls=(0, (2, 2)))
    label(ax, 1.07, -.15, r"$t$", transform=ax.transAxes)
    for j in range(len(times) - 1):
        t = np.linspace(*times[j:j+2], 301)
        y = np.cos(np.linspace(*phi[j:j+2], 301) - axis)
        if j == 3:
            ax.plot(t, y, color=ORANGE, lw=1.7, ls=(0, (3.2, 2)), clip_on=False)
        else:
            ax.plot(t, y, color=BLUE, lw=1.7, clip_on=False)
    for j in range(len(times)):
        marker(ax, times[j], np.cos(phi[j] - axis), turn=j in (1, 2))


def build():
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
        "font.size": 9, "text.color": INK, "axes.labelcolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.edgecolor": GRAY,
        "axes.linewidth": .65, "xtick.major.width": .65, "ytick.major.width": .65,
        "xtick.major.size": 2.5, "ytick.major.size": 2.5,
        "xtick.labelsize": 8.5, "ytick.labelsize": 8.5,
        "xtick.major.pad": 2, "ytick.major.pad": 2, "pdf.fonttype": 42,
    })
    fig = plt.figure(figsize=(WIDTH / 72, HEIGHT / 72))
    for i, (title, duration) in enumerate([
        ("(a)  Appended return", r"$L=3\pi/2$"),
        ("(b)  Midpoint projection", r"$L=2\pi$"),
    ]):
        left, short = WIDTH * i / 2, i == 0
        fig.text((left + 7) / WIDTH, 217 / HEIGHT, title, fontsize=10)
        fig.text((left + WIDTH / 2 - 10) / WIDTH, 217 / HEIGHT, duration, ha="right")
        times, phi = pulse(short)
        ax = fig.add_axes([left / WIDTH, 73 / HEIGHT, .5, 134 / HEIGHT])
        ax.set(xlim=(-WIDTH/4, WIDTH/4), ylim=(-67, 67), aspect="equal")
        ax.axis("off")
        direction(ax, short, phi)
        ax = fig.add_axes([(left + 36) / WIDTH, 18 / HEIGHT, 160 / WIDTH, 49 / HEIGHT])
        projection(ax, short, times, phi)
    output = Path(__file__).resolve().parent / "assets"
    output.mkdir(exist_ok=True)
    fig.savefig(output / "residual_geometry.pdf")
    fig.savefig(output / "residual_geometry.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    build()
