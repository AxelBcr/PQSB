"""Results note, in flight: certified alpha at every level with a Lean certificate, and Gamma per lock.

alpha: legacy 124 -> 2^-123.999, 140 -> 2^-139.999; pins and KEY 80 -> 2^-80.093, 88 -> 2^-88.093;
tags b in {64,72,77,79,80,85,87,88,93,95} -> 2^-(b-0.001).
Gamma: pool locks 2^(h+1) (pins h=9; tags h=8 for L422/L224, h=9 for L424), KEY 1 (the factor 2 of its
bound is Gamma+1), legacy sizes (3,4,5) at most 13/10, legacy equal sizes (4,4,4): open hypothesis.
"""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from matplotlib.lines import Line2D

from style import C, save
from results_common import setup

setup()
W, H = 6.7, 3.55
fig = plt.figure(figsize=(W, H))


def axes_in(x0, y0, w, h):
    return fig.add_axes([x0 / W, y0 / H, w / W, h / H])


AX0, AW = 1.30, 3.30          # alpha axes: left edge, width (inches)
GX0, GW = 4.95, 1.70          # Gamma axes
GREEN, ORANGE = C["proved"], C["hyp"]

pool_y0, pool_h = 0.50, 1.55
leg_y0, leg_h = 2.42, 0.82

a_leg = axes_in(AX0, leg_y0, AW, leg_h)
a_pool = axes_in(AX0, pool_y0, AW, pool_h)
g_leg = axes_in(GX0, leg_y0, GW, leg_h)
g_pool = axes_in(GX0, pool_y0, GW, pool_h)

TAGS = [64, 72, 77, 79, 80, 85, 87, 88, 93, 95]
DOT = dict(marker="o", ms=6.2, color=GREEN, mec="white", mew=0.6, linestyle="none", zorder=3, clip_on=False)


def style_axes(ax, ylim, rows, labels):
    ax.set_ylim(*ylim)
    ax.set_yticks(rows)
    ax.set_yticklabels(labels, fontsize=8.5)
    ax.tick_params(axis="y", length=0, pad=4)
    ax.tick_params(axis="x", length=3, labelsize=8.5)
    ax.spines["left"].set_visible(False)
    for r in rows:
        ax.axhline(r, color="#E2E2E2", lw=0.7, zorder=0)


# ------------------------------------------------------------ alpha, legacy (top-left)
rows_leg = [1, 0]
style_axes(a_leg, (-0.62, 1.62), rows_leg, ["PQSB-legacy\nsizes (3, 4, 5)", "PQSB-legacy\nsizes (4, 4, 4)"])
a_leg.set_xlim(90, 144)
a_leg.set_xticks([92, 100, 108, 116, 124, 132, 140])
a_leg.plot([139.999], [1], **DOT)
a_leg.text(140, 1.28, "$\\leq2^{-139.999}$", ha="center", va="bottom", fontsize=8.5)
# range of the layouts with equal sizes, numeric certificate at 124 only
a_leg.plot([92, 132], [0, 0], color="#B0B0B0", lw=2.0, solid_capstyle="butt", zorder=2)
for x in (92, 132):
    a_leg.plot([x, x], [-0.14, 0.14], color="#B0B0B0", lw=1.6, zorder=2)
a_leg.plot([123.999], [0], **DOT)
a_leg.text(124, 0.28, "$\\leq2^{-123.999}$", ha="center", va="bottom", fontsize=8.5)
a_leg.text(92, -0.36, "layouts of 92 to 132 bits; certificate at 124", ha="left", va="center", fontsize=8,
           color="#555555")
a_leg.set_title("certified $\\alpha$ (puzzle term)", loc="left", fontsize=9.5, fontweight="bold", pad=5)

# ------------------------------------------------------------ alpha, pool locks (bottom-left)
rows_pool = [2, 1, 0]
style_axes(a_pool, (-0.62, 2.62), rows_pool,
           ["Lock with pins", "Lock with tags\n$\\alpha\\leq2^{-(b-0.001)}$", "Favilla KEY"])
a_pool.set_xlim(61, 99)
a_pool.set_xticks([64, 72, 80, 88, 96])
a_pool.set_xlabel("level $b$ in bits; the dot is at the certified $-\\log_2\\alpha$", fontsize=9)
a_pool.plot([80.093, 88.093], [2, 2], **DOT)
a_pool.plot([80.093, 88.093], [0, 0], **DOT)
for x, v in zip((80, 88), ("80.093", "88.093")):
    a_pool.text(x, 2.28, f"$\\leq2^{{-{v}}}$", ha="center", va="bottom", fontsize=8.5)
    a_pool.text(x, -0.28, f"$\\leq2^{{-{v}}}$", ha="center", va="top", fontsize=8.5)
a_pool.plot([b - 0.001 for b in TAGS], [1] * len(TAGS), **DOT)
for i, b in enumerate(TAGS):
    up = i % 2 == 0
    a_pool.text(b, 1.28 if up else 0.72, str(b), ha="center", va="bottom" if up else "top", fontsize=8)


# ------------------------------------------------------------ Gamma (right)
def style_gamma(ax, rows, ylim):
    ax.set_xlim(-0.3, 11.6)
    ax.set_ylim(*ylim)
    ax.set_xticks([0, 5, 10])
    ax.set_xticklabels(["1", "$2^{5}$", "$2^{10}$"], fontsize=8.5)
    ax.set_yticks(rows)
    ax.set_yticklabels([])
    ax.tick_params(axis="y", length=0)
    ax.tick_params(axis="x", length=3)
    ax.spines["left"].set_visible(False)
    for r in rows:
        ax.axhline(r, color="#E2E2E2", lw=0.7, zorder=0)


style_gamma(g_leg, rows_leg, (-0.62, 1.62))
style_gamma(g_pool, rows_pool, (-0.62, 2.62))
g_leg.set_title("$\\Gamma$ (simulation loss)", loc="left", fontsize=9.5, fontweight="bold", pad=5)
g_pool.set_xlabel("$\\Gamma$, log scale", fontsize=9)

BAR = dict(color=GREEN, lw=2.4, solid_capstyle="butt", zorder=2)
k = np.log2(1.3)
g_leg.plot([0, k], [1, 1], **BAR)
g_leg.plot([k], [1], **DOT)
g_leg.text(k + 0.55, 1, "$\\leq13/10$", ha="left", va="center", fontsize=8.5)
g_leg.add_patch(Rectangle((0, -0.17), 11.0, 0.34, facecolor="white", edgecolor=ORANGE, hatch="\\\\\\\\",
                          linewidth=1.0, zorder=2))
g_leg.plot([0], [0], marker="X", ms=7.5, color=ORANGE, mec="white", mew=0.6, linestyle="none", zorder=3,
           clip_on=False)
g_leg.text(5.5, 0.30, "open hypothesis", ha="center", va="bottom", fontsize=8.5, color="#8A5A00",
           fontweight="bold")

g_pool.plot([0, 10], [2, 2], **BAR)
g_pool.plot([10], [2], **DOT)
g_pool.text(10, 2.28, "$2^{10}$", ha="center", va="bottom", fontsize=8.5)
g_pool.plot([0, 10], [1, 1], **BAR)
g_pool.plot([9, 10], [1, 1], **DOT)
g_pool.text(11.4, 1.28, "$2^{9}$ or $2^{10}$", ha="right", va="bottom", fontsize=8.5)
g_pool.plot([0], [0], **DOT)
g_pool.text(0.7, 0.28, "$1$", ha="left", va="bottom", fontsize=8.5)

# dotted guides across the gap between the two columns, one per row
fig.canvas.draw()
for a_ax, g_ax, rows in ((a_leg, g_leg, rows_leg), (a_pool, g_pool, rows_pool)):
    for r in rows:
        y = a_ax.transData.transform((0, r))[1] / (H * fig.dpi)
        x0 = (AX0 + AW) / W
        x1 = GX0 / W
        fig.add_artist(Line2D([x0, x1], [y, y], color="#E2E2E2", lw=0.7, zorder=0))

save(fig, "results/alpha")
print("ok")
