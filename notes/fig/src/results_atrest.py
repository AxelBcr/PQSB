"""Results note, at rest: bits per query against the number of commitments E, plus classical vs quantum work.

Main term of Proposition 1 at the deployed counts: (Q+1) E 2^-159, so 159 - log2 E bits per query.
Theorem floors: (Q+1)2^-150 for PQSB-legacy (9 to 400 commitments), (Q+1)2^-152 for PQSB-segwit (4 to 126).
"""
import numpy as np
import matplotlib.pyplot as plt

from style import C, save
from results_common import setup

setup()

LEG = [164, 237, 345, 349, 350, 356]
SEG = [79, 82, 88, 90, 110, 113]
bits = lambda e: 159 - np.log2(e)

# values stated in the note
assert round(bits(356), 2) == 150.52 and round(bits(113), 2) == 152.18 and round(bits(110), 2) == 152.22

fig = plt.figure(figsize=(6.42, 2.85))
gs = fig.add_gridspec(1, 2, width_ratios=[3.2, 1.2], wspace=0.36, left=0.075, right=0.995,
                      bottom=0.15, top=0.93)
ax = fig.add_subplot(gs[0])
bx = fig.add_subplot(gs[1])

# ---------------------------------------------------------------- (a) bits against E
ax.set_xscale("log", base=2)
E = np.geomspace(4, 400, 200)
ax.plot(E, bits(E), color=C["ink"], lw=1.5, zorder=2)

# theorem floors: thick green, dashed for legacy, solid for segwit, with end caps
ax.plot([4, 126], [152, 152], color=C["proved"], lw=3.2, solid_capstyle="butt", zorder=3)
ax.plot([9, 400], [150, 150], color=C["proved"], lw=3.2, dashes=(3.2, 1.4), zorder=3)
for x, y in [(4, 152), (126, 152), (9, 150), (400, 150)]:
    ax.plot([x, x], [y - 0.22, y + 0.22], color=C["proved"], lw=1.6, zorder=3)

# deployed counts on the main term
ax.plot(LEG, bits(np.array(LEG)), linestyle="none", marker="o", markersize=5.2,
        markerfacecolor=C["accent"], markeredgecolor="white", markeredgewidth=0.5, zorder=4)
ax.plot(SEG, bits(np.array(SEG)), linestyle="none", marker="s", markersize=5.0,
        markerfacecolor=C["ink"], markeredgecolor="white", markeredgewidth=0.5, zorder=4)

ax.set_xlim(3.6, 440)
ax.set_ylim(148.7, 157.6)
ax.set_xticks([4, 9, 16, 32, 64, 126, 256, 400])
ax.set_xticklabels(["4", "9", "16", "32", "64", "126", "256", "400"])
ax.minorticks_off()
ax.set_yticks([150, 152, 154, 156])
ax.set_xlabel("commitments $E$ (log scale)")
ax.set_ylabel("bits per query")
ax.grid(axis="y", alpha=0.25)
ax.tick_params(length=3)
ax.set_title("(a) at rest", loc="left", fontsize=10, fontweight="bold")

# labels of the lines
ax.text(4.3, 151.0, "segwit theorem: $(Q+1)2^{-152}$, $4\\leq E\\leq 126$", color=C["proved"],
        fontsize=8.5, va="center", ha="left", fontweight="bold")
ax.text(9.3, 149.35, "legacy theorem: $(Q+1)2^{-150}$, $9\\leq E\\leq 400$", color=C["proved"],
        fontsize=8.5, va="center", ha="left", fontweight="bold")

# main term label, along the line
fig.canvas.draw()
p1 = ax.transData.transform((6, bits(6)))
p2 = ax.transData.transform((14, bits(14)))
ang = np.degrees(np.arctan2(p2[1] - p1[1], p2[0] - p1[0]))
ax.text(7.2, bits(7.2) + 0.30, "main term $159-\\log_2E$", color=C["ink"], fontsize=8.5,
        rotation=ang, rotation_mode="anchor", ha="left", va="bottom")

# deployed counts: labels with leaders
ax.annotate("segwit: 79, 82, 88,\n90, 110, 113\n113 $\\to$ 152.18 bits", xy=(113, bits(113)),
            xytext=(40, 156.15), color=C["ink"], fontsize=8.5, ha="left", va="center",
            arrowprops=dict(arrowstyle="-", color=C["ink"], lw=0.8, shrinkA=2, shrinkB=3))
ax.annotate("legacy: 164, 237, 345,\n349, 350, 356\n356 $\\to$ 150.52 bits", xy=(356, bits(356)),
            xytext=(105, 154.3), color="#8E3F6C", fontsize=8.5, ha="left", va="center",
            arrowprops=dict(arrowstyle="-", color="#8E3F6C", lw=0.8, shrinkA=2, shrinkB=3))

# ---------------------------------------------------------------- (b) classical vs quantum work
ypos = np.array([1.0, 0.0])
h = 0.32
cl = [150, 88]
qu = [75, 44]
bx.barh(ypos + h / 2 + 0.02, cl, h, color=C["proved"], edgecolor="white", linewidth=0.8, zorder=2)
bx.barh(ypos - h / 2 - 0.02, qu, h, color="white", edgecolor=C["setting"], hatch="xxx", linewidth=1.0,
        zorder=2)
for y, c, q in zip(ypos, cl, qu):
    bx.text(c + 4, y + h / 2 + 0.02, f"$2^{{{c}}}$", ha="left", va="center", fontsize=8.5,
            color=C["proved"], fontweight="bold")
    bx.text(q + 4, y - h / 2 - 0.02, f"$\\approx2^{{{q}}}$", ha="left", va="center", fontsize=8.5,
            color="#555555", fontweight="bold")
bx.set_yticks(ypos)
bx.set_yticklabels(["at rest", "in flight,\n88 bits"], fontsize=8.5)
bx.set_ylim(-0.62, 1.62)
bx.set_xlim(0, 205)
bx.set_xticks([0, 50, 100, 150])
bx.set_xlabel("work, $\\log_2$")
bx.grid(axis="x", alpha=0.25)
bx.tick_params(length=3)
bx.set_title("(b) forger's work", loc="left", fontsize=10, fontweight="bold")
bx.barh([9], [0], color=C["proved"], label="classical, Lean")
bx.barh([9], [0], color="white", edgecolor=C["setting"], hatch="xxx", label="quantum, paper")
bx.legend(loc="lower right", fontsize=8, frameon=False, handlelength=1.2, borderaxespad=0.1,
          bbox_to_anchor=(1.05, -0.02))

save(fig, "results/atrest")
print("ok")
