"""Results note: coverage matrix of branch pqsb-proofs, also the summary card for the GitHub comment.

Rows: PQSB-legacy (two parameter ranges), lock with pins, lock with tags, Favilla KEY.
Columns: Proposition 1 for its chains, builder without a cap, lock script (selection argument), at rest,
alpha, Gamma, in flight. Cell = status glyph + colour + the headline value.
Read from the README rows of Paper/introspection-lean (commit 961072b of pqsb-proofs).
"""
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
from PIL import Image

from style import C, MARK, FIG, save
from results_common import setup, TINT

setup()
plt.rcParams["savefig.pad_inches"] = 0.04

W = 5.92                   # inches of content; with the 0.04 in pad the PNG is 6.0 in = 1200 px at 200 dpi
LAB = 1.16                 # row-label column
CW, CH = 0.640, 0.540      # cell size
GAP = 0.034
X0 = LAB + 0.02
TOP = 0.62                 # title block
HDR = 0.66                 # column headers
R0 = TOP + HDR
ROWS = 5
H = R0 + ROWS * (CH + GAP) + 0.92

fig = plt.figure(figsize=(W, H))
ax = fig.add_axes([0, 0, 1, 1])
ax.set_xlim(0, W)
ax.set_ylim(H, 0)
ax.axis("off")

cols = [
    "Prop. 1\nfor its\nchains",
    "builder\nwithout\na cap",
    "lock\nscript:\nselection\nargument",
    "at rest\nper query",
    "$\\alpha$\npuzzle\nterm",
    "$\\Gamma$\nsimulation\nloss",
    "in flight",
]
rows = [
    ("PQSB-legacy", "140 bits,\nsizes (3, 4, 5)"),
    ("PQSB-legacy", "92 to 132 bits,\nsizes (4, 4, 4)"),
    ("Lock with pins", "levels 80, 88"),
    ("Lock with tags", "10 levels,\n64 to 95"),
    ("Favilla KEY", "levels 80, 88"),
]
# (status, text) per cell; status in proved / hyp / na
P, Hh, N = "proved", "hyp", "na"
cells = [
    [(P, "redraw"), (P, "no cap"), (P, "Lemma\nimpl"), (P, "$2^{-150}$"), (P, "$2^{-139.999}$"),
     (P, "$\\leq13/10$"), (P, "140 bits")],
    [(P, "redraw"), (P, "no cap"), (P, "Lemma\nimpl"), (P, "$2^{-150}$"), (P, "$2^{-123.999}$\nat 124"),
     (Hh, "open"), (Hh, "if $\\Gamma$")],
    [(P, "rerun"), (P, "no cap"), (P, "Lemma\nimpl"), (P, "$2^{-152}$"), (P, "$2^{-80.093}$\n$2^{-88.093}$"),
     (P, "$2^{10}$"), (P, "88 bits")],
    [(P, "rerun"), (P, "no cap"), (P, "Lemma\nimpl"), (P, "$2^{-152}$"), (P, "$2^{-(b-0.001)}$"),
     (P, "$2^{9}$ or $2^{10}$"), (P, "10 levels")],
    [(P, "seed +\nleak"), (N, "no rerun"), (P, "pins\nlayout"), (P, "$2^{-152}$\n$+\\,Q\\kappa$"),
     (P, "$2^{-80.093}$\n$2^{-88.093}$"), (P, "$1$"), (P, "80, 88,\nwith stop")],
]
assert len(cells) == ROWS and all(len(r) == len(cols) for r in cells)

ink = C["ink"]
# ---- title
ax.text(0.06, 0.20, "PQSB in Lean, branch pqsb-proofs: what is proved, lock by lock", fontsize=11.0,
        fontweight="bold", va="center", color=ink)
ax.text(0.06, 0.43, "classical forgers, random-oracle model, per coin; AxelBcr/PQSB, commit 961072b",
        fontsize=8.6, va="center", color="#555555")

# ---- column headers
for j, t in enumerate(cols):
    cx = X0 + j * (CW + GAP) + CW / 2
    ax.text(cx, R0 - 0.06, t, fontsize=7.7 if "per query" in t else 8.2, ha="center", va="bottom",
            fontweight="bold", color=ink, linespacing=1.05)
# separator between "at rest" and the in-flight ingredients
sx = X0 + 4 * (CW + GAP) - GAP / 2
ax.plot([sx, sx], [R0 - 0.66, R0 + ROWS * (CH + GAP) - GAP], color="#9A9A9A", lw=0.9, ls=(0, (2, 2)))

# ---- rows
def marker(status, x, y):
    if status == "proved":
        ax.plot([x], [y], marker=MARK["proved"], ms=6.4, color=C["proved"], mec="white", mew=0.5, ls="none")
    elif status == "hyp":
        ax.plot([x], [y], marker=MARK["hyp"], ms=7.2, color=C["hyp"], mec="white", mew=0.5, ls="none")


for i, (name, sub) in enumerate(rows):
    y0 = R0 + i * (CH + GAP)
    ax.text(0.06, y0 + CH * 0.30, name, fontsize=8.6, fontweight="bold", va="center", color=ink)
    ax.text(0.06, y0 + CH * 0.74, sub, fontsize=8.0, va="center", color="#444444", linespacing=1.05)
    for j, (st, txt) in enumerate(cells[i]):
        x0 = X0 + j * (CW + GAP)
        if st == "proved":
            fc, ec, ls, lw = TINT["proved"], C["proved"], "-", 0.9
        elif st == "hyp":
            fc, ec, ls, lw = TINT["hyp"], C["hyp"], "-", 1.3
        else:
            fc, ec, ls, lw = "white", "#9A9A9A", (0, (3, 2)), 0.9
        ax.add_patch(FancyBboxPatch((x0, y0), CW, CH, boxstyle="round,pad=0,rounding_size=0.045",
                                    facecolor=fc, edgecolor=ec, linestyle=ls, linewidth=lw))
        if st == "na":
            ax.text(x0 + CW / 2, y0 + CH * 0.36, "$-$", fontsize=9, ha="center", va="center", color="#777777")
            ax.text(x0 + CW / 2, y0 + CH * 0.72, txt, fontsize=8.0, ha="center", va="center", color="#555555")
            continue
        marker(st, x0 + 0.075, y0 + 0.085)
        nl = txt.count("\n") + 1
        yc = y0 + CH * (0.56 if nl == 1 else 0.58)
        ax.text(x0 + CW / 2, yc, txt, fontsize=8.0 if "(b" not in txt else 7.6, ha="center", va="center",
                color=ink, linespacing=1.12)

# ---- footer: legend, answer, formula
fy = R0 + ROWS * (CH + GAP) + 0.12
lx = 0.06
for st, lab, w in (("proved", "proved in Lean", 1.15), ("hyp", "open hypothesis", 1.25)):
    marker(st, lx + 0.05, fy)
    ax.text(lx + 0.16, fy, lab, fontsize=8.2, va="center", color=ink)
    lx += w + 0.12
ax.add_patch(FancyBboxPatch((lx - 0.01, fy - 0.07), 0.14, 0.14, boxstyle="round,pad=0,rounding_size=0.02",
                            facecolor="white", edgecolor="#9A9A9A", linestyle=(0, (3, 2)), linewidth=0.9))
ax.text(lx + 0.20, fy, "not applicable", fontsize=8.2, va="center", color=ink)

ax.text(0.06, fy + 0.30, "One hypothesis remains: $\\Gamma$ of PQSB-legacy for equal subset sizes (92 to 132 bits).",
        fontsize=8.6, fontweight="bold", va="center", color=ink)
ax.text(0.06, fy + 0.52, "In flight: $\\Gamma f(Q_h{+}Q_s)+f(Q_h)+(Q_cT+T(T{-}1)/2)/|R|+(Q_c{+}1)\\,\\alpha$,"
        " $f$ the at-rest bound.", fontsize=8.2, va="center", color="#333333")

save(fig, "results/card")
png = FIG / "results" / "card.png"
im = Image.open(png)
w, h = im.size
print("card.png", w, "x", h)
assert w <= 1200, w
# flat RGB on white for the GitHub comment (matplotlib writes an opaque RGBA)
bg = Image.new("RGB", im.size, (255, 255, 255))
bg.paste(im, mask=im.getchannel("A"))
bg.save(png, dpi=(200, 200))
