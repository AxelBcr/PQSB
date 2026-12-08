"""Figure: bits per query at rest, -log2(bound / Q) of favilla_key64_code_at_rest, against Q and against the entropy of
the words. 12 and 24 words are printed in the note; 15 and 18 words are computed from the same bound."""
import numpy as np

from key_common import C, TXT, Canvas, INK, W
import key_numbers as K


def main():
    H = 2.62
    cv = Canvas(H)
    cv.text(0.02, H - 0.1, "A  Bits per query against Q", fs=8.5, weight="bold")
    cv.text(3.5, H - 0.1, "B  For Q ≥ 2$^{20}$, against the entropy of the words", fs=8.5, weight="bold")

    # ------------------------------------------------------------------ A
    a = cv.axes(0.58, 0.6, 2.72, 1.72)
    xs = np.linspace(0, 40, 400)
    y24 = [float(K.bits_per_query(2 ** x, 256)) for x in xs]
    y12 = [float(K.bits_per_query(2 ** x, 128)) for x in xs]
    a.plot(xs, y24, color=C["proved"], lw=1.8, zorder=3)
    a.plot(xs, y12, color=C["proved"], lw=1.8, ls=(0, (4, 2)), zorder=3)
    pts = [(0, 151.00), (float(np.log2(11)), 151.87)]
    for x, y in pts:
        a.plot([x], [y], marker="o", ms=5.5, mfc=C["proved"], mec=INK, mew=0.6, ls="none", zorder=5)
    a.plot([20], [152.0], marker="o", ms=5.5, mfc=C["proved"], mec=INK, mew=0.6, ls="none", zorder=5)
    a.axvline(20, color="#777777", lw=0.8, ls=":", zorder=1)
    a.set_xlim(-1, 41)
    a.set_ylim(122, 157)
    a.set_xticks([0, 10, 20, 30, 40])
    a.set_xticklabels(["1", "2$^{10}$", "2$^{20}$", "2$^{30}$", "2$^{40}$"])
    a.set_yticks([125, 130, 135, 140, 145, 150, 155])
    a.set_xlabel("Q, number of queries (log scale)", fontsize=8.5, labelpad=2)
    a.set_ylabel("bits per query", fontsize=8.5, labelpad=2)
    ann = dict(fontsize=8.0, color=TXT["proved"], arrowprops=dict(arrowstyle="-", lw=0.6, color="#555555"))
    a.annotate("Q = 1: 151.00", xy=(0, 151.0), xytext=(1.5, 142.5), ha="left", **ann)
    a.annotate("Q = 11: 151.87", xy=(float(np.log2(11)), 151.87), xytext=(7.5, 146.5), ha="left", **ann)
    a.annotate("Q ≥ 2$^{20}$: 152.00", xy=(20, 152.0), xytext=(21.5, 143.5), ha="left", **ann)
    a.text(40.2, 154.3, "24 uniform words", fontsize=8.0, ha="right", color=TXT["proved"], weight="bold")
    a.text(40.2, 129.8, "12 uniform words: 128.00", fontsize=8.0, ha="right", color=TXT["proved"], weight="bold")
    a.text(40.2, 125.6, "(for every Q)", fontsize=8.0, ha="right", color=TXT["proved"])

    # ------------------------------------------------------------------ B
    b = cv.axes(3.98, 0.6, 2.62, 1.72)
    hs = np.linspace(100, 270, 400)
    yb = [float(K.bits_per_query(2 ** 20, h)) for h in hs]
    b.plot(hs, yb, color=C["proved"], lw=1.8, zorder=3)
    printed = [(128, "12 words"), (256, "24 words")]
    computed = [(160, "15 words"), (192, "18 words")]
    for h, lab in printed:
        b.plot([h], [float(K.bits_per_query(2 ** 20, h))], marker="o", ms=5.5, mfc=C["proved"], mec=INK, mew=0.6,
               ls="none", zorder=5)
    for h, lab in computed:
        b.plot([h], [float(K.bits_per_query(2 ** 20, h))], marker="o", ms=5.5, mfc="white", mec=C["proved"], mew=1.3,
               ls="none", zorder=5)
    b.axvline(161, color="#777777", lw=0.8, ls=":", zorder=1)
    b.set_xlim(100, 270)
    b.set_ylim(122, 157)
    b.set_xticks([128, 160, 192, 224, 256])
    b.set_yticks([125, 130, 135, 140, 145, 150, 155])
    b.set_xlabel("entropy of words + passphrase, bits (κ = 2$^{-h}$)", fontsize=8.5, labelpad=2)
    ann = dict(fontsize=8.0, color=TXT["proved"], arrowprops=dict(arrowstyle="-", lw=0.6, color="#555555"))
    b.annotate("12 words:\n128.00", xy=(128, 128.0), xytext=(133, 126.0), ha="left", va="center", **ann)
    b.annotate("15 words:\n151.99", xy=(160, 151.994), xytext=(165, 141.0), ha="left", va="bottom", **ann)
    b.annotate("18 words: 152.00", xy=(192, 152.0), xytext=(193, 146.0), ha="left", va="bottom", **ann)
    b.annotate("24 words: 152.00", xy=(256, 152.0), xytext=(262, 154.0), ha="right", va="bottom", **ann)
    b.text(163, 123.8, "κ ≤ 2$^{-161}$: 152.00", fontsize=8.0, ha="left", color="#444444")
    cv.ax.plot([0.66], [0.16], marker="o", ms=5.5, mfc=C["proved"], mec=INK, mew=0.6, ls="none", zorder=9)
    cv.text(0.77, 0.16, "printed in the note (12 and 24 words)", fs=8.0, color="#333333")
    cv.ax.plot([3.45], [0.16], marker="o", ms=5.5, mfc="white", mec=C["proved"], mew=1.3, ls="none", zorder=9)
    cv.text(3.56, 0.16, "computed from the same bound (15 and 18 words)", fs=8.0, color="#333333")
    cv.finish("key/bits")


if __name__ == "__main__":
    main()
