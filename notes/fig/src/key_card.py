"""Summary card for the GitHub comment (issue 7): the answer in one image, at most 1200 px wide at 200 dpi."""
from key_common import C, TXT, Canvas, INK
import key_numbers as K

CW = 5.85          # inches; with 0.04 in of padding on each side 200 dpi gives 1186 px


def main():
    H = 2.85
    cv = Canvas(H, w=CW, pad=0.04)
    cv.text(0.1, H - 0.18, "Favilla KEY, pqv.c at 09174b0: what Lean proves", fs=11.5, weight="bold")
    cv.text(0.1, H - 0.4, "Bits of security per query for a forger; higher is better.", fs=8.5,
            color="#333333")

    base, sc = 0.86, 0.9 / 160           # baseline (inches) and inches per bit
    bw = 0.62
    bars = [(0.95, 128.00, "12 words", "128.00"), (1.85, 152.00, "24 words", "152.00"),
            (3.9, K.ALPHA_80, "level 80", "80.09"), (4.8, K.ALPHA_88, "level 88", "88.09")]
    cv.line([0.4, CW - 0.12], [base, base], color=INK, lw=1.0)
    for b in (50, 100, 150):
        cv.line([0.4, CW - 0.12], [base + b * sc, base + b * sc], color="#DDDDDD", lw=0.6, z=0)
        cv.text(0.36, base + b * sc, str(b), fs=8.0, ha="right", color="#555555")
    for x, bits, lab, val in bars:
        cv.rect(x - bw / 2, base, bw, bits * sc, fc="#BFE5D8", ec=C["proved"], lw=1.2, z=2)
        cv.marker(x, base + bits * sc, "proved", size=7)
        cv.text(x, base + bits * sc + 0.17, val, fs=11, ha="center", weight="bold", color=TXT["proved"])
        cv.text(x, base - 0.13, lab, fs=8.5, ha="center", va="top")
    yh = H - 0.74
    cv.text(1.4, yh, "At rest, per vault", fs=9.5, ha="center", weight="bold")
    cv.text(4.35, yh, "In flight, per transaction tried", fs=9.5, ha="center", weight="bold")
    cv.line([2.85, 2.85], [base - 0.55, yh + 0.12], color="#BBBBBB", lw=0.8, ls=(0, (3, 2)))
    cv.text(1.4, base - 0.38, "Q ≥ 2$^{20}$ queries; 151.00 at Q = 1", fs=8.0, ha="center", va="top", color="#333333")
    cv.text(4.35, base - 0.38, "α ≤ 2$^{-80.093}$ (level 80), 2$^{-88.093}$ (level 88)", fs=8.0, ha="center", va="top",
            color="#333333")

    cv.marker(0.12, 0.17, "setting", size=5.5)
    cv.text(0.21, 0.17, "setting: classical forgers, random-oracle model; model of pqv.c 09174b0 "
            "checked by conformance", fs=8.0)
    cv.finish("key/card", max_w=6.0)


if __name__ == "__main__":
    main()
