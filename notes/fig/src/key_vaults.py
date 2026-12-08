"""Figure: several vaults. The terms of the bound for V = 2^12 vaults fixed before the attack, at Q = 2^20 and 24 uniform
words, computed from the stated bound Q(k + 2^-255) + V(Q+1) 2^-152 + V 2^-82 and from the exact bound's V^3 2^-179.6."""
import mpmath as mp

from key_common import C, TXT, Canvas, INK, W, p2

mp.mp.dps = 50
V, Q = mp.mpf(2) ** 12, mp.mpf(2) ** 20
two = mp.mpf(2)
bits = lambda x: float(-mp.log(x, 2))
refusal = bits(V * two ** -82)
guess = bits(V * (Q + 1) * two ** -152)
cube = bits(V ** 3 * two ** (-mp.mpf("179.6")))
words = bits(Q * (two ** -256 + two ** -255))
total = bits(Q * (two ** -256 + two ** -255) + V * (Q + 1) * two ** -152 + V * two ** -82)
assert (round(refusal, 1), round(guess, 1), round(cube, 1), round(words, 1)) == (70.0, 120.0, 143.6, 234.4)
assert round(total, 1) == 70.0

ROWS = [
    ("refusal, counted as a win: $V\\,2^{-82}$", refusal, p2("70")),
    ("guesses: $V\\,(Q+1)\\,2^{-152}$", guess, p2("120")),
    ("exact bound only: $V^{3}\\,2^{-179.6}$", cube, p2("143.6")),
    ("the words: $Q\\,(\\kappa+2^{-255})$, 24 words", words, p2("234.4")),
]


def main():
    row = 0.2
    H = 0.27 + len(ROWS) * row + 0.34
    cv = Canvas(H)
    LX, X0, SC = 3.15, 3.25, 0.0117
    X = lambda b: X0 + b * SC
    y = H - 0.12
    cv.text(0.02, y, "Terms of the bound for V = 2$^{12}$ vaults, Q = 2$^{20}$, 24 uniform words; bar: −log$_2$(term)",
            fs=8.0, color="#333333")
    y -= 0.12
    ytop = y
    for lab, b, exp in ROWS:
        y -= row / 2
        cv.text(LX, y, lab, fs=8.0, ha="right")
        cv.rect(X0, y - 0.065, b * SC, 0.13, fc="#BFE5D8", ec=C["proved"], lw=0.9)
        cv.marker(X0 + b * SC, y, "proved", size=6.0)
        cv.text(X0 + b * SC + 0.1, y, exp, fs=8.5, color=TXT["proved"])
        y -= row / 2
    ya = y - 0.04
    cv.line([X0, X(250)], [ya, ya], color=INK, lw=0.9)
    for b in (0, 50, 100, 150, 200, 250):
        cv.line([X(b), X(b)], [ya, ya - 0.05], color=INK, lw=0.9)
        cv.line([X(b), X(b)], [ya, ytop], color="#CCCCCC", lw=0.5, z=0)
        cv.text(X(b), ya - 0.08, str(b), fs=8.0, ha="center", va="top")
    cv.text(X(250) + 0.14, ya - 0.08, "bits", fs=8.0, ha="left", va="top", color="#555555")
    cv.text(X(112), ytop - row / 2, "the sum of the terms is 2$^{-70}$", fs=8.0, color="#333333", style="italic")
    cv.finish("key/vaults")


if __name__ == "__main__":
    main()
