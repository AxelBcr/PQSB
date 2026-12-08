"""Figure: the small probabilities of the note as a ladder, bar length = -log2 p (longer bar = rarer event)."""
from key_common import C, TXT, Canvas, INK, W, p2
import key_numbers as K

GROUPS = [
    ("exact values, computed from the constants of pqv.c: the KEY refuses, the user derives another vault", [
        ("a try is rejected (each of at most 66)", "source", float(K.BITS_REJECT), "0.392"),
        ("no vault: a scalar of the 79 fails all 66 tries", "source", float(K.BITS_NO_VAULT), p2("82.77")),
        ("one scalar fails all its 66 tries", "source", float(K.BITS_ALL_FAIL), p2("89.07")),
        ("co-signature key: one try is no key", "source", float(K.BITS_CKEY_TRY), p2("127.65")),
    ]),
    ("bounds proved in Lean", [
        ("no vault: the KEY does not return it", "proved", 82.0, "≤ " + p2("82")),
        ("at rest, per query: (Q+1)·" + p2("152") + " / Q, Q ≥ " + p2("20", ""), "proved", 152.0, p2("152")),
        ("all 79 scalars guessed, with the comparison view", "proved", 187.0, "≤ " + p2("187")),
        ("all 79 scalars guessed from the leak", "proved", 190.0, "≤ " + p2("190")),
        ("one scalar guessed, on average over the leak", "proved", K.LOG2_LEAN_AVG, "≤ " + p2("198.96")),
    ]),
]


def main():
    gh, row = 0.22, 0.2
    n = sum(len(g[1]) for g in GROUPS)
    H = 0.27 + len(GROUPS) * gh + n * row + 0.38
    cv = Canvas(H)
    LX, X0, SC = 3.28, 3.38, 0.0122       # label edge, bar origin, inches per bit
    X = lambda b: X0 + b * SC
    y = H - 0.12
    cv.marker(0.07, y, "proved", size=5)
    cv.text(0.17, y, "proved in Lean (a bound)", fs=8.0)
    cv.marker(1.78, y, "source", size=5)
    cv.text(1.88, y, "computed from the constants of pqv.c", fs=8.0)
    cv.text(W - 0.01, y, "bar length: −log$_2$ of the probability", fs=8.0, ha="right", color="#555555")
    y -= 0.12
    ytop = y
    for title, rows in GROUPS:
        y -= gh / 2
        cv.text(0.02, y, title, fs=8.0, color="#444444", style="italic")
        y -= gh / 2
        for l1, st, bits, lab in rows:
            y -= row / 2
            cv.text(LX, y, l1, fs=8.0, ha="right")
            w = bits * SC
            if st == "source":
                cv.rect(X0, y - 0.07, w, 0.14, fc="#BFDDF0", ec=C["source"], lw=0.9, hatch="////")
            else:
                cv.rect(X0, y - 0.07, w, 0.14, fc="#BFE5D8", ec=C["proved"], lw=0.9)
            cv.marker(X0 + w, y, st, size=6.0)
            cv.text(X0 + w + 0.1, y, lab, fs=8.5, color=TXT[st])
            y -= row / 2
    ya = y - 0.04
    cv.line([X0, X(200)], [ya, ya], color=INK, lw=0.9)
    for b in (0, 50, 100, 150, 200):
        cv.line([X(b), X(b)], [ya, ya - 0.05], color=INK, lw=0.9)
        cv.line([X(b), X(b)], [ya, ytop], color="#CCCCCC", lw=0.5, z=0)
        cv.text(X(b), ya - 0.08, str(b), fs=8.0, ha="center", va="top")
    cv.text(X(200) + 0.14, ya - 0.08, "bits", fs=8.0, ha="left", va="top", color="#555555")
    cv.finish("key/ladder")


if __name__ == "__main__":
    main()
