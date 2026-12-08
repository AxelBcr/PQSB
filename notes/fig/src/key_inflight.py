"""Figure: the terms of the in-flight bound of favilla_key_lock_in_flight_80 and _88, each at its parameter point.
The bound: 2(Q_h(k + 2^-255) + (Q_h + 1)2^-152)(1 + 2^-81) + (Q_c T + T(T-1)/2)/|R| + (Q_c + 1)alpha + 2^-177 + 2 Q_c T/|R|,
T <= 2^64, |R| = 2^256, alpha <= 2^-80.093 (level 80) or 2^-88.093 (level 88). Bits are computed here from that formula."""
import mpmath as mp

from key_common import C, TXT, Canvas, INK, W, p2
import key_numbers as K

mp.mp.dps = 50
T, R = mp.mpf(2) ** K.T_LOG2, mp.mpf(2) ** K.R_LOG2
bits = lambda x: float(-mp.log(x, 2))

nonce_q = bits(T / R)                                           # Q_c T / |R| per digest query
stop_q = bits(2 * T / R)                                        # 2 Q_c T / |R| per digest query
collide = bits(T * (T - 1) / 2 / R)                             # T(T-1)/2 / |R|
atrest_q = bits(2 * (mp.mpf(2) ** -256 + mp.mpf(2) ** -255 + mp.mpf(2) ** -152) * (1 + mp.mpf(2) ** -81))
assert (round(nonce_q, 2), round(stop_q, 2), round(collide, 2), round(atrest_q, 2)) == (192.0, 191.0, 129.0, 151.0)

ROWS = [
    ("per $Q_c$: puzzle $(Q_c+1)\\,\\alpha$, level 80", K.ALPHA_80, p2("80.093"), True),
    ("per $Q_c$: puzzle $(Q_c+1)\\,\\alpha$, level 88", K.ALPHA_88, p2("88.093"), True),
    ("per $Q_c$: stop $2\\,Q_c\\,T/|R|$", stop_q, p2("191"), False),
    ("per $Q_c$: nonces $Q_c\\,T/|R|$", nonce_q, p2("192"), False),
    ("per $Q_h$: at rest ≈ $2\\,(Q_h+1)\\,2^{-152}$, 24 words", atrest_q, p2("151"), False),
    ("constant: nonce collisions $T(T-1)/2\\,|R|$", collide, p2("129"), False),
    ("constant: stop", 177.0, p2("177"), False),
]


def main():
    row = 0.2
    H = 0.3 + len(ROWS) * row + 0.34
    cv = Canvas(H)
    LX, X0, SC = 3.15, 3.25, 0.0125
    X = lambda b: X0 + b * SC
    y = H - 0.12
    cv.text(0.02, y, "Terms of the bound at T ≤ 2$^{64}$, |R| = 2$^{256}$: $Q_c$ digest queries (transactions tried), $Q_h$ hash "
            "queries; bar: −log$_2$(term)", fs=8.0, color="#333333")
    y -= 0.14
    ytop = y
    ys = []
    for lab, b, exp, dom in ROWS:
        y -= row / 2
        ys.append(y)
        cv.text(LX, y, lab, fs=8.0, ha="right")
        cv.rect(X0, y - 0.065, b * SC, 0.13, fc="#BFE5D8", ec=C["proved"], lw=0.9)
        cv.marker(X0 + b * SC, y, "proved", size=6.0)
        cv.text(X0 + b * SC + 0.1, y, exp, fs=8.5, color=TXT["proved"])
        y -= row / 2
    for a, b2 in ((3, 4), (4, 5)):
        ysep = (ys[a] + ys[b2]) / 2
        cv.line([0.02, W - 0.02], [ysep, ysep], color="#BBBBBB", lw=0.5, ls=(0, (2, 2)), z=0)
    ya = y - 0.04
    cv.line([X0, X(200)], [ya, ya], color=INK, lw=0.9)
    for b in (0, 50, 100, 150, 200):
        cv.line([X(b), X(b)], [ya, ya - 0.05], color=INK, lw=0.9)
        cv.line([X(b), X(b)], [ya, ytop], color="#CCCCCC", lw=0.5, z=0)
        cv.text(X(b), ya - 0.08, str(b), fs=8.0, ha="center", va="top")
    cv.text(X(200) + 0.14, ya - 0.08, "bits", fs=8.0, ha="left", va="top", color="#555555")
    for k, t in enumerate(["the only term that", "depends on the level,", "and the dominant one"]):
        cv.text(W - 0.02, ys[0] + 0.065 - k * 0.125, t, fs=8.0, color="#333333", style="italic", ha="right")
    cv.finish("key/inflight")


if __name__ == "__main__":
    main()
