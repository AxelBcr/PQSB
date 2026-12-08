"""Figure: the leak s >> 204 cuts the free part of a cell into blocks; the two end blocks are shorter. The sizes of all
158 end blocks of the 79 cells are computed from the constants of pqv.c (lines 212-217)."""
from key_common import C, TXT, Canvas, INK, W, tint
import key_numbers as K

GREY = "#CFCFCF"


def main():
    H = 3.2
    cv = Canvas(H)

    # ------------------------------------------------------------------ panel A: one free part, cut into blocks
    cv.text(0.02, H - 0.1, "A  The free part of one cell, cut by the leak s>>204 into blocks of 2$^{204}$ values", fs=8.5,
            weight="bold")
    yb, hb = H - 0.78, 0.3
    x0 = 0.72
    full, short_l, short_r, gap = 0.8, 0.5, 0.36, 0.5
    spec = [("end", short_l, "v"), ("full", full, "v+1"), ("full", full, "v+2"), ("full", full, "v+3"),
            ("gap", gap, ""), ("full", full, "w−2"), ("full", full, "w−1"), ("end", short_r, "w")]
    pos, x = [], x0
    for kind, w, lab in spec:
        if kind == "gap":
            cv.text(x + w / 2, yb, "…", fs=11, ha="center", color="#555555")
        elif kind == "full":
            cv.rect(x, yb - hb / 2, w, hb, fc=GREY, ec=INK, lw=0.9)
        else:
            cv.rect(x, yb - hb / 2, w, hb, fc=tint(C["accent"], 0.55), ec=C["accent"], lw=1.1, hatch="////")
        if lab:
            cv.text(x + w / 2, yb + hb / 2 + 0.12, lab, fs=8.0, ha="center", color="#333333")
        pos.append((kind, x, w))
        x += w
    xe = x
    cv.text(x0 - 0.06, yb + hb / 2 + 0.12, "s>>204 =", fs=8.0, ha="right", color="#333333")
    ys = yb - hb / 2 - 0.12
    cv.text(pos[1][1] + 1.5 * full, ys, "2$^{204}$ values each: guess 2$^{-204}$", fs=8.5, ha="center")
    cv.text(pos[0][1] + short_l / 2, ys, "< 2$^{204}$", fs=8.5, ha="center", color=TXT["accent"])
    cv.text(pos[-1][1] + short_r / 2, ys, "< 2$^{204}$", fs=8.5, ha="center", color=TXT["accent"])
    yt = ys - 0.17
    cv.brace(x0, xe, yt, up=True)
    n_blocks = f"{K.N_BLOCKS_CELL0:,}".replace(",", " ")
    cv.text((x0 + xe) / 2, yt - 0.16,
            f"2$^{{247.28}}$ values = {n_blocks} blocks (about 2$^{{43.3}}$); the leak names one, the scalar is uniform in it",
            fs=8.5, ha="center")


    # ------------------------------------------------------------------ panel B: the 158 end blocks
    y0 = H - 1.62
    cv.text(0.02, y0, "B  The 158 end blocks of the 79 cells: −log$_2$ of the guess probability once the leak is known",
            fs=8.5, weight="bold")
    xa, xb, v0, v1 = 0.3, W - 0.45, 197.0, 204.8
    X = lambda v: xa + (v - v0) / (v1 - v0) * (xb - xa)
    yr = [y0 - 0.8, y0 - 0.99]
    firsts = [p[0] for p in K.LOG2_END]
    lasts = [p[1] for p in K.LOG2_END]
    mn = K.LOG2_SHORTEST
    for yy, vals, lab in [(yr[0], firsts, "first"), (yr[1], lasts, "last")]:
        for v in vals:
            hi = abs(v - mn) < 1e-9
            cv.ax.plot([X(v)], [yy], marker="s", ms=5.6 if hi else 4.0, mfc=C["accent"] if hi else C["source"],
                       mec="white", mew=0.5, zorder=8, ls="none")
        cv.text(xb + 0.1, yy, lab, fs=8.0, ha="left", color="#333333")
    ya = yr[1] - 0.17
    cv.line([X(v0), X(v1)], [ya, ya], color=INK, lw=0.9)
    for v in (198, 200, 202, 204):
        cv.line([X(v), X(v)], [ya, ya - 0.05], color=INK, lw=0.9)
        cv.text(X(v), ya - 0.08, str(v), fs=8.0, ha="center", va="top")
    # reference lines
    l1, l2, l3 = y0 - 0.2, y0 - 0.4, y0 - 0.6
    cv.line([X(mn), X(mn)], [ya, l1], color=C["accent"], lw=1.0, ls=(0, (3, 2)), z=3)
    cv.text(X(mn) + 0.06, l1, "shortest end block: 2$^{-197.70}$ (about 2$^{204}$/79 values)", fs=8.5, ha="left",
            color=TXT["accent"], weight="bold")
    la = K.LOG2_LEAN_AVG
    cv.line([X(la), X(la)], [ya, l2], color=C["proved"], lw=1.2, z=3)
    cv.marker(X(la), l2, "proved", size=5)
    cv.text(X(la) + 0.09, l2, "Lean: average over the leak ≤ 2$^{-198.96}$ = 2$^{-204}$ + 2·2$^{-200}$", fs=8.5,
            ha="left", color=TXT["proved"], weight="bold")
    cv.line([X(204), X(204)], [ya, l3], color=C["source"], lw=1.2, z=3)
    cv.text(X(204) - 0.07, l3, "a full block, and the average computed from the cells: 2$^{-204.00}$", fs=8.5,
            ha="right", color=TXT["source"], weight="bold")
    cv.text(0.02, ya - 0.3, "A block of size b is the leak with probability b/spread ≤ 2$^{-43.28}$: end blocks weigh almost nothing "
            "in the average.", fs=8.0, color="#333333")
    cv.finish("key/leak")


if __name__ == "__main__":
    main()
