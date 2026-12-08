"""Figure: the sampler of pqv_derive. One cell on a number line (to scale), a masked try inside or outside the free
part, and the loop over counters 0..65 with the refusal after 66 failures."""
from key_common import C, Canvas, INK, W, tint
import key_numbers as K

U_SPREAD = float(K.SPREAD) / 2 ** 248       # 0.6076 in units of 2^248
U_WIDTH = float(K.WIDTH) / 2 ** 248         # 1.6076
U_MARGIN = (2 * K.L + 1) / 2 ** 248         # 1.0 (2L + 1 = 2^248 - 1)
GREY, LIGHT = "#CFCFCF", "#EDEDED"


def main():
    H = 3.55
    cv = Canvas(H)
    X0, U = 1.05, 1.52                        # inches: origin and inches per 2^248
    X = lambda u: X0 + u * U

    # ---------------------------------------------------------------- top panel: the cell, to scale
    yc, hc = 2.66, 0.27
    cv.text(X0 - 0.1, yc, "cells", fs=8.5, ha="right")
    cv.rect(X(0), yc - hc / 2, U_SPREAD * U, hc, fc=GREY, ec=INK, lw=0.9)
    cv.rect(X(U_SPREAD), yc - hc / 2, U_MARGIN * U, hc, fc=LIGHT, ec="#777777", lw=0.9, hatch="////")
    cv.text(X(U_SPREAD / 2), yc, "free part", fs=8.5, ha="center")
    cv.text(X(U_SPREAD + U_MARGIN / 2), yc, "margin", fs=8.5, ha="center",
            bbox=dict(fc=LIGHT, ec="none", pad=1.5))
    # next cell, drawn fainter
    cv.rect(X(U_WIDTH), yc - hc / 2, U_SPREAD * U, hc, fc=GREY, ec=INK, lw=0.9, alpha=0.5)
    cv.rect(X(U_WIDTH + U_SPREAD), yc - hc / 2, 0.5 * U, hc, fc=LIGHT, ec="#777777", lw=0.9, hatch="////", alpha=0.5)
    cv.text(X(U_WIDTH + U_SPREAD + 0.58), yc, "…", fs=9, ha="left", color="#666666")
    cv.text(X(U_WIDTH + U_SPREAD / 2), yc, "next cell", fs=8.5, ha="center", color="#555555")
    # brackets above, values on two levels
    yb1 = yc + hc / 2 + 0.1
    cv.brace(X(0), X(U_SPREAD), yb1, up=False)
    cv.text(X(U_SPREAD / 2), yb1 + 0.13, "spread = 2$^{247.28}$", fs=8.5, ha="center", weight="bold")
    cv.brace(X(U_SPREAD), X(U_WIDTH), yb1, up=False)
    cv.text(X(U_SPREAD + U_MARGIN / 2), yb1 + 0.13, "2L + 1 = 2$^{248}$ − 1", fs=8.5, ha="center", weight="bold")
    yb2 = yb1 + 0.33
    cv.brace(X(0), X(U_WIDTH), yb2, up=False)
    cv.text(X(U_WIDTH / 2), yb2 + 0.13, "width = spread + 2L + 1 = 2$^{248.68}$ values", fs=8.5, ha="center",
            weight="bold")
    # tick labels under the cell bars, staggered
    yt = yc - hc / 2
    ticks = [(0.0, "lo + width·cell", 0), (U_SPREAD, "+ spread", 1), (1.0, "+ 2$^{248}$", 0), (U_WIDTH, "+ width", 1)]
    for u, lab, row in ticks:
        cv.line([X(u), X(u)], [yt, yt - 0.06 - 0.155 * row], color="#555555", lw=0.8)
        cv.text(X(u), yt - 0.14 - 0.155 * row, lab, fs=8.0, ha="center", va="top", color="#333333")

    # ---------------------------------------------------------------- the masked try, same scale
    ytb, htb = 1.83, 0.23
    cv.text(X0 - 0.1, ytb, "masked try", fs=8.5, ha="right")
    cv.rect(X(0), ytb - htb / 2, U_SPREAD * U, htb, fc=GREY, ec=INK, lw=0.9)
    cv.rect(X(U_SPREAD), ytb - htb / 2, (1 - U_SPREAD) * U, htb, fc=tint(C["warn"], 0.75), ec=C["warn"], lw=0.9,
            hatch="----")
    cv.text(X(U_SPREAD) + 0.09, ytb + htb / 2 + 0.11, "x ≥ spread", fs=8.0, ha="left", color=C["warn"])
    cv.text(X(0), ytb + htb / 2 + 0.11, "0 ≤ x < spread", fs=8.0, ha="left", color="#333333")
    cv.ax.plot([X(0.30)], [ytb], marker="o", ms=6, mfc=INK, mec="white", mew=0.8, zorder=9, ls="none")
    cv.text(X(0.30), ytb - htb / 2 - 0.11, "x₁", fs=8.5, ha="center")
    cv.ax.plot([X(0.82)], [ytb], marker="o", ms=6, mfc=C["warn"], mec="white", mew=0.8, zorder=9, ls="none")
    cv.text(X(0.82), ytb - htb / 2 - 0.11, "x₂", fs=8.5, ha="center")
    xr = X(1.0) + 0.2
    cv.tick(xr, ytb + 0.1, size=0.05, color=INK)
    cv.text(xr + 0.12, ytb + 0.1, "x₁ lands below spread: accepted, s = lo + width·cell + x₁", fs=8.5)
    cv.cross(xr, ytb - 0.1, size=0.04)
    cv.text(xr + 0.12, ytb - 0.1, "x₂ lands above it: rejected, try the next counter (0.392)", fs=8.5,
            color=C["warn"])

    # ---------------------------------------------------------------- bottom panel: the loop over counters
    n = K.TRIES
    sx0, sx1 = 0.12, W - 0.12
    step = (sx1 - sx0) / n
    sq = step * 0.84
    yA, yB = 1.18, 0.66
    for strip_y, kind in [(yA, "typ"), (yB, "all")]:
        for k in range(n):
            x = sx0 + k * step + (step - sq) / 2
            if kind == "typ" and k == 2:
                cv.rect(x, strip_y - sq / 2, sq, sq, fc=GREY, ec=INK, lw=0.7)
                cv.tick(x + sq / 2, strip_y + 0.005, size=0.03, color=INK, lw=1.2)
            elif kind == "typ" and k > 2:
                cv.rect(x, strip_y - sq / 2, sq, sq, fc="white", ec="#BBBBBB", lw=0.6, ls=(0, (2, 1)))
            else:
                cv.rect(x, strip_y - sq / 2, sq, sq, fc=tint(C["warn"], 0.75), ec=C["warn"], lw=0.7, hatch="////")
    cv.text(sx0, yA + 0.19, "a typical scalar: counters 0 and 1 rejected, counter 2 accepted, the loop stops",
            fs=8.5, ha="left")
    cv.text(sx0, yB + 0.19, "worst case: all 66 tries rejected (counters 0 to 65)", fs=8.5, ha="left")
    cv.text(sx1, yB + 0.19, "0.392$^{66}$ = 2$^{-89.07}$ per scalar", fs=8.5, ha="right", weight="bold", color=C["warn"])
    for k in (0, 10, 20, 30, 40, 50, 60, 65):
        cv.text(sx0 + k * step + step / 2, yB - 0.16, str(k), fs=8.0, ha="center", va="top", color="#333333")
    cv.text(sx0, yB - 0.32, "refusal: no vault; for the 79 scalars 79 × 0.392$^{66}$ = 2$^{-82.77}$", fs=8.5, ha="left",
            va="top", weight="bold", color=C["warn"])
    cv.text(sx0, yB - 0.47, "(PQV_E_INTERNAL, line 236)", fs=8.0, ha="left", va="top", color="#444444")
    xe = sx0 + 65 * step + step / 2
    cv.text(xe, yB - 0.32, "counter 65 accepts if x < spread (line 235);", fs=8.0, ha="right", va="top")
    cv.text(xe, yB - 0.46, "ctr > 64 is tested after it (line 236)", fs=8.0, ha="right", va="top")
    cv.finish("key/sampler")


if __name__ == "__main__":
    main()
