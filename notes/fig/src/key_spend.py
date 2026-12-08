"""Figure: the checks of pqv_spend in the order the code runs them, with the exit of each check and what Lean proves."""
from key_common import C, TXT, Canvas, INK, W, tint

GREY = "#CFCFCF"

ROWS = [
    # title, subtitle, lines chip, exit (None: no exit), Lean chips (status, text, mono), extra plain line
    ("coarse test", "9 positions, on s>>204 alone", "lines 460–461", "PQV_E_UNDECIDED",
     [("proved", "simulatable_publicSearch", True)], "Γ = 1 and Q$_s$ = 0: no query"),
    ("order refusal", "pool rule, ≤ 120 arrangements", "lines 465–467", "PQV_E_PINS",
     [("proved", "pqvOrd", True)], None),
    ("one request per vault", "refuses a second, different request", "line 474", "PQV_E_TWICE",
     [("source", "one signing request of Thm 2", False)], None),
    "dry",
    ("exact test, length of T", "cannot fail after the coarse test", "lines 490, 492", "never",
     [("proved", "pqvExact_of_coarse", True), ("proved", "pqv_len_of_exact", True)], None),
    ("stop at x = 0", "key_of refuses x = 0", "lines 433, 495–496", "PQV_E_INTERNAL",
     [("proved", "favillaStop_le", True)], ["releases nothing; counted as", "a win of the forger"]),
    ("record", "written before the openings leave", "line 505", None, [], None),
    ("release", "the witness with the openings", "lines 507–518", None,
     [("proved", "segwitFill_read", True)], "reads back the witness"),
]


def main():
    pitch, bh, dry = 0.455, 0.38, 0.22
    real = [r for r in ROWS if r != "dry"]
    H = 0.31 + len(real) * pitch + dry + 0.02
    cv = Canvas(H)
    cv.legend(0.02, H - 0.13, statuses=("proved", "source"))
    cv.box(3.0, H - 0.13 - 0.07, 0.2, 0.14, fc=tint(C["warn"], 0.88), ec=C["warn"], lw=0.9, r=0.03)
    cv.text(3.27, H - 0.13, "returns an error", fs=8.0)
    cv.text(W - 0.01, H - 0.13, "pqv_spend, in the order of the code", fs=8.0, ha="right", color="#555555")
    bx, bw = 0.02, 3.1
    ex, ew = 3.3, 1.3
    lx = 4.72
    cx = bx + bw / 2

    y, centers, dry_y = H - 0.31, [], None
    for r in ROWS:
        if r == "dry":
            dry_y = y - dry / 2
            y -= dry
            continue
        centers.append(y - bh / 2)
        y -= pitch

    for yc, (title, sub, lines, exit_, chips, extra) in zip(centers, real):
        cv.box(bx, yc - bh / 2, bw, bh, fc="white", ec=INK, lw=0.9)
        cv.text(bx + 0.09, yc + 0.07, title, fs=8.5, weight="bold")
        cv.text(bx + 0.09, yc - 0.08, sub, fs=8.0, color="#333333")
        wl = 0.18 + cv.width_of(lines, 8.0) + 0.04
        if cv.width_of(sub, 8.0) > bw - 0.09 - wl - 0.1:
            raise ValueError(f"subtitle {sub!r} runs into its chip")
        cv.chip(bx + bw - 0.07 - wl, yc, "source", lines, fs=8.0, h=0.2)
        if exit_ == "never":
            cv.box(ex, yc - 0.1, ew, 0.2, fc="white", ec="#888888", lw=0.8, r=0.04, ls=(0, (3, 2)))
            cv.text(ex + ew / 2, yc, "never taken", fs=8.0, ha="center", color="#555555", style="italic")
            cv.line([bx + bw + 0.02, ex - 0.02], [yc, yc], color="#888888", lw=0.8, ls=(0, (3, 2)))
        elif exit_:
            cv.box(ex, yc - 0.1, ew, 0.2, fc=tint(C["warn"], 0.88), ec=C["warn"], lw=0.9, r=0.04)
            cv.text(ex + ew / 2, yc, exit_, fs=8.0, ha="center", mono=True, color=TXT["warn"])
            cv.arrow((bx + bw + 0.02, yc), (ex - 0.02, yc), color=C["warn"], lw=0.9, ms=7)
        if len(chips) == 2:
            for k, (st, t, mono) in enumerate(chips):
                cv.chip(lx, yc + 0.095 - k * 0.19, st, t, fs=8.0, mono=mono, h=0.17)
        elif chips:
            st, t, mono = chips[0]
            if isinstance(extra, list):
                cv.chip(lx, yc + 0.14, st, t, fs=8.0, mono=mono, h=0.17)
                cv.text(lx + 0.02, yc - 0.01, extra[0], fs=8.0, color="#333333")
                cv.text(lx + 0.02, yc - 0.14, extra[1], fs=8.0, color="#333333")
            elif extra:
                cv.chip(lx, yc + 0.1, st, t, fs=8.0, mono=mono, h=0.18)
                cv.text(lx + 0.02, yc - 0.1, extra, fs=8.0, color="#333333")
            else:
                cv.chip(lx, yc, st, t, fs=8.0, mono=mono, h=0.18)
        elif extra:
            cv.text(lx + 0.02, yc, extra, fs=8.0, color="#333333")
    for a, b in zip(centers, centers[1:]):
        cv.arrow((cx, a - bh / 2), (cx, b + bh / 2), lw=0.9, ms=7)
    cv.line([cx, ex - 0.06], [dry_y, dry_y], color="#777777", lw=0.8, ls=(0, (3, 2)))
    cv.text(ex, dry_y, "dry run: reveal = 0 returns PQV_OK here (line 482)", fs=8.0, color="#444444", style="italic")
    cv.finish("key/spend")


if __name__ == "__main__":
    main()
