"""Figure: the derivation pipeline of pqv_derive, words to commitment, with the Lean name and the lines at each step."""
from key_common import C, Canvas, INK, W, tint
import key_numbers as K

ROW = 0.395          # row pitch
BOX_X, BOX_W = 0.02, 1.84
BAR_X = 2.03         # left edge of the bit bars
SCALE = 1.3 / 512    # inches per bit: 512 bits are 1.3 in
CHIP_X, CHIP_R = 3.74, W - 0.012

GREY, LIGHT = "#CFCFCF", "#EDEDED"


def seg(cv, x, y, bits, kind, label, h=0.15):
    w = bits * SCALE
    if kind == "used":
        cv.rect(x, y - h / 2, w, h, fc=GREY, ec=INK, lw=0.7)
    elif kind == "drop":
        cv.rect(x, y - h / 2, w, h, fc="white", ec="#7A7A7A", lw=0.7, hatch="////")
    elif kind == "reject":
        cv.rect(x, y - h / 2, w, h, fc=tint(C["warn"], 0.75), ec=C["warn"], lw=0.7, hatch="----")
    if label:
        if cv.width_of(label, 8.0) > w - 0.03:
            raise ValueError(f"label {label!r} does not fit in its {w:.2f} in segment")
        cv.text(x + w / 2, y, label, fs=8.0, ha="center")
    return x + w


def main():
    rows = [
        dict(op="words + passphrase",
             chips=[("setting", "Pr[value] ≤ κ", False), ("proved", "favilla_key64_code_at_rest", True)]),
        dict(op="PBKDF2, 2048 iterations",
             chips=[("setting", "random oracle, one query", False), ("proved", "term Q(κ + 2⁻⁵¹¹)", False)]),
        dict(op="HMAC-SHA512(label, seed)",
             chips=[("source", "line 205", False), ("setting", "random oracle", False)]),
        dict(op="HMAC-SHA512(root, msg)", op2="msg: 4+4+1+4+4 = 17 B",
             chips=[("source", "lines 185–195", False), ("proved", "keyMsgI_injective", True),
                    ("proved", "favilla_key64_code_at_rest_hmac", True)]),
        dict(op="keep the low 248 bits", op2="of x, read big-endian",
             chips=[("source", "lines 218, 232–234", False)]),
        dict(op="accept if x < spread",
             chips=[("source", "lines 235–236", False), ("proved", "favilla_key64_made_key", True),
                    ("proved", "keyTry_factor, keyTry_cmp_leak", True)]),
        dict(op="s = lo + width·cell + x",
             chips=[("source", "lines 221–227, 238–239", False)]),
        dict(op="C = HASH160(DER(r, s)|01)",
             chips=[("source", "lines 240–245", False), ("proved", "favilla_key64_code_at_rest_joint", True)]),
    ]
    n = len(rows)
    txt = ("The forger gets the commitments, s>>204 of every scalar and every other item of the same words (cell order, "
           "co-signature key, items of every other vault and level), so any function of these is covered: the export "
           "FVPL (lines 267–275), co-signatures, dry runs, other vaults, openings of spent ones.")
    probe = Canvas(1)
    nlines = len(probe.wrap(txt, 8.5, W - 0.26 - 0.12))
    banner_h = nlines * 0.152 + 0.09
    H = 0.24 + 0.05 + n * ROW + 0.08 + banner_h + 0.03
    cv = Canvas(H)
    ys = [H - 0.24 - 0.05 - ROW / 2 - i * ROW for i in range(n)]
    cv.legend(0.02, H - 0.11, statuses=("proved", "source", "setting"))
    cv.text(W - 0.01, H - 0.11, "bars: width in bits, to scale", fs=8.0, ha="right", color="#555555")

    acc = K.SPREAD / 2 ** 248 * 248          # bits of the masked range below spread

    for i, (row, y) in enumerate(zip(rows, ys)):
        h = 0.33
        cv.box(BOX_X, y - h / 2, BOX_W, h, fc="white", ec=INK, lw=0.9, r=0.05)
        if "op2" in row:
            cv.text(BOX_X + 0.07, y + 0.052, row["op"], fs=8.5)
            cv.text(BOX_X + 0.07, y - 0.075, row["op2"], fs=8.0, color="#444444")
        else:
            cv.text(BOX_X + 0.07, y, row["op"], fs=8.5)
        if i < n - 1:
            cv.arrow((BOX_X + BOX_W / 2, y - h / 2), (BOX_X + BOX_W / 2, ys[i + 1] + h / 2), lw=0.9, ms=7)
        cv.arrow((BOX_X + BOX_W + 0.02, y), (BAR_X - 0.03, y), color="#888888", lw=0.7, ms=5)

        if i == 0:      # entropy of the words: two bars
            seg(cv, BAR_X, y + 0.085, 128, "used", "", h=0.12)
            cv.text(BAR_X + 128 * SCALE + 0.05, y + 0.085, "12 words: 128", fs=8.0)
            seg(cv, BAR_X, y - 0.085, 256, "used", "", h=0.12)
            cv.text(BAR_X + 256 * SCALE + 0.05, y - 0.085, "24 words: 256", fs=8.0)
        elif i == 1:
            x = seg(cv, BAR_X, y, 256, "used", "seed 32 B")
            seg(cv, x, y, 256, "used", "32 B")
        elif i == 2:
            x = seg(cv, BAR_X, y, 256, "used", "root 32 B")
            seg(cv, x, y, 256, "used", "32 B")
        elif i == 3:
            x = seg(cv, BAR_X, y, 256, "used", "kept 32 B")
            seg(cv, x, y, 256, "drop", "")
            cv.text(x + 256 * SCALE / 2, y, "dropped", fs=8.0, ha="center", color="#333333", z=9)
        elif i == 4:
            x = seg(cv, BAR_X, y, 8, "drop", "")
            seg(cv, x, y, 248, "used", "248 bits")
            cv.text(BAR_X + 256 * SCALE + 0.05, y, "top 8 zeroed", fs=8.0, color="#444444")
        elif i == 5:
            x = seg(cv, BAR_X, y, acc, "used", "0.608")
            seg(cv, x, y, 248 - acc, "reject", "")
            cv.text(BAR_X + 248 * SCALE + 0.05, y, "0.392 rejected", fs=8.0, color=C["warn"])
        elif i == 6:
            seg(cv, BAR_X, y, 256, "used", "s: 32 B")
        elif i == 7:
            seg(cv, BAR_X, y, 160, "used", "")
            cv.text(BAR_X + 160 * SCALE + 0.05, y, "C: 20 B", fs=8.0)

        # chips: first fit into at most two sub-rows, then centred on the row
        subs = [[], []]
        xs = [CHIP_X, CHIP_X]
        for st, s, mono in row["chips"]:
            wchip = 0.18 + cv.width_of(s, 8.0, mono) + 0.04
            for k in range(2):
                if xs[k] + wchip <= CHIP_R:
                    subs[k].append((xs[k], st, s, mono))
                    xs[k] += wchip + 0.05
                    break
            else:
                raise ValueError(f"row {i}: chips do not fit in two sub-rows")
        used = [k for k in range(2) if subs[k]]
        ycs = [y] if len(used) == 1 else [y + 0.0925, y - 0.0925]
        for k, yc in zip(used, ycs):
            for x0, st, s, mono in subs[k]:
                cv.chip(x0, yc, st, s, fs=8.0, mono=mono, h=0.17)

    by = ys[-1] - ROW / 2 - 0.06 - banner_h / 2
    cv.box(0.02, by - banner_h / 2, W - 0.04, banner_h, fc=tint(C["proved"], 0.9), ec=C["proved"], lw=1.0, r=0.06)
    cv.marker(0.15, by + banner_h / 2 - 0.115, "proved", size=5)
    cv.para(0.26, by + banner_h / 2 - 0.045, txt, fs=8.5, width=W - 0.26 - 0.12, lead=0.152)
    cv.finish("key/pipeline")


if __name__ == "__main__":
    main()
