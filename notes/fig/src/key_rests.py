"""Figure: what the theorems rest on, as a four-column status grid (proved in Lean, read from source, tested, setting)
and the open hypotheses (none for the KEY)."""
from key_common import C, TXT, Canvas, INK, W, tint

NB = "\u00a0"
COLS = [
    ("proved", "proved in Lean", [
        "the KEY returns the vault",
        f"at rest: 128 bits (12 words), 152 per query (24 words)",
        "against the KEY's lock",
        "the sampler observed; several vaults; the PRF route",
        "the selection argument at every position",
        "in flight, levels 80 and 88; the stop",
    ]),
    ("source", "read from source", [
        f"pqv.c and pqv.h at 09174b0, by hand: the code is the model (PQV_N{NB}={NB}79, L{NB}={NB}2$^{{247}}${NB}−{NB}1, "
        "tries, refusals, order, stop, record)",
        "arrangements = arrangementCount",
        "Core v32.1: the key rule Script.KeyLen; the Script model accepts every stack Core accepts for the lock",
        "after acceptance no branch on data; der_int only on bits of s>>204",
    ]),
    ("tested", "tested", [
        "script_bytes.py: Lean's lock = the Python builders = the vault 0 spend (level 80), byte for byte",
        "pqv_conformance.py, 8 December 2026: levels 80 and 88, 21 vaults each (11 random, 4 fixed, 6 rigged), "
        "every call and field equal",
    ]),
    ("setting", "setting", [
        "classical adversaries only (quantum: a separate project)",
        "SHA256, RIPEMD160, HMAC-SHA512, PBKDF2 as random oracles; a PRF for the item values on the PRF route",
        "no side channel but the sampler's try counts and comparison stops",
        "secp256k1 = SEC 2 parameters; key decoding any function",
        "digests of other hash types: independent per transaction",
    ]),
]


def main():
    gap = 0.07
    cws = [1.42, 1.72, 1.56, 1.7]
    fs, lead, pad = 8.0, 0.128, 0.08
    probe = Canvas(1)
    cols_lines = [[probe.wrap(t, fs, cw - 0.16) for t in items] for (_, _, items), cw in zip(COLS, cws)]
    head = 0.27
    col_h = [head + sum(len(l) * lead + pad for l in ls) + 0.02 for ls in cols_lines]
    ph = max(col_h)
    strip_h = 0.5
    H = ph + 0.1 + strip_h + 0.04
    cv = Canvas(H)
    for k, ((st, title, items), lines, cw) in enumerate(zip(COLS, cols_lines, cws)):
        x = 0.02 + sum(cws[:k]) + k * gap
        ytop = H - 0.02
        cv.box(x, ytop - ph, cw, ph, fc=tint(C[st], 0.92), ec=C[st], lw=1.2, r=0.06)
        cv.box(x, ytop - head, cw, head, fc=tint(C[st], 0.6), ec=C[st], lw=1.2, r=0.06)
        cv.marker(x + 0.15, ytop - head / 2, st, size=6.0)
        cv.text(x + 0.3, ytop - head / 2, title, fs=9.0, weight="bold")
        y = ytop - head
        for i, ls in enumerate(lines):
            if i:
                cv.line([x + 0.06, x + cw - 0.06], [y, y], color=C[st], lw=0.5, z=2)
            for j, line in enumerate(ls):
                cv.text(x + 0.08, y - pad / 2 - lead * (j + 0.5), line, fs=fs)
            y -= len(ls) * lead + pad
    ys = 0.02
    cv.box(0.02, ys, W - 0.04, strip_h, fc=tint(C["hyp"], 0.85), ec=C["hyp"], lw=1.2, r=0.05)
    cv.marker(0.17, ys + strip_h / 2, "hyp", size=7)
    cv.text(0.3, ys + strip_h / 2 + 0.13, "open hypothesis for the KEY: none.", fs=8.5, weight="bold")
    cv.text(0.3, ys + strip_h / 2 - 0.005, "The one left on the whole Lean branch, Γ of PQSB-legacy for equal subset sizes "
            "(92 to 132 bits),", fs=8.0)
    cv.text(0.3, ys + strip_h / 2 - 0.13, "is not used by the KEY.", fs=8.0)
    cv.finish("key/rests")


if __name__ == "__main__":
    main()
