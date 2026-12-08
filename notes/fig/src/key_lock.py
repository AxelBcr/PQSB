"""Figure: the selection argument of the KEY's lock. The pool of 79 commitments, 9 positions and 4 pins taking
distinct commitments (the example is a valid run of the pool rule of pqv.c, picks(), lines 307-325), and what a gate
does when the index names no commitment."""
from key_common import C, TXT, Canvas, INK, W, tint
import key_numbers as K

GREY, LIGHT = "#CFCFCF", "#EDEDED"
ENT = [2, 49, 41, 62, 70, 56, 8, 17, 23]      # the commitment each position opens (a valid example)


def picks(ent):
    """pqv.c picks(): returns the tags the 4 pins take, or None when the run is refused."""
    pool = list(range(K.N_COM))
    tags = []
    for i in range(K.POSITIONS):
        d = pool.index(ent[i])
        pool.pop(d)
        if i < K.PINS:
            x = pool[d + i]
            assert x not in ent[i + 1:]
            tags.append(x)
            pool.pop(d + i)
    return tags


def main():
    tags = picks(ENT)
    assert len(set(ENT)) == 9 and len(set(ENT) & set(tags)) == 0 and tags == [3, 51, 44, 66]
    H = 3.08
    cv = Canvas(H)

    # ------------------------------------------------------------------ the pool
    x0, x1 = 0.3, W - 0.3
    pitch = (x1 - x0) / K.N_COM
    cw = pitch * 0.84
    ys, hs = H - 0.72, 0.26
    for k in range(K.N_COM):
        x = x0 + k * pitch + (pitch - cw) / 2
        if k in ENT:
            cv.rect(x, ys - hs / 2, cw, hs, fc=INK, ec=INK, lw=0.5)
        elif k in tags:
            cv.rect(x, ys - hs / 2, cw, hs, fc="white", ec=INK, lw=0.7, hatch="xxxx")
        else:
            cv.rect(x, ys - hs / 2, cw, hs, fc=GREY, ec="#999999", lw=0.4)
    cx = lambda k: x0 + k * pitch + pitch / 2
    for i, k in enumerate(ENT):
        cv.line([cx(k), cx(k)], [ys + hs / 2, ys + hs / 2 + 0.07], color=INK, lw=0.8)
        cv.text(cx(k), ys + hs / 2 + 0.15, str(i + 1), fs=8.5, ha="center", weight="bold")
    for i, k in enumerate(tags):
        cv.line([cx(k), cx(k)], [ys - hs / 2, ys - hs / 2 - 0.07], color=INK, lw=0.8)
        cv.text(cx(k), ys - hs / 2 - 0.16, f"t{i + 1}", fs=8.5, ha="center", weight="bold")
    yh = H - 0.12
    cv.text(0.02, yh, "the pool: 79 commitments, an example run", fs=8.5, weight="bold")
    lx = 3.55
    cv.rect(lx, yh - 0.05, 0.1, 0.1, fc=INK, ec=INK)
    cv.text(lx + 0.15, yh, "opened by positions 1 to 9", fs=8.0, color="#333333")
    cv.rect(lx + 1.75, yh - 0.05, 0.1, 0.1, fc="white", ec=INK, lw=0.7, hatch="xxxx")
    cv.text(lx + 1.9, yh, "tags of pins 1 to 4", fs=8.0, color="#333333")
    yt = ys - hs / 2 - 0.4
    cv.text(0.02, yt, "Position i opens its own commitment, so distinct positions take distinct ones (the pool rule). "
            "Pin i, for i ≤ 4,", fs=8.0, color="#333333")
    cv.text(0.02, yt - 0.15, "also takes the tag t$_i$ of one more commitment. Core's key rule: a check passes only with a "
            "33- or 65-byte key.", fs=8.0, color="#333333")
    cv.chip(0.02, yt - 0.37, "proved", "segwit_pool, segwit_impl", fs=8.0, mono=True, h=0.18)
    cv.text(2.45, yt - 0.37, "the selection argument at every position", fs=8.0, color="#333333")

    # ------------------------------------------------------------------ the gate, accepted and failing
    bh, bw = 0.4, 1.86
    gx = [0.02, 2.2]
    lane_y = [0.98, 0.33]
    labels = [
        [("index names commitment C", INK), ("gate: HASH160(opening) = C", INK)],
        [("index names no commitment", TXT["warn"]), ("a 20-byte commitment is left", TXT["warn"])],
    ]
    xa = gx[1] + bw + 0.3
    for lane, (y, row) in enumerate(zip(lane_y, labels)):
        ec = INK if lane == 0 else C["warn"]
        fc = "white" if lane == 0 else tint(C["warn"], 0.9)
        for b, (txt, col) in enumerate(row):
            cv.box(gx[b], y - bh / 2, bw, bh, fc=fc, ec=ec, lw=0.9)
            cv.text(gx[b] + bw / 2, y, txt, fs=8.0, ha="center", color=col)
            nxt = gx[b + 1] if b == 0 else xa
            cv.arrow((gx[b] + bw + 0.02, y), (nxt - 0.02, y), color=ec, lw=0.9, ms=7)
    cv.box(xa, lane_y[0] - bh / 2, W - xa - 0.02, bh, fc="white", ec=INK, lw=0.9)
    cv.tick(xa + 0.17, lane_y[0], size=0.07, color=INK, lw=1.8)
    cv.text(xa + 0.34, lane_y[0], "the position passes", fs=8.0)
    cv.box(xa, lane_y[1] - 0.31, W - xa - 0.02, 0.62, fc=tint(C["source"], 0.9), ec=C["source"], lw=0.9)
    cv.marker(xa + 0.1, lane_y[1] + 0.2, "source", size=4.6)
    cv.text(xa + 0.2, lane_y[1] + 0.2, "Core: a key has 33 or 65 bytes", fs=8.0)
    sc = 0.0105
    for k, (n, lab, ok) in enumerate([(20, "20 B", False), (33, "33 B", True), (65, "65 B", True)]):
        yy = lane_y[1] + 0.04 - k * 0.14
        cv.rect(xa + 0.1, yy - 0.05, n * sc, 0.1, fc=LIGHT if ok else tint(C["warn"], 0.7),
                ec=INK if ok else C["warn"], lw=0.7, hatch=None if ok else "////")
        cv.text(xa + 0.15 + n * sc, yy, lab, fs=8.0, color="#333333" if ok else TXT["warn"])
        if ok:
            cv.tick(xa + 0.15 + n * sc + 0.45, yy, size=0.045, color=INK)
        else:
            cv.cross(xa + 0.15 + n * sc + 0.45, yy, size=0.045)
    cv.text(gx[0], lane_y[0] + bh / 2 + 0.1, "accepted witness: each gate checks its own opening", fs=8.0,
            color="#333333", weight="bold")
    cv.text(gx[0], lane_y[1] + bh / 2 + 0.1, "an index that names no commitment: the check fails", fs=8.0,
            color=TXT["warn"], weight="bold")
    cv.finish("key/lock")


if __name__ == "__main__":
    main()
