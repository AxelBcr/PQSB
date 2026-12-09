"""Checks that run the Favilla KEY's own code (g0/src/pqv.c at 991c95c, favilla-key-main, read only) through a C driver
(autoresearch/keyharness/driver.c, built in WSL as scripts/pqv_conformance.py builds its harness) and compare it with
the phone's reference (favilla-key harness/pqsb_split/phone.py) and with qsb2/p2wsh_tags.py.
`check` is injected by josh_checks.py. Ids: keyharness.*"""
import contextlib
import functools
import hashlib
import hmac
import importlib.util
import io
import json
import os
import pathlib
import re
import struct
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
KH = HERE / "keyharness"
BUILD = KH / ".build"
WT = HERE.parent
PQSB = pathlib.Path("C:/Users/axelb/Desktop/Project/PQSB")
CLONE = PQSB / "favilla-key-main"       # 991c95c
CLONE_V1 = PQSB / "favilla-key"          # 09174b0
PQV_C_SHA = {CLONE: "49cf2ffbe5bc62f4c1232ea13b179728318326d59b377b2aba8d73379b6ad477",
             CLONE_V1: "7d46365d7dc7f0cb55b81880d98de486d286e936384d021f9458458e2b1bd37d"}
CONF = WT / "Paper/introspection-lean/scripts/pqv_conformance.py"
NOTES_LOG = KH / "pqv_conformance.log"
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ERR = dict(ARG=-1, LOCK=-2, OUTPUTS=-3, UNDECIDED=-4, PINS=-5, TWICE=-6, INTERNAL=-7, TIMELOCK=-8)
LT_START, LT_COUNT, SEQ_BIT = 500_000_000, 1 << 29, 0x80000000


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def _wsl(p):
    p = str(p).replace("\\", "/")
    return "/mnt/" + p[0].lower() + p[2:]


def _read_pqv_c(clone=CLONE):
    h = _sha((clone / "g0/src/pqv.c").read_bytes())
    assert h == PQV_C_SHA[clone], "pqv.c of %s is not the recorded one (%s)" % (clone.name, h)


# ---------------------------------------------------------------- the driver: built once, cached by source hash
def _driver_exe():
    _read_pqv_c()
    g0 = CLONE / "g0"
    key = _sha(b"".join((p).read_bytes() for p in (g0 / "src/pqv.c", g0 / "src/pqv.h", KH / "driver.c", KH / "build.sh")))
    stamp, exe = BUILD / "stamp", BUILD / "driver"
    if not (exe.exists() and stamp.exists() and stamp.read_text() == key):
        r = subprocess.run(["wsl.exe", "-d", "Ubuntu-24.04", "-e", "bash", _wsl(KH / "build.sh"), _wsl(g0)],
                           capture_output=True, text=True)
        assert r.returncode == 0, "driver build failed: " + r.stderr[-1500:]
        stamp.write_text(key)
    return exe


class _Driver:
    def __init__(self):
        self.p = subprocess.Popen(["wsl.exe", "-d", "Ubuntu-24.04", "-e", _wsl(_driver_exe())], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)

    def send(self, line):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        out = []
        while True:
            ln = self.p.stdout.readline()
            assert ln, "driver died: " + "".join(out)[-1500:]
            if ln.strip() == "END":
                return out
            out.append(ln.rstrip("\n"))

    def close(self):
        self.p.stdin.close()
        self.p.wait()

    def consts(self):
        f = self.send("consts")[0].split()[1:]
        names = ["N_PINS", "H_PINS", "K", "N_TAGS", "H_TAGS", "G", "CAP_TAGS", "CUTOFF", "LT_START", "LT_COUNT", "SEQ_NO_RELATIVE",
                 "E_ARG", "E_LOCK", "E_OUTPUTS", "E_UNDECIDED", "E_PINS", "E_TWICE", "E_INTERNAL", "E_TIMELOCK", "P"]
        return dict(zip(names, map(int, f)))

    def derive(self, seed, index, level):
        ls = self.send("derive %s %d %d" % (seed.hex(), index, level))
        h = ls[0].split()
        v = {"rc": int(h[1])}
        if v["rc"]:
            return v
        kv = {ln.split()[0]: ln.split()[1:] for ln in ls[1:] if not ln.startswith("S ")}
        v.update(n=int(h[2]), h=int(h[3]), level=int(h[4]), index=index, D=list(bytes.fromhex(kv["D"][0])),
                 key=bytes.fromhex(kv["KEY"][0]), pub=bytes.fromhex(kv["PUB"][0]), program=bytes.fromhex(kv["PROGRAM"][0]),
                 script=bytes.fromhex(kv["SCRIPT"][1]), codes=list(map(int, kv["CODES"])), fvpl=bytes.fromhex(kv["FVPL"][0]))
        rows = [ln.split() for ln in ls if ln.startswith("S ")]
        v["s"] = [int(r[2], 16) for r in rows]
        v["open"] = [bytes.fromhex(r[3]) for r in rows]
        v["com"] = [bytes.fromhex(r[4]) for r in rows]
        return v

    def spend(self, req, reveal):
        ls = self.send("spend %d %s" % (reveal, req.hex()))
        h = ls[0].split()
        rec = ls[2].split()
        return {"rc": int(h[1]), "out": bytes.fromhex(ls[1].split()[1]) if int(h[2]) else b"", "used": int(rec[1]),
                "rec": rec[2], "sum": ls[3].split()[1:] if len(ls) > 3 else None}

    def reset(self):
        self.send("reset")


@functools.lru_cache(None)
def _phone():
    p = CLONE / "harness/pqsb_split/phone.py"
    spec = importlib.util.spec_from_file_location("kh_phone", p)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


SEED = bytes(range(64))
PREV = hashlib.sha256(b"keyharness prev").digest()
A = b"\x00\x14" + b"\x11" * 20
B = b"\x00\x14" + b"\x22" * 20
C = b"\x00\x14" + b"\x55" * 20
P2WSH = b"\x00\x20" + b"\x33" * 32
P2TR = b"\x51\x20" + b"\x44" * 32
P2PKH = b"\x76\xa9\x14" + b"\x66" * 20 + b"\x88\xac"
P2SH = b"\xa9\x14" + b"\x77" * 20 + b"\x87"
OPRET = b"\x6a\x20" + b"\x99" * 32


def build_req(v, amount, seq, lt, outputs, sol, tags=(), vout=0):
    b = b"FVPS" + bytes([1, v["level"]]) + struct.pack("<I", v["index"]) + v["program"] + PREV
    b += struct.pack("<IqII", vout, amount, seq, lt) + bytes([len(outputs)])
    b += b"".join(struct.pack("<q", x) + bytes([len(s)]) + s for x, s in outputs)
    return b + b"".join(bytes([j, 0 if e == 1 else 1]) for j, e in sol) + bytes(tags)


def find_tx(pl, amount, outputs, start_seq):
    """phone.py's search for a lock with pins: a transaction every position of which passes on the coarse values."""
    sp = _phone().Spend(pl, PREV, 0, amount, outputs)
    sol, tries = sp.search(limit=100000, start_seq=start_seq)
    assert sol, "no transaction in %d tries" % tries
    return sp, sol


# Transactions for the 0x80 lock of SEED, index 0: (amount, sequence, locktime, [(entry, e)] by position, the tags' entries).
# Found offline with phone.py's search (Spend.search + tag_assign for the first three) and, for "left2", by listing the
# entries that pass at each position and the tags that fit (tag_solve), keeping one that leaves 2 arrangements. The
# tag search is minutes of Python, so they are data; witness() re-checks each one with phone.py in milliseconds.
WITNESS = {
    "left1_a": (100_000, 0x80000001, 500_000_006, [(76, -1), (33, 1), (23, 1), (101, -1), (66, 1), (49, -1), (29, 1), (62, 1)], [67, 19, 32]),
    "left1_b": (100_000, 0x80000002, 500_000_001, [(58, -1), (34, -1), (39, -1), (110, -1), (7, -1), (98, 1), (44, 1), (95, 1)], [63, 51, 99]),
    "fee_plus1": (100_001, 0x80000001, 500_000_023, [(30, -1), (4, -1), (23, -1), (110, 1), (74, 1), (55, 1), (84, -1), (24, 1)], [101, 25, 36]),
    "left2": (100_000, 0x80000001, 500_000_055, [(46, 1), (32, 1), (41, 1), (33, 1), (72, -1), (69, 1), (24, -1), (70, -1)], [34, 20, 31]),
}


def witness(pl, name, outputs):
    ph = _phone()
    amount, seq, lt, sol, tags = WITNESS[name]
    sp = ph.Spend(pl, PREV, 0, amount, outputs)
    sp.seq, sp.locktime, sp.tags = seq, lt, tags
    z = sp.digests()
    for i, ent in enumerate(sol):
        assert ent in ph.candidates(pl, 2 * (z[i + 1] - z[i]) % ph.N, pl.D[i]), "%s: position %d does not pass" % (name, i)
    return sp, sol


def fvpw_items(out):
    assert out[:4] == b"FVPW" and out[4] == 1
    items, k = [], 6
    for _ in range(out[5]):
        items.append(out[k + 1:k + 1 + out[k]])
        k += 1 + out[k]
    assert k == len(out) and len(items) == out[5]
    return items


@functools.lru_cache(None)
def _battery():
    """Everything pqv_spend answers, computed in one driver session."""
    d = _Driver()
    R = {"consts": d.consts()}
    try:
        ph = _phone()
        # ---- locks of the lock-with-tags test layout (level byte 0x80: every position 59 bytes, a spend in about 11 tries)
        T = d.derive(SEED, 0, 0x80)
        assert T["rc"] == 0 and T["n"] == 113 and T["h"] == 8
        pl = ph.PublicLock(T["fvpl"])
        R["T"] = T
        amount, outs = 100_000, [(50_000, A), (49_000, B)]
        valid = {}
        for name in WITNESS:
            sp, sol = witness(pl, name, outs)
            tags = sp.tags
            req = build_req(T, WITNESS[name][0], sp.seq, sp.locktime, outs, sol, tags)
            assert req == sp.request(sol), "my request builder differs from phone.py's for " + name
            valid[name] = dict(sp=sp, sol=sol, tags=tags, req=req, run=ph.tag_run([j for j, _ in sol], tags))
        R["valid"] = valid
        R["pl"] = pl
        R["check"] = {k: d.spend(v["req"], 0) for k, v in valid.items()}
        # ---- never twice
        d.reset()
        seq = {}
        seq["a_reveal"] = d.spend(valid["left1_a"]["req"], 1)
        seq["b_reveal"] = d.spend(valid["left1_b"]["req"], 1)
        seq["b_check"] = d.spend(valid["left1_b"]["req"], 0)
        seq["fee_reveal"] = d.spend(valid["fee_plus1"]["req"], 1)
        seq["a_again"] = d.spend(valid["left1_a"]["req"], 1)
        seq["a_check"] = d.spend(valid["left1_a"]["req"], 0)
        d.reset()
        seq["b_fresh"] = d.spend(valid["left1_b"]["req"], 1)
        R["twice"] = seq
        # a lock with pins (level 0): the same record rule in the V1 layout
        P = d.derive(SEED, 0, 0)
        assert P["rc"] == 0 and P["n"] == 79 and P["h"] == 9
        plp = ph.PublicLock(P["fvpl"])
        spa, sola = find_tx(plp, amount, outs, 1)
        spb, solb = find_tx(plp, amount, outs, 2)
        reqa = build_req(P, amount, spa.seq, spa.locktime, outs, sola)
        reqb = build_req(P, amount, spb.seq, spb.locktime, outs, solb)
        assert reqa == spa.request(sola) and reqb == spb.request(solb)
        d.reset()
        R["pins"] = dict(P=P, a=d.spend(reqa, 1), b=d.spend(reqb, 1), a2=d.spend(reqa, 1), reqa=reqa, reqb=reqb)
        # level 80 with tags: requests that cannot pass the coarse test, so the first gate that fires is the one tested
        L = d.derive(SEED, 0, 0xD0)
        assert L["rc"] == 0
        R["L80"] = L
        sol, tags = [(i, 1) for i in range(8)], (8, 9, 10)

        def probe(outputs, seq=SEQ_BIT | 1, lt=LT_START):
            d.reset()
            return d.spend(build_req(L, 100_000, seq, lt, outputs, sol, tags), 0)["rc"]
        out = {}
        out["two"] = probe([(50_000, A), (49_000, B)])
        out["one"] = probe([(50_000, A)])
        out["zero"] = probe([])
        out["three"] = probe([(30_000, A), (30_000, B), (30_000, C)])
        out["three_with_opret"] = probe([(30_000, A), (30_000, B), (0, OPRET)])
        out["pay_opret0"] = probe([(50_000, A), (0, OPRET)])
        out["pay_opret1"] = probe([(50_000, A), (1, OPRET)])
        out["opret0_pay"] = probe([(0, OPRET), (50_000, A)])
        out["pay_p2wsh1"] = probe([(50_000, A), (1, P2WSH)])
        out["p2wpkh0"] = probe([(50_000, A), (0, B)])
        out["p2wpkh0_only"] = probe([(0, A)])
        out["p2wsh0"] = probe([(50_000, A), (0, P2WSH)])
        out["opret_badtime"] = probe([(50_000, A), (1, OPRET)], lt=LT_START - 1)
        out["zero_badtime"] = probe([(50_000, A), (0, B)], lt=LT_START - 1)
        for nm, s in dict(p2wpkh=A, p2wsh=P2WSH, p2tr=P2TR, p2pkh=P2PKH, p2sh=P2SH).items():
            out["std_" + nm] = probe([(50_000, A), (1_000, s)])
        for nm, s in dict(opret32=OPRET, opret20=b"\x6a\x14" + b"\x99" * 20, opret_short=b"\x6a\x00", v2_34=b"\x52\x20" + b"\x44" * 32,
                          p2wpkh_wrongver=b"\x01\x14" + b"\x11" * 20, long35=b"\x00" * 35, empty=b"").items():
            out["bad_" + nm] = probe([(50_000, A), (1_000, s)])
        for nm, (sq, lt) in dict(lo=(SEQ_BIT | 1, LT_START), hi=(SEQ_BIT, LT_START + LT_COUNT - 1), mid=(0xFFFFFFFF, LT_START + 12345)).items():
            out["tl_in_" + nm] = probe([(50_000, A), (49_000, B)], sq, lt)
        for nm, (sq, lt) in dict(seq_bit31_clear=(0x7FFFFFFF, LT_START), seq_zero=(0, LT_START), lt_below=(SEQ_BIT | 1, LT_START - 1),
                                 lt_above=(SEQ_BIT | 1, LT_START + LT_COUNT), lt_zero=(0xFFFFFFFF, 0), lt_max=(0xFFFFFFFF, 0xFFFFFFFF)).items():
            out["tl_out_" + nm] = probe([(50_000, A), (49_000, B)], sq, lt)
        R["probe"] = out
        # ---- the tags lock again: a valid request with one field changed (the gate fires before the digests are looked at)
        assert d.derive(SEED, 0, 0x80)["program"] == T["program"]
        base = valid["left1_a"]
        sp = base["sp"]
        mut = {}
        for nm, (sq, lt) in dict(lt_below=(sp.seq, LT_START - 1), lt_above=(sp.seq, LT_START + LT_COUNT), seq_clear=(sp.seq & 0x7FFFFFFF, sp.locktime)).items():
            r = build_req(T, amount, sq, lt, outs, base["sol"], base["tags"])
            d.reset()
            mut[nm] = d.spend(r, 0)["rc"]
        R["mutated_timelock"] = mut
    finally:
        d.close()
    return R


def _no_parse_error(rc):
    return rc in (ERR["UNDECIDED"], ERR["PINS"], 0)


@check("keyharness.driver_consts")
def _consts():
    c = _battery()["consts"]
    exp = dict(N_PINS=79, H_PINS=9, K=4, N_TAGS=113, H_TAGS=8, G=3, CAP_TAGS=1, CUTOFF=120, LT_START=500_000_000,
               LT_COUNT=1 << 29, SEQ_NO_RELATIVE=0x80000000, P=204, **{"E_" + k: v for k, v in ERR.items()})
    assert c == exp, {k: (c[k], exp[k]) for k in exp if c[k] != exp[k]}


@check("keyharness.spend_three_outputs")
def _three_outputs():
    r = _battery()["probe"]
    assert r["two"] == ERR["UNDECIDED"] and r["one"] == ERR["UNDECIDED"], "two and one outputs must pass the output gates: %s" % r
    assert r["three"] == ERR["OUTPUTS"] and r["zero"] == ERR["OUTPUTS"], (r["three"], r["zero"])
    assert r["three_with_opret"] == ERR["OUTPUTS"], r["three_with_opret"]


@check("keyharness.spend_nonstandard_spk")
def _standard_forms():
    r = _battery()["probe"]
    for nm in ("p2wpkh", "p2wsh", "p2tr", "p2pkh", "p2sh"):
        assert r["std_" + nm] == ERR["UNDECIDED"], (nm, r["std_" + nm])
    for nm in ("opret32", "opret20", "opret_short", "v2_34", "p2wpkh_wrongver", "long35", "empty"):
        assert r["bad_" + nm] == ERR["OUTPUTS"], (nm, r["bad_" + nm])
    # 6a 20 <32 bytes>: refused for its form, whatever its value; and before the timelock gate looks at the request
    assert r["pay_opret1"] == ERR["OUTPUTS"] and r["pay_opret0"] == ERR["OUTPUTS"] and r["opret0_pay"] == ERR["OUTPUTS"]
    assert r["opret_badtime"] == ERR["OUTPUTS"]
    assert r["pay_p2wsh1"] == ERR["UNDECIDED"]


@check("keyharness.spend_value_zero")
def _value_zero():
    r = _battery()["probe"]
    assert r["pay_p2wsh1"] == ERR["UNDECIDED"] and r["pay_opret1"] == ERR["OUTPUTS"]
    for nm in ("p2wpkh0", "p2wpkh0_only", "p2wsh0"):
        assert r[nm] == ERR["OUTPUTS"], (nm, r[nm])
    assert r["pay_opret0"] == ERR["OUTPUTS"]
    assert r["zero_badtime"] == ERR["TIMELOCK"], "the value-0 gate comes after the timelock gate"


@check("keyharness.spend_timelock_range")
def _timelock():
    R = _battery()
    r, c = R["probe"], R["consts"]
    assert (c["LT_START"], c["LT_COUNT"], c["SEQ_NO_RELATIVE"]) == (500_000_000, 1 << 29, 1 << 31)
    for nm in ("lo", "hi", "mid"):
        assert _no_parse_error(r["tl_in_" + nm]), (nm, r["tl_in_" + nm])
    for nm in ("seq_bit31_clear", "seq_zero", "lt_below", "lt_above", "lt_zero", "lt_max"):
        assert r["tl_out_" + nm] == ERR["TIMELOCK"], (nm, r["tl_out_" + nm])
    for nm, rc in R["mutated_timelock"].items():
        assert rc == ERR["TIMELOCK"], (nm, rc)
    # two different in-range (sequence, locktime) pairs, each a request the KEY fully accepts
    va, vb = R["valid"]["left1_a"]["sp"], R["valid"]["left1_b"]["sp"]
    assert (va.seq, va.locktime) != (vb.seq, vb.locktime)
    for sp in (va, vb):
        assert SEQ_BIT & sp.seq and LT_START <= sp.locktime < LT_START + LT_COUNT
    assert R["check"]["left1_a"]["rc"] == 0 and R["check"]["left1_b"]["rc"] == 0, R["check"]


@check("keyharness.spend_never_twice")
def _twice():
    R = _battery()
    t, v = R["twice"], R["valid"]
    assert t["a_reveal"]["rc"] == 0 and t["a_reveal"]["used"] == 1 and t["a_reveal"]["out"]
    reqs = {k: v[k]["req"] for k in v}
    assert len({reqs["left1_a"], reqs["left1_b"], reqs["fee_plus1"]}) == 3
    for k in ("b_reveal", "b_check", "fee_reveal"):
        assert t[k]["rc"] == ERR["TWICE"] and not t[k]["out"], (k, t[k]["rc"])
    assert t["a_again"]["rc"] == 0 and t["a_again"]["out"] == t["a_reveal"]["out"], "the same request gets the same openings"
    assert t["a_check"]["rc"] == 0
    assert t["a_reveal"]["rec"] == hashlib.sha256(reqs["left1_a"]).hexdigest(), "the record is SHA-256 of the whole request"
    assert t["b_fresh"]["rc"] == 0 and t["b_fresh"]["out"] != t["a_reveal"]["out"], "the record is what refuses, not the lock"
    items = fvpw_items(t["a_reveal"]["out"])
    assert len(items) == 1 + 8 * 5 + 3 == 44
    T = R["T"]
    sol = v["left1_a"]["sol"]
    assert [items[4 + 5 * (7 - i) + 2] for i in range(8)] == [T["open"][j] for j, _ in sol], "openings of the entries asked for"
    p = R["pins"]
    assert p["a"]["rc"] == 0 and p["b"]["rc"] == ERR["TWICE"] and p["a2"]["rc"] == 0 and p["a2"]["out"] == p["a"]["out"]
    assert len(fvpw_items(p["a"]["out"])) == 1 + 9 * 5 + 4 == 50


@check("keyharness.spend_cap_one")
def _cap():
    R = _battery()
    assert R["consts"]["CAP_TAGS"] == 1
    ph = _phone()
    ok, two = R["valid"]["left1_a"], R["valid"]["left2"]
    for v, left in ((ok, 1), (two, 2)):
        ents = [j for j, _ in v["sol"]]
        assert v["run"] is not None, "tag_run must hold, so that the cap alone decides"
        assert ph.tag_arrangements(ents, v["tags"], cap=10) == left
    assert R["check"]["left1_a"]["rc"] == 0
    assert R["check"]["left2"]["rc"] == ERR["PINS"], R["check"]["left2"]["rc"]


# ---------------------------------------------------------------- V2 layout against qsb2/p2wsh_tags.py
@functools.lru_cache(None)
def _tags_module():
    sys.path.insert(0, str(WT / "pqai-btc-everything/implementation-app"))
    import qsb2.p2wsh_tags as pt
    return pt


@functools.lru_cache(None)
def _v2_vaults():
    d = _Driver()
    out = {}
    try:
        for seed, idx in ((SEED, 0), (SEED, 1), (bytes(64), 0xFFFFFFFF), (bytes((i * 7 + 3) % 256 for i in range(64)), 7)):
            for level in (0xC0, 0xC8, 0xD0, 0xD8):
                v = d.derive(seed, idx, level)
                assert v["rc"] == 0, (level, v)
                out[(seed.hex()[:8], idx, level)] = v
    finally:
        d.close()
    return out


@check("keyharness.v2_layout_equal")
def _v2_layout():
    _read_pqv_c()
    pt, ph = _tags_module(), _phone()
    vs = _v2_vaults()
    assert len(vs) == 16
    for (_, idx, level), v in vs.items():
        bits = level & 0x7F
        limits, n, sched, sizes, cap = pt.LEVELS[bits]
        lock = pt.TagLock(v["s"], int.from_bytes(v["key"], "big"), limits, sched, sizes, cap)
        tag = "level %#x index %d" % (level, idx)
        assert v["n"] == lock.n == n == 113, tag
        assert v["h"] == lock.h == 8 == len(limits), tag
        assert (sched, sizes, cap) == ("AllBlCllllf", "422", 1), tag
        assert v["D"] == list(lock.D) == list(limits), tag
        assert v["script"] == lock.script, "script bytes differ at " + tag
        assert v["codes"] == lock.codes, tag
        assert v["com"] == lock.coms and v["open"] == lock.openings and v["pub"] == lock.pub, tag
        assert v["program"] == hashlib.sha256(lock.script).digest() == hashlib.sha256(v["script"]).digest(), tag
        pl = ph.PublicLock(v["fvpl"])          # phone.py builds the script a third way and checks it against the program
        assert pl.script == v["script"] and pl.codes == v["codes"] and pl.n == 113 and pl.h == 8, tag
    d80 = {v["D"][0] for (_, _, lv), v in vs.items() if lv == 0xD0}
    d88 = {v["D"][0] for (_, _, lv), v in vs.items() if lv == 0xD8}
    assert d80 == {56} and d88 == {55}
    assert all(v["D"][1:] == [59] * 7 for v in vs.values())
    # the script is sensitive to the schedule: another schedule (level 79) gives other bytes
    v = vs[(SEED.hex()[:8], 0, 0xD0)]
    other = pt.TagLock(v["s"], int.from_bytes(v["key"], "big"), *[pt.LEVELS[79][i] for i in (0, 2, 3, 4)])
    assert other.script != v["script"]


@check("keyharness.v2_cells")
def _v2_cells():
    """pqv_derive's cells for N = 113, from first principles: one cell each, offsets below spread >= 2^200."""
    vs = _v2_vaults()
    L = (1 << 247) - 1                      # bounds(59): 2^(8 * 31 - 1) - 1
    lo, hi = L + 1, (N - 1) // 2 - L
    for n, bits in ((113, 245),):
        width = (hi - lo + 1) // n
        spread = width - 2 * L - 1
        assert spread >= 1 << 200 and spread.bit_length() == bits, (spread.bit_length(), bits)
        for k, v in vs.items():
            cells = []
            for s in v["s"]:
                cell, off = divmod(s - lo, width)
                assert off < spread, k
                cells.append(cell)
            assert sorted(cells) == list(range(n)), "the cells are not a permutation at %s" % (k,)


def _derive_in_python(seed, index, level, n):
    """pqv_derive from its description (HMAC-SHA512 draws, Fisher-Yates cells, rejection sampling in a cell), no pqv.c."""
    root = hmac.new(b"Favilla PQSB lock v1", seed, "sha512").digest()

    def draw(tag, item, ctr):
        msg = tag + index.to_bytes(4, "big") + bytes([level]) + item.to_bytes(4, "big") + ctr.to_bytes(4, "big")
        return int.from_bytes(hmac.new(root, msg, "sha512").digest()[:32], "big")
    L = (1 << 247) - 1
    lo, hi = L + 1, (N - 1) // 2 - L
    width = (hi - lo + 1) // n
    spread = width - 2 * L - 1
    bits = spread.bit_length()
    cells = list(range(n))
    for i in range(n - 1, 0, -1):
        j = draw(b"perm", i, 0) % (i + 1)
        cells[i], cells[j] = cells[j], cells[i]
    s, tries = [], []
    for j in range(n):
        for ctr in range(66):
            x = draw(b"scal", j, ctr) & ((1 << bits) - 1)
            if x < spread:
                break
        else:
            raise AssertionError("no try accepted")
        s.append(lo + width * cells[j] + x)
        tries.append(ctr + 1)
    key = next(draw(b"ckey", 0, c) for c in range(66) if 0 < draw(b"ckey", 0, c) < N)
    return s, key, bits, tries


@check("keyharness.v2_derive_python")
def _v2_derive():
    """The V2 vaults the KEY derives (113 secrets, levels with tags) equal an independent Python derivation."""
    for (hs, idx, level), v in _v2_vaults().items():
        seed = {SEED.hex()[:8]: SEED, bytes(64).hex()[:8]: bytes(64)}.get(hs) or bytes((i * 7 + 3) % 256 for i in range(64))
        s, key, bits, _ = _derive_in_python(seed, idx, level, 113)
        assert s == v["s"] and key == int.from_bytes(v["key"], "big") and bits == 245, (hs, idx, level)


# ---------------------------------------------------------------- V1 conformance (pqv_conformance.py, Lean model vs code)
_WARN = re.compile(r"warning: the WSL build tree differs from the sources:\n(?:STALE [^\n]*\n)+\n")


def _norm(b):
    return b.replace(b"\r\n", b"\n")


def _conformance_inputs(clone):
    g0 = clone / "g0"
    model = [p for p in sorted((WT / "Paper/introspection-lean").glob("Introspection/**/*.lean"))
             if p.name in ("FavillaKeyBasic.lean", "FavillaKey64.lean", "FavKeyBasic.lean", "FavKey64Basic.lean", "Derive64.lean", "FavillaKeyMsg.lean")]
    return {"pqv_c": _sha((g0 / "src/pqv.c").read_bytes()), "pqv_h": _sha((g0 / "src/pqv.h").read_bytes()),
            "script": _sha(_norm(CONF.read_bytes())), "model": _sha(b"".join(_norm(p.read_bytes()) for p in model))}


def _run_conformance(clone):
    """Run pqv_conformance.py on the clone (--seeds 11 --rng 20261208) under the global Lean lock; return its output with
    the exit line. The script names PQV_N, which pqv.h of 991c95c renamed to PQV_N_PINS: replaced in memory, the file is
    untouched. The script's own STALE warning, raised by line endings only (CRLF here, LF in the build tree), is checked and cut."""
    lock = subprocess.Popen(["wsl.exe", "-d", "Ubuntu-24.04", "--", "bash", "-c", "exec 9>$HOME/.pqsb-lean.lock; flock 9; echo LOCKED; read x"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert lock.stdout.readline().strip() == "LOCKED"
    src = CONF.read_text(encoding="utf-8")
    if "PQV_N_PINS" in (clone / "g0/src/pqv.h").read_text():
        src = re.sub(r"\bPQV_N\b", "PQV_N_PINS", src)
    old_argv, buf, rc = sys.argv, io.StringIO(), 0
    sys.argv = [str(CONF), str(clone), "--seeds", "11", "--rng", "20261208"]
    try:
        with contextlib.redirect_stdout(buf):
            exec(compile(src, str(CONF), "exec"), {"__name__": "__main__", "__file__": str(CONF)})
    except SystemExit as e:
        rc = e.code or 0
    finally:
        sys.argv = old_argv
        lock.stdin.close()
        lock.wait()
    text = buf.getvalue()
    for name in re.findall(r"^STALE (\S+)$", text, re.M):
        r = subprocess.run(["wsl.exe", "-d", "Ubuntu-24.04", "--", "diff", "-q", "--strip-trailing-cr", "/home/axelb/pqsb-build/introspection-lean/" + name,
                            _wsl(WT / "Paper/introspection-lean" / name)], capture_output=True, text=True)
        assert r.returncode == 0, "the Lean model in the WSL build tree differs from the worktree's: " + name
    return _WARN.sub("", text) + "exit %s\n" % rc


def _conformance(clone, tag):
    _read_pqv_c(clone)
    cache = KH / ("conformance_%s.json" % tag)
    want = _conformance_inputs(clone)
    if cache.exists() and not os.environ.get("AR_KEYHARNESS_RERUN"):
        rec = json.loads(cache.read_text())
        if rec["inputs"] == want:
            return rec["output"]
    out = _run_conformance(clone)
    cache.write_text(json.dumps({"inputs": want, "output": out}, indent=1) + "\n")
    return out


def _assert_conformance(out):
    log = _norm(NOTES_LOG.read_bytes()).decode()
    assert out == log, "the conformance output differs from notes/pqv_conformance.log"
    assert out.endswith("exit 0\n") and "DIFFER" not in out
    assert out.count("code made 18, refused 3") == 2 and out.count("1585 scalars") == 2
    assert out.count(" same") == 2 * 11


@check("keyharness.conformance_991c95c")
def _conformance_main():
    _assert_conformance(_conformance(CLONE, "991c95c"))


@check("keyharness.conformance_09174b0")
def _conformance_v1():
    _assert_conformance(_conformance(CLONE_V1, "09174b0"))
