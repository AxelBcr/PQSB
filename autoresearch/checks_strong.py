"""Checks of the facts that the answer on PQSB issue 7 (question 1, Josh Coverley, 2026-12-10) relies on for the Favilla
KEY's strong vault, at favilla-key b69cae1 (read only clone, sources unchanged): g0/src/pqv.c, g0/src/pqv.h, the command
layer g0/src/pqv_glue.inc and harness/pqsb_split/phone.py. They run the KEY's own code through autoresearch/keyharness/
driver_strong.c (built in WSL by build_strong.sh with the sanitizer flags of build.sh) and compare it with phone.py.
Ids: strong.<name>. Run on its own (prints PASS/FAIL with the pqv.c lines each fact rests on) or through josh_checks.py
(`check` is injected). Each check says whether the fact was run or read.

    python autoresearch/checks_strong.py > autoresearch/keyharness/strong_b69cae1.log
"""
import functools
import hashlib
import hmac
import importlib.util
import os
import pathlib
import random
import struct
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
KH = HERE / "keyharness"
BUILD = KH / ".build"
CLONE = pathlib.Path(os.environ.get("FAVILLA_KEY_CLONE", HERE.parents[1] / "PQSB-ext" / "favilla-key"))
if "check" not in globals():
    CHECKS = {}

    def check(check_id):
        def register(fn):
            CHECKS[check_id] = fn
            return fn
        return register

SHA = {"g0/src/pqv.c": "8aece01747b076a4ecf2f9c0dbd1e13ad42118dcd285a7d6868240a98f8fa74f",
       "g0/src/pqv.h": "0108af80bec4d113a163c27e531a2fc8cfb43aeb83b4228c2a4321468f6a46eb",
       "g0/src/pqv_glue.inc": "788ec08ef37aba23fe1982fb4317772b928cc5ea7341f877d2bea933da668a08",
       "harness/pqsb_split/phone.py": "c76d792a80314ab853f3b1494b5d39d24c5d132eb81af9a594fca4ec88fccc92"}
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LT_START, LT_COUNT, SEQ_BIT = 500_000_000, 1 << 29, 0x80000000
# the answers of the G0's command layer: 0x80 + |pqv code|
RC = dict(ARG=0x81, LOCK=0x82, OUTPUTS=0x83, UNDECIDED=0x84, PINS=0x85, TWICE=0x86, INTERNAL=0x87, TIMELOCK=0x88,
          ROOM=0x89, NONCE=0x8A, APPROVAL=0x8B, APPROVED_OTHER=0xC4)
PQV = dict(OK=0, ARG=-1, LOCK=-2, OUTPUTS=-3, UNDECIDED=-4, PINS=-5, TWICE=-6, INTERNAL=-7, TIMELOCK=-8, ROOM=-9, NONCE=-10,
           APPROVAL=-11)
LEVELS = [(0xC0, 64), (0xC8, 72), (0xD0, 80), (0xD8, 88)]      # the strong vault's level bytes (tags | level)
SEED = bytes(range(64))
SEED2 = bytes(range(100, 164))
PREV = hashlib.sha256(b"strong checks prev").digest()
A = b"\x00\x14" + b"\x11" * 20
B = b"\x00\x14" + b"\x22" * 20
C = b"\x00\x14" + b"\x55" * 20

CITE = {}


def _cite(cid, text):
    CITE[cid] = text


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def _wsl(p):
    p = str(p).replace("\\", "/")
    return "/mnt/" + p[0].lower() + p[2:]


def _sources():
    for rel, h in SHA.items():
        got = _sha((CLONE / rel).read_bytes())
        assert got == h, "%s of %s is not the one of b69cae1 (%s)" % (rel, CLONE.name, got)


# ---------------------------------------------------------------- the driver: built once, cached by source hash
def _driver_exe():
    _sources()
    g0 = CLONE / "g0"
    key = _sha(b"".join(p.read_bytes() for p in (g0 / "src/pqv.c", g0 / "src/pqv.h", g0 / "src/pqv_glue.inc",
                                                   KH / "driver_strong.c", KH / "build_strong.sh")))
    stamp, exe = BUILD / "stamp_strong", BUILD / "driver_strong"
    if not (exe.exists() and stamp.exists() and stamp.read_text() == key):
        r = subprocess.run(["wsl.exe", "-d", "Ubuntu-24.04", "-e", "bash", _wsl(KH / "build_strong.sh"), _wsl(g0)],
                           capture_output=True, text=True)
        assert r.returncode == 0, "driver build failed: " + r.stderr[-1500:]
        stamp.write_text(key)
    return exe


class Driver:
    def __init__(self):
        self.p = subprocess.Popen(["wsl.exe", "-d", "Ubuntu-24.04", "-e", _wsl(_driver_exe())], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)

    def send_many(self, lines):
        self.p.stdin.write("".join(ln + "\n" for ln in lines))
        self.p.stdin.flush()
        res = []
        for _ in lines:
            out = []
            while True:
                ln = self.p.stdout.readline()
                assert ln, "driver died: " + "".join(out)[-1500:]
                if ln.strip() == "END":
                    break
                out.append(ln.rstrip("\n"))
            res.append(out)
        return res

    def send(self, line):
        return self.send_many([line])[0]

    def close(self):
        self.p.stdin.close()
        self.p.wait()

    # ---- the G0's command layer
    def op(self, op, level, index, data=b""):
        ls = self.send("op %d %d %d %s" % (op, level, index, data.hex() if data else "-"))
        pay = ls[1].split()[1]
        return dict(rc=int(ls[0].split()[1]), pay=b"" if pay == "-" else bytes.fromhex(pay), hm=int(ls[2].split()[1]))

    def page_reset(self):
        self.send("page reset")

    def records(self):
        """(approvals PQA2, openings PQR2) on the record page."""
        raw = bytes.fromhex(self.send("page dump")[0].split()[1])
        recs = [raw[8 + 48 * i:8 + 48 * (i + 1)] for i in range((2048 - 8) // 48)]
        return sum(r[:4] == b"PQA2" for r in recs), sum(r[:4] == b"PQR2" for r in recs)

    # ---- the KEY's functions, on the one lock the driver holds
    def dk(self, seed, index, level, strong=1):
        ls = self.send("dk %s %d %d %d" % (seed.hex(), index, level, strong))
        h = ls[0].split()
        v = dict(rc=int(h[1]))
        if v["rc"]:
            return v
        kv = {ln.split()[0]: ln.split()[1:] for ln in ls[1:] if not ln.startswith("S ")}
        v.update(n=int(h[2]), h=int(h[3]), level=int(h[4]), strong=int(h[5]), index=index, seed=seed,
                 key=bytes.fromhex(kv["KEY"][0]), pub=bytes.fromhex(kv["PUB"][0]), program=bytes.fromhex(kv["PROGRAM"][0]),
                 nkey=bytes.fromhex(kv["NKEY"][0]), fvpl=bytes.fromhex(kv["FVPL"][0]), codes=list(map(int, kv["CODES"])),
                 s=[int(ln.split()[2], 16) for ln in ls if ln.startswith("S ")])
        return v

    def apprhash(self, outs, prev, vout, amount):
        return bytes.fromhex(self.send("apprhash %s %s %d %d" % (outs.hex() or "-", prev.hex(), vout, amount))[0].split()[1])

    def nonce(self, h):
        return bytes.fromhex(self.send("nonce " + h.hex())[0].split()[1])

    def strong_hash(self, req):
        ls = self.send("strong_hash " + req.hex())
        return int(ls[0].split()[1]), bytes.fromhex(ls[1].split()[1]), int(ls[2].split()[1])

    def strong_check(self, req, h):
        ls = self.send("strong_check %s %s" % (req.hex(), h.hex()))
        return int(ls[0].split()[1]), int(ls[1].split()[1])

    def spend(self, req, reveal):
        ls = self.send("spend %d %s" % (reveal, req.hex()))
        h = ls[0].split()
        out = ls[1].split()[1]
        return dict(rc=int(h[1]), out=b"" if out == "-" else bytes.fromhex(out), used=int(ls[2].split()[1]))

    def ctest(self, d, e, coarse7, D):
        return int(self.send("ctest %064x %d %s %d" % (d, e, coarse7.hex(), D))[0].split()[1])

    def czero(self, z0, z1, e, coarse7):
        return int(self.send("czero %064x %064x %d %s" % (z0, z1, e, coarse7.hex()))[0].split()[1])

    def room(self, level):
        return int(self.send("room %d" % level)[0].split()[1])

    def consts(self):
        f = self.send("consts")[0].split()[1:]
        names = ["ARG", "LOCK", "OUTPUTS", "UNDECIDED", "PINS", "TWICE", "INTERNAL", "TIMELOCK", "ROOM", "NONCE", "APPROVAL",
                 "MAX_OUT", "CAP_TAGS", "LT_START", "LT_COUNT", "SEQ_NO_RELATIVE", "P"]
        return dict(zip(names, map(int, f)))


@functools.lru_cache(None)
def _phone():
    spec = importlib.util.spec_from_file_location("strong_phone", CLONE / "harness/pqsb_split/phone.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


# ---------------------------------------------------------------- Python side of the KEY's arithmetic and formats
def py_nkey(seed, index, level):
    root = hmac.digest(b"Favilla PQSB strong v1", seed, "sha512")
    msg = b"nkey" + index.to_bytes(4, "big") + bytes([level]) + (0).to_bytes(4, "big") + (0).to_bytes(4, "big")
    return hmac.digest(root, msg, "sha512")[:32]


def outs_ser(outputs):
    return b"".join(struct.pack("<Q", v) + bytes([len(s)]) + s for v, s in outputs)


def py_appr(outputs, prev, vout, amount):
    return hashlib.sha256(outs_ser(outputs) + prev + struct.pack("<IQ", vout, amount)).digest()


def py_nonce(nkey, program, h):
    return hmac.digest(nkey, b"FVN2" + program + h, "sha512")[:32]


def opret(nonce, value=0):
    return (value, b"\x6a\x20" + nonce)


def appr_req(program, prev, vout, amount, value, spk, change=0, camt=0, cspk=b""):
    """The G0's APPROVE request (op 3): program | coin | one recipient | change (none, next vault, address)."""
    b = program + prev + struct.pack("<IQ", vout, amount) + struct.pack("<Q", value) + bytes([len(spk)]) + spk + bytes([change])
    if change:
        b += struct.pack("<Q", camt)
    if change == 2:
        b += bytes([len(cspk)]) + cspk
    return b


def fvps(lock, prev, vout, amount, seq, lt, outputs, ent=None, tags=(8, 9, 10)):
    """An FVPS v1 request, entries by position (all +1 unless given). The entries need not form a passing spend."""
    ent = ent if ent is not None else [(i, 1) for i in range(lock["h"])]
    b = b"FVPS" + bytes([1, lock["level"]]) + struct.pack("<I", lock["index"]) + lock["program"] + prev
    b += struct.pack("<IQII", vout, amount, seq, lt) + bytes([len(outputs)]) + outs_ser(outputs)
    b += b"".join(bytes([j, 0 if e == 1 else 1]) for j, e in ent)
    return b + bytes(tags)


def fvpw_items(out):
    assert out[:4] == b"FVPW" and out[4] == 1
    items, k = [], 6
    for _ in range(out[5]):
        items.append(out[k + 1:k + 1 + out[k]])
        k += 1 + out[k]
    assert k == len(out) and len(items) == out[5]
    return items


# secp256k1 ECDSA, to check the co-signature the KEY makes against the digest phone.py computes
_P = 2 ** 256 - 2 ** 32 - 977
_G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
      0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def _padd(a, b):
    if a is None or b is None:
        return a or b
    if a[0] == b[0] and (a[1] + b[1]) % _P == 0:
        return None
    lam = (3 * a[0] * a[0] * pow(2 * a[1], -1, _P) if a == b else (b[1] - a[1]) * pow(b[0] - a[0], -1, _P)) % _P
    x = (lam * lam - a[0] - b[0]) % _P
    return x, (lam * (a[0] - x) - a[1]) % _P


def _pmul(k, p):
    r = None
    while k:
        if k & 1:
            r = _padd(r, p)
        p, k = _padd(p, p), k >> 1
    return r


def ecdsa_ok(pub33, z, sig_with_type):
    x = int.from_bytes(pub33[1:], "big")
    y = pow((x ** 3 + 7) % _P, (_P + 1) // 4, _P)
    pub = (x, y if y & 1 == pub33[0] & 1 else _P - y)
    der = sig_with_type[:-1]
    assert der[0] == 0x30 and der[2] == 0x02
    lr = der[3]
    r = int.from_bytes(der[4:4 + lr], "big")
    assert der[4 + lr] == 0x02
    s = int.from_bytes(der[6 + lr:6 + lr + der[5 + lr]], "big")
    if not (0 < r < N and 0 < s < N):
        return False
    w = pow(s, -1, N)
    pt = _padd(_pmul(z * w % N, _G), _pmul(r * w % N, pub))
    return pt is not None and pt[0] % N == r


def search(pl, prev, vout, amount, outputs, lt_after=None):
    """phone.py's search inside the room of the lock's level (the nonce allowed by the KEY), optionally past a locktime."""
    ph = _phone()
    sp = ph.Spend(pl, prev, vout, amount, outputs)
    room = ph.nonce_room(pl)
    keep = (ph.LOCKTIME_START, ph.LOCKTIME_COUNT)
    try:
        if lt_after is not None:
            ph.LOCKTIME_START = lt_after + 1
            ph.LOCKTIME_COUNT = room - (lt_after + 1 - LT_START)
            room = ph.LOCKTIME_COUNT
        sol, tries = sp.search(limit=room)
    finally:
        ph.LOCKTIME_START, ph.LOCKTIME_COUNT = keep
    assert sol, "no transaction in %d tries" % tries
    assert ph.nonce_allowed(pl, sp.seq, sp.locktime)
    return sp, sol, tries


# ---------------------------------------------------------------- F1: the nonce
@functools.lru_cache(None)
def _nonce_battery():
    d = Driver()
    R = {}
    try:
        T = d.dk(SEED, 0, 0xC0)
        assert T["rc"] == 0 and T["strong"] == 1 and T["n"] == 113
        R["T"] = T
        R["consts"] = d.consts()
        outs = [(50_000, A)]
        H = d.apprhash(outs_ser(outs), PREV, 0, 100_000)
        R["h_py"], R["h_c"] = py_appr(outs, PREV, 0, 100_000), H
        R["nkey_py"] = py_nkey(SEED, 0, 0xC0)
        R["nonce_c"] = d.nonce(H)
        R["nonce_py"] = py_nonce(R["nkey_py"], T["program"], H)

        def approve(outputs_value=50_000, spk=A, prev=PREV, vout=0, amount=100_000, change=0, camt=0, cspk=b"", seed=SEED, index=0,
                    level=0xC0):
            d.page_reset()
            d.send("seed " + seed.hex())
            prog = T["program"] if (seed, index, level) == (SEED, 0, 0xC0) else d.dk(seed, index, level)["program"]
            r = d.op(3, level, index, appr_req(prog, prev, vout, amount, outputs_value, spk, change, camt, cspk))
            assert r["rc"] == 0, r["rc"]
            return r["pay"][:32]
        d.dk(SEED, 0, 0xC0)
        base = approve()
        R["op3_nonce"] = base
        d.page_reset()
        d.send("seed " + SEED.hex())
        r1 = d.op(3, 0xC0, 0, appr_req(T["program"], PREV, 0, 100_000, 50_000, A))
        r2 = d.op(3, 0xC0, 0, appr_req(T["program"], PREV, 0, 100_000, 50_000, A))      # the same payment again, from its record
        R["again"] = (r1["rc"], r2["rc"], r1["pay"][:32], r2["pay"][:32], d.records())
        # every field, one change at a time: a fresh approval each, the nonce compared
        var = {"base": base}
        flip = lambda b, i: b[:i] + bytes([b[i] ^ 1]) + b[i + 1:]
        var["value+1"] = approve(outputs_value=50_001)
        for i in range(len(A)):
            var["spk[%d]" % i] = approve(spk=flip(A, i))
        var["spk_other_form"] = approve(spk=b"\x00\x20" + b"\x11" * 32)
        for i in range(32):
            var["prev[%d]" % i] = approve(prev=flip(PREV, i))
        var["vout+1"] = approve(vout=1)
        var["amount+1"] = approve(amount=100_001)
        var["change_to_address"] = approve(change=2, camt=30_000, cspk=B)
        var["change_amount"] = approve(change=2, camt=30_001, cspk=B)
        R["var"] = var
        # the same ingredients through the direct function, to cover every byte of the outputs and the coin
        direct = {"base": d.apprhash(outs_ser(outs), PREV, 0, 100_000)}
        ob = outs_ser(outs)
        for i in range(len(ob)):
            direct["outs[%d]" % i] = d.apprhash(flip(ob, i), PREV, 0, 100_000)
        for i in range(32):
            direct["prev[%d]" % i] = d.apprhash(ob, flip(PREV, i), 0, 100_000)
        for i in range(32):
            direct["vout_bit%d" % i] = d.apprhash(ob, PREV, 1 << i, 100_000)
        for i in range(64):
            direct["amount_bit%d" % i] = d.apprhash(ob, PREV, 0, 100_000 ^ (1 << i))
        R["direct"] = direct
        # another seed, another index, another level, the ordinary vault of the same words
        n2 = approve(seed=SEED2)
        R["seed2"] = n2
        d.send("seed " + SEED.hex())
        R["index1"] = approve(index=1)
        R["level72"] = approve(level=0xC8)
        P0 = d.dk(SEED, 0, 0xC0, 0)
        R["plain"] = (P0["program"], P0["nkey"])
        R["nkey2"] = d.dk(SEED2, 0, 0xC0)["nkey"]
    finally:
        d.close()
    return R


_cite("strong.f1_nonce_keyed", "run: pqv.c 608-613 (pqv_nonce), 294 (nkey from the strong root), 291 (strong label); python recomputation")
_cite("strong.f1_nonce_binds_payment_and_coin", "run: pqv.c 602-607 (pqv_appr_hash), 620-622 (strong_req), glue 194-196, 204; 0 collisions over every byte of the outputs, prev txid, vout, amount")
_cite("strong.f1_nonce_per_seed", "run: pqv.c 291-294, 608-613; two seeds, two indexes, two levels, strong vs ordinary label")


@check("strong.f1_nonce_keyed")
def _f1_keyed():
    R = _nonce_battery()
    T = R["T"]
    assert R["nkey_py"] == T["nkey"], "nkey is not HMAC(HMAC('Favilla PQSB strong v1', seed), 'nkey'|index|level|0|0)[:32]"
    assert R["h_py"] == R["h_c"], "pqv_appr_hash is not SHA-256(outputs | prev | vout LE4 | amount LE8)"
    assert R["nonce_py"] == R["nonce_c"] == R["op3_nonce"], "nonce is not HMAC-SHA512(nkey, 'FVN2'|program|H)[:32]"
    rc1, rc2, n1, n2, (na, nr) = R["again"]
    assert rc1 == rc2 == 0 and n1 == n2 == R["nonce_c"], "the same payment, the same nonce, also when asked twice"
    assert (na, nr) == (1, 0), "asking twice writes one approval record: %s" % ((na, nr),)
    assert R["var"]["base"] == n1, "a fresh page gives the same nonce again (no random draw)"
    return "nonce %s" % R["nonce_c"].hex()


@check("strong.f1_nonce_binds_payment_and_coin")
def _f1_binds():
    R = _nonce_battery()
    for name, table in (("op3", R["var"]), ("pqv_appr_hash", R["direct"])):
        vals = list(table.values())
        assert len(set(vals)) == len(vals), "%s: two inputs share an output: %s" % (name, [k for k, v in table.items() if vals.count(v) > 1])
    return "%d approvals through op 3 and %d hashes through pqv_appr_hash, all different" % (len(R["var"]), len(R["direct"]))


@check("strong.f1_nonce_per_seed")
def _f1_seed():
    R = _nonce_battery()
    base = R["var"]["base"]
    assert R["seed2"] != base and R["index1"] != base and R["level72"] != base, "other seed, index or level must give another nonce"
    assert R["nkey2"] != R["T"]["nkey"]
    prog, nkey = R["plain"]
    assert prog != R["T"]["program"] and nkey == bytes(32), "the ordinary vault of the same words shares no program and has no nonce key"
    return "seed, index and level each change the nonce; nonce key of the ordinary label is zero"


def py_secrets(seed, index, level, label, n=113):
    """The secrets of a lock with tags as pqv.c derives them (its 'their cells' loop), from the root HMAC-SHA512(label, seed)."""
    root = hmac.digest(label, seed, "sha512")

    def draw(tag, item, ctr):
        msg = tag + index.to_bytes(4, "big") + bytes([level]) + item.to_bytes(4, "big") + ctr.to_bytes(4, "big")
        return int.from_bytes(hmac.digest(root, msg, "sha512")[:32], "big")
    lm = 2 ** 247 - 1
    lo, hi = lm + 1, (N - 1) // 2 - lm
    width = (hi - lo + 1) // n
    spread = width - 2 * lm - 1
    keep = (1 << spread.bit_length()) - 1
    cells = list(range(n))
    for i in range(n - 1, 0, -1):
        j = draw(b"perm", i, 0) % (i + 1)
        cells[i], cells[j] = cells[j], cells[i]
    out = []
    for j in range(n):
        ctr = 0
        while (x := draw(b"scal", j, ctr) & keep) >= spread:
            ctr += 1
        out.append(lo + width * cells[j] + x)
    return out


@functools.lru_cache(None)
def _derive_battery():
    d = Driver()
    try:
        return {k: d.dk(SEED, 3, 0xD0, k) for k in (0, 1)}
    finally:
        d.close()


_cite("strong.derive_same_algorithm_other_label", "run: pqv.c 282-334 (pqv_derive_kind: strong only swaps the root label and adds the nkey draw); git diff 991c95c b69cae1")


@check("strong.derive_same_algorithm_other_label")
def _derive_same():
    R = _derive_battery()
    for strong, label in ((0, b"Favilla PQSB lock v1"), (1, b"Favilla PQSB strong v1")):
        v = R[strong]
        assert v["rc"] == 0 and v["strong"] == strong
        assert v["s"] == py_secrets(SEED, 3, 0xD0, label), "the secrets of the %s vault are not the 113-entry derivation under its label" % ("strong" if strong else "ordinary")
    assert R[0]["s"] != R[1]["s"]
    return "the ordinary and the strong vault of the same words, index 3, level 0xD0: all 113 secrets equal an independent Python derivation under their own label"


# ---------------------------------------------------------------- F2 to F5 on one vault
@functools.lru_cache(None)
def _vault_battery():
    ph = _phone()
    d = Driver()
    R = {"search": {}}
    try:
        d.send("seed " + SEED.hex())
        d.page_reset()
        T = d.dk(SEED, 0, 0xC0)
        pl = ph.PublicLock(T["fvpl"])
        assert pl.strong and pl.level == 0xC0
        R["T"] = T
        nonceP = py_nonce(T["nkey"], T["program"], py_appr([(50_000, A)], PREV, 0, 100_000))
        base = d.op(4, 0xC0, 0)
        R["op4"] = base
        hm0 = base["hm"]
        wrong = bytes([nonceP[0] ^ 1]) + nonceP[1:]
        sec = 0x80000001
        reqs = dict(
            right=fvps(T, PREV, 0, 100_000, sec, LT_START, [(50_000, A), opret(nonceP)]),
            wrong=fvps(T, PREV, 0, 100_000, sec, LT_START, [(50_000, A), opret(wrong)]),
            noform=fvps(T, PREV, 0, 100_000, sec, LT_START, [(50_000, A), (49_000, B)]),
            only_nonce=fvps(T, PREV, 0, 100_000, sec, LT_START, [opret(nonceP)]))
        nonceQ = py_nonce(T["nkey"], T["program"], py_appr([(50_000, A)], PREV, 0, 100_001))
        reqs["Q_right"] = fvps(T, PREV, 0, 100_001, sec, LT_START, [(50_000, A), opret(nonceQ)])
        reqs["Q_wrong"] = fvps(T, PREV, 0, 100_001, sec, LT_START, [(50_000, A), opret(bytes([nonceQ[0] ^ 1]) + nonceQ[1:])])
        # ---- F2: before any approval
        R["unapproved"] = {k: d.op(5, 0xC0, 0, v) for k, v in reqs.items()}
        # the KEY's own two steps, on the lock the driver holds
        rc, h, hmac_n = d.strong_hash(reqs["right"])
        R["strong_hash"] = (rc, h, hmac_n, py_appr([(50_000, A)], PREV, 0, 100_000))
        R["strong_check_other_hash"] = d.strong_check(reqs["right"], bytes(32))
        R["strong_check_right"] = d.strong_check(reqs["right"], h)
        R["strong_check_wrong"] = d.strong_check(reqs["wrong"], h)
        # ---- approve P: one recipient, no change
        ap = appr_req(T["program"], PREV, 0, 100_000, 50_000, A)
        a1 = d.op(3, 0xC0, 0, ap)
        R["approve"] = (a1["rc"], a1["pay"][:32], nonceP, a1["hm"] - hm0)
        R["approved"] = {k: d.op(5, 0xC0, 0, v) for k, v in reqs.items()}
        # the ordinary path (op 2) cannot open a strong vault's request
        R["op2"] = d.op(2, 0xC0, 0, reqs["right"])
        # ---- the search, the nonce output fixed
        outsA = [(50_000, A), opret(nonceP)]
        spA, solA, trA = search(pl, PREV, 0, 100_000, outsA)
        reqA = spA.request(solA)
        R["search"]["A"] = (spA.seq, spA.locktime, trA)
        R["reqA"] = reqA
        # ---- F3: the request varied, the approval for P in place
        def build(outputs, seq=None, lt=None, ent=None):
            return fvps(T, PREV, 0, 100_000, spA.seq if seq is None else seq, spA.locktime if lt is None else lt, outputs,
                        ent if ent is not None else solA, tuple(spA.tags))
        assert build(outsA) == reqA, "my request builder differs from phone.py's"
        flipn = bytes([nonceP[0] ^ 1]) + nonceP[1:]
        var = {
            "wrong_nonce": build([(50_000, A), opret(flipn)]),
            "nonce_moved_first": build([opret(nonceP), (50_000, A)]),
            "nonce_value_1": build([(50_000, A), opret(nonceP, 1)]),
            "nonce_script_6a21": build([(50_000, A), (0, b"\x6a\x21" + nonceP)]),
            "nonce_short_6a14": build([(50_000, A), (0, b"\x6a\x14" + nonceP[:20])]),
            "nonce_alone": build([opret(nonceP)]),
            "no_nonce": build([(50_000, A)]),
            "nonce_twice": build([(50_000, A), opret(nonceP), opret(nonceP)]),
            "nonce_then_change": build([(50_000, A), opret(nonceP), (10_000, B)]),
            "change_unapproved": build([(50_000, A), (10_000, B), opret(nonceP)]),
            "recipient_value_changed": build([(50_001, A), opret(nonceP)]),
        }
        R["var"] = {k: d.op(5, 0xC0, 0, v) for k, v in var.items()}
        R["var_req"] = var
        # ---- F5: one approval
        ap_other = appr_req(T["program"], PREV, 0, 100_000, 40_000, A)
        ap_coin = appr_req(T["program"], PREV, 1, 100_000, 50_000, A)
        ap_amount = appr_req(T["program"], PREV, 0, 100_001, 50_000, A)
        ap_change = appr_req(T["program"], PREV, 0, 100_000, 50_000, A, 2, 30_000, B)
        R["second_approval"] = {k: d.op(3, 0xC0, 0, v) for k, v in dict(outputs=ap_other, coin=ap_coin, amount=ap_amount, change=ap_change).items()}
        again = d.op(3, 0xC0, 0, ap)
        R["approve_again"] = (again["rc"], again["pay"][:32])
        R["records_before_open"] = d.records()
        spA2, solA2, trA2 = search(pl, PREV, 0, 100_000, outsA, lt_after=spA.locktime)
        reqA2 = spA2.request(solA2)
        R["search"]["A2"] = (spA2.seq, spA2.locktime, trA2)
        o1 = d.op(5, 0xC0, 0, reqA)
        o2 = d.op(5, 0xC0, 0, reqA)
        o3 = d.op(5, 0xC0, 0, reqA2)
        R["open"] = (o1, o2, o3)
        R["records_after_open"] = d.records()
        R["after_open"] = dict(approve_same=d.op(3, 0xC0, 0, ap), approve_other=d.op(3, 0xC0, 0, ap_other),
                               unapproved=d.op(5, 0xC0, 0, reqs["Q_right"]), wrong_nonce=d.op(5, 0xC0, 0, var["wrong_nonce"]),
                               op2=d.op(2, 0xC0, 0, reqA))
        # the co-signature the KEY made, against the digest phone.py computes (BIP 143, input 0, the last code)
        zA = spA.digests()[-1]
        zA2 = spA2.digests()[-1]
        items = fvpw_items(o1["pay"])
        R["cosig"] = (ecdsa_ok(T["pub"], zA, items[0]), ecdsa_ok(T["pub"], zA2, items[0]), zA != zA2)
        # ---- F3 positive control with change before the nonce: vault 1, change to an address
        T1 = d.dk(SEED, 1, 0xC0)
        pl1 = ph.PublicLock(T1["fvpl"])
        d.send("seed " + SEED.hex())
        apc = appr_req(T1["program"], PREV, 0, 100_000, 50_000, A, 2, 30_000, B)
        ac = d.op(3, 0xC0, 1, apc)
        assert ac["rc"] == 0
        nonceC = ac["pay"][:32]
        assert nonceC == py_nonce(T1["nkey"], T1["program"], py_appr([(50_000, A), (30_000, B)], PREV, 0, 100_000))
        outsC = [(50_000, A), (30_000, B), opret(nonceC)]
        spC, solC, trC = search(pl1, PREV, 0, 100_000, outsC)
        R["search"]["C"] = (spC.seq, spC.locktime, trC)
        reqC = spC.request(solC)
        no_change = fvps(T1, PREV, 0, 100_000, spC.seq, spC.locktime, [(50_000, A), opret(nonceC)], solC, tuple(spC.tags))
        other_change = fvps(T1, PREV, 0, 100_000, spC.seq, spC.locktime, [(50_000, A), (30_001, B), opret(nonceC)], solC, tuple(spC.tags))
        R["change"] = dict(no_change=d.op(5, 0xC0, 1, no_change), other_change=d.op(5, 0xC0, 1, other_change), ok=d.op(5, 0xC0, 1, reqC),
                           nonce_differs=nonceC != nonceP, nonce=nonceC, last_output=reqC[-(16 + 3 + 43):-(16 + 3)])
        R["nonceP"] = nonceP
        R["hm0"] = hm0
    finally:
        d.close()
    return R


_cite("strong.f2_approval_before_nonce", "run: glue 251-259 (op 5), 255-257; pqv.c 614-638; hmac_sha512 calls counted")
_cite("strong.f3_nonce_last_value_zero", "run: pqv.c 549-552, 567, 614-638 (strong_req, strong_check); glue 255-257; change before the nonce accepted")
_cite("strong.f5_one_approval_one_opening", "run: glue 157-212 (op 3: 176, 196-201), 235-243, 266-272; pqv.c 701-705, 736")


@check("strong.f2_approval_before_nonce")
def _f2():
    R = _vault_battery()
    hm0, un, ap = R["op4"]["hm"], R["unapproved"], R["approved"]
    for k in ("right", "wrong", "Q_right", "Q_wrong"):
        assert un[k]["rc"] == RC["APPROVAL"], "unapproved %s: rc %#x" % (k, un[k]["rc"])
        assert un[k]["hm"] == hm0, "the keyed nonce was computed for an unapproved payment (%s: %d hmacs, derive alone %d)" % (k, un[k]["hm"], hm0)
    assert un["right"]["rc"] == un["wrong"]["rc"], "the answer depends on the nonce for an unapproved payment"
    # the two refusals before the lookup read the request alone: no nonce-shaped last output
    for k in ("noform", "only_nonce"):
        assert un[k]["rc"] == RC["NONCE"] and un[k]["hm"] == hm0, (k, un[k])
    rc, h, hm, hpy = R["strong_hash"]
    assert rc == 0 and hm == 0 and h == hpy, "pqv_strong_hash uses no secret"
    assert R["strong_check_other_hash"] == (PQV["APPROVAL"], 0), R["strong_check_other_hash"]
    assert R["strong_check_right"] == (0, 1) and R["strong_check_wrong"] == (PQV["NONCE"], 1), (R["strong_check_right"], R["strong_check_wrong"])
    rc, nonce, nonceP, dh = R["approve"]
    assert rc == 0 and nonce == nonceP and dh == 1, R["approve"]
    # once the payment is approved the nonce is computed (one HMAC) and compared
    assert ap["wrong"]["rc"] == RC["NONCE"] and ap["wrong"]["hm"] == hm0 + 1, ap["wrong"]
    assert ap["right"]["rc"] == RC["UNDECIDED"] and ap["right"]["hm"] == hm0 + 1, "right nonce passes the strong gate: %s" % ap["right"]
    for k in ("Q_right", "Q_wrong"):
        assert ap[k]["rc"] == RC["APPROVAL"] and ap[k]["hm"] == hm0, "another payment stays unapproved: %s" % ap[k]
    return "unapproved: rc 0x8B with %d hmacs (derive alone %d) for right and wrong nonce; approved: right nonce -> pqv_spend (0x84), wrong -> 0x8A" % (un["right"]["hm"], hm0)


@check("strong.f3_nonce_last_value_zero")
def _f3():
    R = _vault_battery()
    v, rcs = R["var"], {k: x["rc"] for k, x in R["var"].items()}
    assert rcs["wrong_nonce"] == RC["NONCE"], rcs
    assert rcs["nonce_moved_first"] == RC["OUTPUTS"] and rcs["nonce_then_change"] == RC["OUTPUTS"] and rcs["nonce_twice"] == RC["OUTPUTS"], rcs
    assert rcs["nonce_value_1"] == RC["OUTPUTS"], rcs
    for k in ("nonce_script_6a21", "nonce_short_6a14", "nonce_alone", "no_nonce"):
        assert rcs[k] == RC["NONCE"], (k, rcs)
    assert rcs["change_unapproved"] == RC["APPROVAL"] and rcs["recipient_value_changed"] == RC["APPROVAL"], rcs
    o1 = R["open"][0]
    assert o1["rc"] == 0 and len(o1["pay"]) > 0, "the control (nonce last, value 0, right nonce, inside the room) must open: %#x" % o1["rc"]
    last = R["reqA"][-(16 + 3 + 43):-(16 + 3)]
    assert last == struct.pack("<Q", 0) + b"\x22" + b"\x6a\x20" + R["nonceP"], "the control's last output is 0 | 34 | 6a20 | nonce"
    ch = R["change"]
    assert ch["ok"]["rc"] == 0 and ch["nonce_differs"], "a change output before the nonce opens: %#x" % ch["ok"]["rc"]
    assert ch["last_output"] == struct.pack("<Q", 0) + b"\x22" + b"\x6a\x20" + ch["nonce"], ch["last_output"].hex()
    assert ch["no_change"]["rc"] == RC["APPROVAL"] and ch["other_change"]["rc"] == RC["APPROVAL"], "approval covers the change too"
    return "refusals %s; opened with change: %s" % ({k: hex(x) for k, x in rcs.items()}, hex(ch["ok"]["rc"]))


@check("strong.f5_one_approval_one_opening")
def _f5():
    R = _vault_battery()
    for k, r in R["second_approval"].items():
        assert r["rc"] == RC["APPROVED_OTHER"] and not r["pay"], "a second approval (%s) must be refused: %#x" % (k, r["rc"])
    rc, nonce = R["approve_again"]
    assert rc == 0 and nonce == R["nonceP"], "the same payment again is answered from its record"
    assert R["records_before_open"] == (1, 0), R["records_before_open"]
    o1, o2, o3 = R["open"]
    assert o1["rc"] == 0 and o2["rc"] == 0 and o1["pay"] == o2["pay"] and o1["pay"], "the same request twice: the same openings"
    assert o3["rc"] == RC["TWICE"] and not o3["pay"], "a different valid request after an opening: refused (never twice): %#x" % o3["rc"]
    assert R["records_after_open"] == (1, 1), R["records_after_open"]
    ao = R["after_open"]
    assert ao["approve_same"]["rc"] == RC["TWICE"] and ao["approve_other"]["rc"] == RC["TWICE"], "no approval once the vault is opened"
    assert ao["unapproved"]["rc"] == RC["APPROVAL"] and ao["wrong_nonce"]["rc"] == RC["NONCE"]
    assert R["op2"]["rc"] == RC["LOCK"] and ao["op2"]["rc"] == RC["LOCK"], "the ordinary opening (op 2) refuses a strong vault's request"
    return "second approvals (outputs, coin, amount, change) -> 0xC4; open twice -> same %d bytes; other request -> 0x86; records %s" % (
        len(o1["pay"]), R["records_after_open"])


# ---------------------------------------------------------------- F4: the counter and the room
@functools.lru_cache(None)
def _room_battery():
    ph = _phone()
    d = Driver()
    R = {"room": {}, "probe": {}}
    try:
        d.send("seed " + SEED.hex())
        d.page_reset()
        for lv, bits in LEVELS:
            T = d.dk(SEED, 0, lv)
            pl = ph.PublicLock(T["fvpl"])
            room = d.room(lv)
            R["room"][lv] = (room, ph.nonce_room(pl))
            nonce = py_nonce(T["nkey"], T["program"], py_appr([(50_000, A)], PREV, 0, 100_000))
            a = d.op(3, lv, 0, appr_req(T["program"], PREV, 0, 100_000, 50_000, A))
            assert a["rc"] == 0 and a["pay"][:32] == nonce

            def probe(seq_counter, off, seq_bit=True, lt=None):
                seq = (SEQ_BIT if seq_bit else 0) | seq_counter
                req = fvps(T, PREV, 0, 100_000, seq, LT_START + off if lt is None else lt, [(50_000, A), opret(nonce)])
                return d.op(5, lv, 0, req)["rc"]
            cmax, omax = (room - 1) // LT_COUNT + 1, (room - 1) % LT_COUNT
            outside = (cmax, omax + 1) if omax + 1 < LT_COUNT else (cmax + 1, 0)
            P = {"in_first": probe(1, 0), "in_last": probe(cmax, omax), "out_next": probe(*outside), "out_next_counter": probe(cmax + 1, 0),
                 "out_counter0": probe(0, 0), "out_huge": probe(0x7FFFFFFF, LT_COUNT - 1), "in_mid_counter": probe(max(1, cmax // 2), 17) if cmax > 2 else None,
                 "tl_seq_bit31_clear": probe(1, 0, seq_bit=False), "tl_lt_below": probe(1, 0, lt=LT_START - 1),
                 "tl_lt_above": probe(1, 0, lt=LT_START + LT_COUNT)}
            R["probe"][lv] = (P, cmax, omax)
    finally:
        d.close()
    return R


_cite("strong.f4_counter_room", "run: pqv.c 598-601 (pqv_room), 635-636 (the room test), 564 (the timelock range), glue 257")


@check("strong.f4_counter_room")
def _f4_room():
    R = _room_battery()
    lines = []
    for lv, bits in LEVELS:
        room, phone_room = R["room"][lv]
        assert room == phone_room, "pqv_room(%#x) = %d but phone.py's nonce_room = %d" % (lv, room, phone_room)
        P, cmax, omax = R["probe"][lv]
        for k in ("in_first", "in_last", "in_mid_counter"):
            if P[k] is not None:
                assert P[k] == RC["UNDECIDED"], "level %d, %s: inside the room the strong gate passes (pqv_spend answers 0x84), got %#x" % (bits, k, P[k])
        for k in ("out_next", "out_next_counter", "out_counter0", "out_huge"):
            assert P[k] == RC["ROOM"], "level %d, %s: outside the room is 0x89, got %#x" % (bits, k, P[k])
        for k in ("tl_seq_bit31_clear", "tl_lt_below", "tl_lt_above"):
            assert P[k] == RC["TIMELOCK"], "level %d, %s: %#x" % (bits, k, P[k])
        lines.append("level %d: pqv_room = %d = counter 1..%d, locktime offset 0..%d at the last counter" % (bits, room, cmax, omax))
    return "; ".join(lines)


@functools.lru_cache(None)
def _digest_battery():
    ph = _phone()
    d = Driver()
    R = {}
    try:
        T = d.dk(SEED, 0, 0x80)
        pl = ph.PublicLock(T["fvpl"])
        outs = [(50_000, A), (49_000, B)]
        found = []
        for start in (1, 2):
            sp = ph.Spend(pl, PREV, 0, 100_000, outs)
            sol, tries = sp.search(limit=100_000, start_seq=start)
            assert sol and (sp.seq & 0x7FFFFFFF) == start
            found.append((sp, sol))
        R["found"] = []
        for sp, sol in found:
            req = sp.request(sol)
            d.send("reset")
            r = d.spend(req, 1)
            assert r["rc"] == 0, r["rc"]
            R["found"].append((sp, fvpw_items(r["out"])[0], sp.digests()[-1]))
        R["pub"] = T["pub"]
        # one transaction, only the counter changed: the digest the KEY signs follows it
        sp0 = found[0][0]
        z0 = sp0.digests()[-1]
        seq0, lt0 = sp0.seq, sp0.locktime
        sp0.seq = seq0 + 1
        z_seq = sp0.digests()[-1]
        sp0.seq, sp0.locktime = seq0, lt0 + 1
        z_lt = sp0.digests()[-1]
        sp0.locktime = lt0
        R["bump"] = (z0, z_seq, z_lt)
    finally:
        d.close()
    return R


_cite("strong.f4_counter_in_digest", "run: pqv.c 580-595 (digest: nSequence line 591, hashSequence 667, nLockTime 593, hashOutputs 592, 668), 731 (co-signature on z[H])")


@check("strong.f4_counter_in_digest")
def _f4_digest():
    R = _digest_battery()
    (sp1, cs1, z1), (sp2, cs2, z2) = R["found"]
    assert sp1.seq != sp2.seq and z1 != z2
    assert ecdsa_ok(R["pub"], z1, cs1) and not ecdsa_ok(R["pub"], z2, cs1), "the KEY's co-signature (seq %d) must verify under the digest of its own request only" % (sp1.seq & 0x7FFFFFFF)
    assert ecdsa_ok(R["pub"], z2, cs2) and not ecdsa_ok(R["pub"], z1, cs2), "same for seq %d" % (sp2.seq & 0x7FFFFFFF)
    z0, z_seq, z_lt = R["bump"]
    assert len({z0, z_seq, z_lt}) == 3, "BIP 143 digest: one more nSequence or one more nLockTime changes it"
    return "co-signatures verify under phone.py's BIP 143 digest of their own request (seq %d and %d); each fails under the other request's digest" % (
        sp1.seq & 0x7FFFFFFF, sp2.seq & 0x7FFFFFFF)


# ---------------------------------------------------------------- F6: every answer is a function of the coarse values and the request
def phone_verdict(ph, pl, z, ent, es, tags):
    """What phone.py's coarse-only reasoning says pqv_spend must answer: 0, UNDECIDED or PINS (pqv codes)."""
    for i in range(pl.h):
        d = 2 * (z[i + 1] - z[i]) % N
        c = pl.coarse[ent[i]]
        if ph.coarse_test(d, es[i], c, pl.D[i]) != 1 or ph.zero_risk(z[i] % N, z[i + 1] % N, es[i], c):
            return PQV["UNDECIDED"]
    if len(set(ent)) != len(ent) or len(set(tags)) != len(tags) or set(tags) & set(ent):
        return PQV["PINS"]
    if ph.tag_run(list(ent), list(tags)) is None:
        return PQV["PINS"]
    left = ph.tag_arrangements(list(ent), list(tags))
    return 0 if 1 <= left <= ph.TCAP else PQV["PINS"]


def prod_len(lists):
    n = 1
    for x in lists:
        n *= len(x)
    return n


SOLUTIONS = 25


def coarse_of(s):
    return s >> 204


@functools.lru_cache(None)
def _verdict_battery():
    ph = _phone()
    d = Driver()
    rnd = random.Random(20261213)
    R = {}
    try:
        T = d.dk(SEED, 0, 0x80)
        pl = ph.PublicLock(T["fvpl"])
        assert [coarse_of(s) for s in T["s"]] == pl.coarse
        outs = [(50_000, A), (49_000, B)]
        rows, hist, ncoarse, tried = [], {}, 0, 1500

        def add(name, sp, z, ent, es, tags):
            req = b"FVPS" + bytes([1, T["level"]]) + struct.pack("<I", 0) + T["program"] + PREV
            req += struct.pack("<IQII", 0, 100_000, sp.seq, sp.locktime) + bytes([2]) + outs_ser(outs)
            req += b"".join(bytes([j, 0 if e == 1 else 1]) for j, e in zip(ent, es)) + bytes(tags)
            rows.append((name, req, phone_verdict(ph, pl, z, ent, es, tags)))
        # transactions phone.py's own search finds (tags solved by phone.py), and requests derived from each
        keep = (ph.LOCKTIME_START, ph.LOCKTIME_COUNT)
        try:
            for _ in range(SOLUTIONS):
                sp = ph.Spend(pl, PREV, 0, 100_000, outs)
                ph.LOCKTIME_START, ph.LOCKTIME_COUNT = LT_START + rnd.randrange(LT_COUNT - 100_000), 100_000
                sol, _ = sp.search(limit=100_000, start_seq=rnd.randint(1, 3))
                assert sol
                z = sp.digests()
                ent, es, tags = [j for j, _ in sol], [e for _, e in sol], list(sp.tags)
                add("phone_solution", sp, z, ent, es, tags)
                i = rnd.randrange(pl.h)
                e2 = list(es); e2[i] = -e2[i]
                add("sign_flipped", sp, z, ent, e2, tags)
                en2 = list(ent); en2[i] = rnd.randrange(pl.n)
                add("entry_replaced", sp, z, en2, es, tags)
                t2 = list(tags); t2[rnd.randrange(3)] = rnd.randrange(pl.n)
                add("tag_replaced", sp, z, ent, es, t2)
                add("tags_swapped", sp, z, ent, es, [tags[1], tags[0], tags[2]])
        finally:
            ph.LOCKTIME_START, ph.LOCKTIME_COUNT = keep
        # random transactions: the positions that pass on the coarse values take entries at random
        sp = ph.Spend(pl, PREV, 0, 100_000, outs)
        for _ in range(tried):
            sp.seq = SEQ_BIT | rnd.randint(1, 3)
            sp.locktime = LT_START + rnd.randrange(LT_COUNT)
            z = sp.digests()
            cand = [[x for x in ph.candidates(pl, 2 * (z[i + 1] - z[i]) % N, pl.D[i])
                     if not ph.zero_risk(z[i] % N, z[i + 1] % N, x[1], pl.coarse[x[0]])] for i in range(pl.h)]
            if all(cand):
                ncoarse += 1
                pick = [rnd.choice(c) for c in cand]
                add("coarse_pass_random_pins", sp, z, [j for j, _ in pick], [e for _, e in pick], rnd.sample(range(pl.n), 3))
            add("all_random", sp, z, [rnd.randrange(pl.n) for _ in range(pl.h)], [rnd.choice((1, -1)) for _ in range(pl.h)],
                rnd.sample(range(pl.n), 3))
        verdicts = []
        for name, req, want in rows:
            d.send("reset")
            got = d.spend(req, 0)["rc"]
            verdicts.append((name, req, want, got))
            hist[(name, got)] = hist.get((name, got), 0) + 1
        R["rows"], R["hist"], R["tried"], R["coarse_pass"] = verdicts, hist, tried, ncoarse
        # the accepted ones opened, and the answer unchanged when the hidden 204 bits of every secret are redrawn
        acc = [r for r in verdicts if r[3] == 0][:12]
        other = [r for r in verdicts if r[3] != 0][:40]
        resample = []
        for name, req, want, got in acc + other:
            for mode in ("zeros", "ones", "random", "random"):
                lines = []
                for j, s in enumerate(T["s"]):
                    low = {"zeros": 0, "ones": (1 << 204) - 1}.get(mode)
                    low = rnd.getrandbits(204) if low is None else low
                    lines.append("setsecret %d %064x" % (j, (s >> 204 << 204) | low))
                d.send_many(lines)
                d.send("reset")
                reveal = 1 if got == 0 else 0
                resample.append((name, got, d.spend(req, reveal)["rc"], mode))
        R["resample"] = resample
        d.dk(SEED, 0, 0x80)                                  # the true secrets again
        # the coarse predicate: the KEY's against phone.py's, around every edge of its two windows
        w = (1 << 204) - 1
        cases = 0
        bad = []
        for D in (55, 56, 57, 58, 59):
            a_, L_ = ph.bounds(D)
            for e in (1, -1):
                for edge in (a_, L_, N - L_, N - a_):
                    for off in (-2, -1, 0, 1, 2, w - 1, w, w + 1, -w, -w - 1):
                        for c in (0, 1, rnd.getrandbits(50), (N - 1) // 2 >> 204):
                            tlo = (edge + off) % N
                            slo = c << 204
                            dd = (tlo - slo) % N if e == 1 else (tlo + slo + w) % N
                            got = d.ctest(dd, e, c.to_bytes(7, "big"), D)
                            want = ph.coarse_test(dd, e, c, D)
                            cases += 1
                            if got != want:
                                bad.append((D, e, c, off, got, want))
        R["ctest"] = (cases, bad[:5], len(bad))
    finally:
        d.close()
    return R


_cite("strong.f6_verdict_matches_coarse_only_decision", "run: pqv.c 672-698 (the verdict of pqv_spend), 367-383 (pqv_coarse_test), 385-394; phone.py 247-266, 441-448")
_cite("strong.f6_verdict_independent_of_hidden_bits", "run: pqv.c 678-679 (only pqv_coarse of s is read), 721-727 (exact test, key_of); secrets redrawn below bit 204, zeros and ones included")


@check("strong.f6_verdict_matches_coarse_only_decision")
def _f6_match():
    R = _verdict_battery()
    bad = [(n, w, g) for n, _, w, g in R["rows"] if w != g]
    assert not bad, "pqv_spend differs from phone.py's coarse-only decision on %d of %d requests: %s" % (len(bad), len(R["rows"]), bad[:5])
    h = {}
    for (name, got), n in R["hist"].items():
        h.setdefault(got, 0)
        h[got] += n
    assert h.get(0, 0) >= 25 and h.get(PQV["UNDECIDED"], 0) >= 100 and h.get(PQV["PINS"], 0) >= 30, "too few of each verdict to mean anything: %s" % h
    cases, bad, nbad = R["ctest"]
    assert nbad == 0, "pqv_coarse_test differs from phone.py's coarse_test on %d of %d edge cases: %s" % (nbad, cases, bad)
    return "%d requests on %d random transactions (%d with every position passing): accepted %d, UNDECIDED %d, PINS %d, all equal to phone.py; pqv_coarse_test = coarse_test on %d edge cases" % (
        len(R["rows"]), R["tried"], R["coarse_pass"], h.get(0, 0), h.get(PQV["UNDECIDED"], 0), h.get(PQV["PINS"], 0), cases)


@check("strong.f6_verdict_independent_of_hidden_bits")
def _f6_hidden():
    R = _verdict_battery()
    bad = [r for r in R["resample"] if r[1] != r[2]]
    assert not bad, "the verdict moved when the hidden bits of the secrets were redrawn: %s" % bad[:5]
    acc = [r for r in R["resample"] if r[1] == 0]
    assert len(acc) >= 40, len(acc)
    return "%d redraws (low 204 bits all 0, all 1, random) of every secret: every verdict unchanged, %d of them openings (rc 0) with the real exact test" % (
        len(R["resample"]), len(acc))


@functools.lru_cache(None)
def _zero_battery():
    ph = _phone()
    d = Driver()
    rnd = random.Random(7)
    R = {}
    try:
        inv2 = (N + 1) // 2
        # ---- pqv_coarse_zero on constructed s = 2 e z1 and s = -2 e z0, with the interval's both ends
        cases, bad = 0, []
        w = (1 << 204) - 1
        for _ in range(60):
            s_base = rnd.randrange(1, (1 << 255) - (1 << 204))
            for e in (1, -1):
                for lowbits in (0, w, rnd.getrandbits(204)):
                    s = (s_base >> 204 << 204) | lowbits
                    c = s >> 204
                    cb = c.to_bytes(7, "big")
                    z1_zeroA = (e * s * inv2) % N                       # s = 2 e z1
                    z0_zeroB = (-e * s * inv2) % N                      # s = -2 e z0
                    z_other = rnd.randrange(N)
                    for (z0, z1, key) in ((z_other, z1_zeroA, "A"), (z0_zeroB, z_other, "B")):
                        got = d.czero(z0, z1, e, cb)
                        want = int(ph.zero_risk(z1, z0, e, c))
                        cases += 1
                        if got != 1 or want != 1:
                            bad.append(("hit", key, e, hex(lowbits), got, want))
                        # the bucket next to it holds no zero key (unless a second key lands there)
                        for nb in (c - 1, c + 1):
                            if 0 <= nb < (1 << 51):
                                got = d.czero(z0, z1, e, nb.to_bytes(7, "big"))
                                want = int(ph.zero_risk(z1, z0, e, nb))
                                cases += 1
                                if got != want or got != 0:
                                    bad.append(("miss", key, e, nb, got, want))
        R["czero"] = (cases, bad[:5], len(bad))
        R["zero_key_algebra"] = []
        for e in (1, -1):
            z1 = rnd.randrange(N)
            s = (2 * e * z1) % N
            c = (e * s * inv2) % N                                     # pqv_spend: c = e s k, k = (n + 1) / 2
            R["zero_key_algebra"].append((c - z1) % N)                 # key A scalar: x = c - z1
        # ---- the whole of pqv_spend on a zero bucket: a transaction in which position I has t = 2 z0 inside [a, L],
        # so that a secret with s = 2 e z1 (the KEY's opening key A would be zero) passes the coarse test
        T = d.dk(SEED, 0, 0x80)
        pl = ph.PublicLock(T["fvpl"])
        outs = [(50_000, A), (49_000, B)]
        sp = ph.Spend(pl, PREV, 0, 100_000, outs)
        I = 3
        a_, L_ = ph.bounds(59)
        found, tries, attempts = None, 0, 0
        while not found:
            tries += 1
            assert tries < 400_000, "no transaction found"
            sp.seq = SEQ_BIT | 1
            sp.locktime = LT_START + rnd.randrange(LT_COUNT)
            z = sp.digests()
            t2 = 2 * z[I + 1] % N
            u = min(t2, N - t2)
            if not (a_ + (1 << 206) <= u <= L_ - (1 << 206)):
                continue
            cand = [[x for x in ph.candidates(pl, 2 * (z[i + 1] - z[i]) % N, pl.D[i])
                     if not ph.zero_risk(z[i] % N, z[i + 1] % N, x[1], pl.coarse[x[0]])] if i != I else [(j, 1) for j in range(pl.n)]
                    for i in range(pl.h)]
            cand[I] = [(j, 1) for j in rnd.sample(range(pl.n), 6)]
            if not all(cand) or prod_len(cand) > 12:
                continue
            attempts += 1
            got = ph.tag_assign(cand) if attempts <= 6 else ([rnd.choice(c) for c in cand], rnd.sample(range(pl.n), 3))
            if got:
                found = (sp.seq, sp.locktime, got)
        R["tags_solved"] = attempts <= 6
        seq, lt, (sol, tags) = found
        sp.seq, sp.locktime = seq, lt
        z = sp.digests()
        ent, es = [j for j, _ in sol], [e for _, e in sol]
        jI = ent[I]
        s_zero = (2 * es[I] * (z[I] % N)) % N                           # s = 2 e z1: key A zero
        req = b"FVPS" + bytes([1, T["level"]]) + struct.pack("<I", 0) + T["program"] + PREV
        req += struct.pack("<IQII", 0, 100_000, sp.seq, sp.locktime) + bytes([2]) + outs_ser(outs)
        req += b"".join(bytes([j, 0 if e == 1 else 1]) for j, e in sol) + bytes(tags)
        out = {}
        for name, s in (("zero_bucket", s_zero), ("bucket_above", s_zero + (1 << 204)), ("bucket_below", s_zero - (1 << 204)),
                        ("zero_bucket_low_bits_0", s_zero >> 204 << 204), ("zero_bucket_low_bits_1", (s_zero >> 204 << 204) | w)):
            d.send("setsecret %d %064x" % (jI, s))
            c = s >> 204
            coarse_ok = ph.coarse_test(2 * (z[I + 1] - z[I]) % N, es[I], c, pl.D[I])
            saved = pl.coarse[jI]
            pl.coarse[jI] = c
            want = phone_verdict(ph, pl, z, ent, es, tags)
            pl.coarse[jI] = saved
            d.send("reset")
            r = d.spend(req, 1)
            out[name] = dict(rc=r["rc"], want=want, coarse_test=coarse_ok, zero=d.czero(z[I + 1] % N, z[I] % N, es[I], c.to_bytes(7, "big")))
        R["spend"] = out
        R["spend_info"] = (tries, I, es[I])
    finally:
        d.close()
    return R


_cite("strong.f6_zero_bucket_undecided", "run: pqv.c 385-394 (pqv_coarse_zero), 679 (undecided), 725-727 (key_of zero); phone.py 260-266, 442")


@check("strong.f6_zero_bucket_undecided")
def _f6_zero():
    R = _zero_battery()
    cases, bad, nbad = R["czero"]
    assert nbad == 0, "pqv_coarse_zero: %d of %d constructed cases wrong: %s" % (nbad, cases, bad)
    assert R["zero_key_algebra"] == [0, 0], "s = 2 e z1 gives key A scalar zero"
    out = R["spend"]
    z = out["zero_bucket"]
    assert z["coarse_test"] == 1 and z["zero"] == 1, "the zero bucket must pass the coarse test and be flagged: %s" % z
    for name, r in out.items():
        assert r["rc"] == r["want"], "%s: pqv_spend %d, phone.py %d" % (name, r["rc"], r["want"])
    assert out["zero_bucket"]["rc"] == PQV["UNDECIDED"] and out["zero_bucket_low_bits_0"]["rc"] == PQV["UNDECIDED"] and out["zero_bucket_low_bits_1"]["rc"] == PQV["UNDECIDED"], \
        "every secret of the zero bucket (low bits 0, 1 or the zero key itself) is undecided"
    for name in ("bucket_above", "bucket_below"):
        assert out[name]["zero"] == 0 and out[name]["rc"] != PQV["UNDECIDED"], "a neighbouring bucket passes the coarse stage: %s %s" % (name, out[name])
        assert out[name]["rc"] == (0 if R["tags_solved"] else out[name]["rc"]), "a neighbouring bucket opens when the tags fit: %s" % out[name]
    tries, I, e = R["spend_info"]
    return "pqv_coarse_zero right on %d constructed cases (both keys, both ends of the bucket, neighbours); in a transaction found after %d tries position %d (e=%+d) holding s = 2 e z1: UNDECIDED, the buckets above and below pass the coarse stage (%s)" % (
        cases, tries, I, e, "rc %d, %d: opened" % (out["bucket_above"]["rc"], out["bucket_below"]["rc"]) if R["tags_solved"] else "rc %d, %d" % (out["bucket_above"]["rc"], out["bucket_below"]["rc"]))


# ---------------------------------------------------------------- the sources are the ones of b69cae1
@check("strong.sources_b69cae1")
def _sources_check():
    _sources()
    head = subprocess.run(["git", "-C", str(CLONE), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    assert head.startswith("b69cae1"), "clone HEAD is " + head
    c = Driver()
    try:
        k = c.consts()
    finally:
        c.close()
    assert k["LT_START"] == LT_START and k["LT_COUNT"] == LT_COUNT and k["SEQ_NO_RELATIVE"] == SEQ_BIT and k["P"] == 204 and k["MAX_OUT"] == 4 and k["CAP_TAGS"] == 1
    for name, v in PQV.items():
        if name != "OK":
            assert k[name] == v, (name, k[name], v)
    return "pqv.c, pqv.h, pqv_glue.inc and phone.py hash as at " + head[:7]


_cite("strong.sources_b69cae1", "run: sha256 of the four files, git HEAD, the constants of pqv.h")


def _main():
    head = subprocess.run(["git", "-C", str(CLONE), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    print("favilla-key %s (%s)" % (head, CLONE))
    for rel in SHA:
        print("  sha256 %s  %s" % (_sha((CLONE / rel).read_bytes()), rel))
    print("  driver: %s, built by keyharness/build_strong.sh (sanitizers address,undefined, pqv.c unchanged)" % (KH / "driver_strong.c").name)
    for cid, fn in CHECKS.items():
        try:
            detail = fn()
            print("PASS %s   [%s]" % (cid, CITE.get(cid, "")))
            if detail:
                print("     " + detail)
        except Exception as e:  # noqa: BLE001
            print("FAIL %s: %s   [%s]" % (cid, (str(e) or type(e).__name__).splitlines()[0], CITE.get(cid, "")))
        sys.stdout.flush()


if __name__ == "__main__":
    _main()
