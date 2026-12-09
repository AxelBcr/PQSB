"""Script assertions of worker `scripts`: the numeric and textual claims of the reply to Josh (PQSB issue 7).

`check` is injected by josh_checks.py. Every number is recomputed from a source file of the repo (the Lean files, the
paper, the qsb2 builders, pqv.c / pqv.h of the read-only favilla-key clones), not restated. Ids: scripts.<claim>.
"""
import hashlib
import itertools
import math
import pathlib
import random
import re
import subprocess
import sys
from fractions import Fraction

WT = pathlib.Path(__file__).resolve().parent.parent
LEAN = WT / "Paper" / "introspection-lean" / "Introspection"
TEX = WT / "Paper" / "introspection-pqsb.tex"
APP = WT / "pqai-btc-everything" / "implementation-app"
KEY_V1 = pathlib.Path("C:/Users/axelb/Desktop/Project/PQSB/favilla-key")            # 09174b0
KEY_MAIN = pathlib.Path("C:/Users/axelb/Desktop/Project/PQSB/favilla-key-main")     # 991c95c

# the claims' own figures, rounded the way the draft or the ledger prints them
PQV_C_SHA256 = "49cf2ffbe5bc62f4c1232ea13b179728318326d59b377b2aba8d73379b6ad477"   # main 991c95c
PQV_C_V1_SHA256 = "7d46365d7dc7f0cb55b81880d98de486d286e936384d021f9458458e2b1bd37d"  # 09174b0


def _text(path):
    return pathlib.Path(path).read_text(encoding="utf-8")


def _tex_line(needle):
    """(1-based line number, line) of the single tex line containing needle."""
    hits = [(i + 1, l) for i, l in enumerate(_text(TEX).splitlines()) if needle in l]
    assert len(hits) == 1, "expected one tex line with %r, found %d" % (needle, len(hits))
    return hits[0]


def _lean_alpha(relpath, name, mu_d):
    """The exponent r of `theorem <name> : segwitAlpha <mu_d> <= 2^-r` as the Lean source states it, and its statement."""
    src = _text(LEAN / relpath)
    m = re.search(r"theorem %s\b(.*?)\(-\((\d+) / 1000 : ℝ\)\)" % re.escape(name), src, re.S)
    assert m, "no alpha statement for " + name
    stmt = m.group(1)
    assert mu_d in " ".join(stmt.split()), "%s does not state segwitAlpha %s: %s" % (name, mu_d, stmt)
    return int(m.group(2)) / 1000


def _alphas():
    """Lean's certified alpha exponents: tags (TagsNum.lean), pins (FavillaAlpha.lean at 80, AlphaNum.lean at 88)."""
    return {
        ("tags", 80): _lean_alpha("Compose/TagsNum.lean", "tags_alpha_80", "segwitAlpha 1 (tagsD8 56)"),
        ("tags", 88): _lean_alpha("Compose/TagsNum.lean", "tags_alpha_88", "segwitAlpha 1 (tagsD8 55)"),
        ("pins", 80): _lean_alpha("Compose/FavillaAlpha.lean", "segwit_alpha_80", "segwitAlpha 120 _root_.PQSB.segwitD80"),
        ("pins", 88): _lean_alpha("Compose/AlphaNum.lean", "segwit_alpha_88", "segwitAlpha 120 _root_.PQSB.segwitD88"),
    }


_MODS = {}


def _qsb2():
    if not _MODS:
        if str(APP) not in sys.path:
            sys.path.insert(0, str(APP))
        from qsb2 import ecc, model, p2wsh_pins, p2wsh_tags, predicate, script, tx
        _MODS.update(ecc=ecc, model=model, P=p2wsh_pins, T=p2wsh_tags, pr=predicate, sc=script, tx=tx)
    return _MODS


def _tries_bits():
    """log2 of the owner's tries 1/theta from the builders' own owner_tries, for the four (lock, level) pairs."""
    m = _qsb2()
    return {
        ("tags", 80): math.log2(m["T"].TagLock.level(80).owner_tries()),
        ("tags", 88): math.log2(m["T"].TagLock.level(88).owner_tries()),
        ("pins", 80): math.log2(m["P"].PinLock.level(80).owner_tries()),
        ("pins", 88): math.log2(m["P"].PinLock.level(88).owner_tries()),
    }


# ------------------------------------------------------------------ answer 1
@check("scripts.a1_2_rule_text")
def _a1_2():
    _, line = _tex_line("Grover's algorithm finds a forgery at a target of")
    assert "about $2^{\\beta/2}$ evaluations of the forgery test" in line
    assert "They have to run one after another on one coherent machine" in line


@check("scripts.a1_3_grover")
def _a1_3():
    assert 80 / 2 == 40 and 88 / 2 == 44
    al = _alphas()
    assert al[("tags", 80)] == 79.999 and al[("tags", 88)] == 87.999
    assert al[("pins", 80)] == 80.093 and al[("pins", 88)] == 88.093
    for (lock, lvl), r in al.items():
        assert abs(r / 2 - lvl / 2) < 0.06, "alpha 2^-%s of %s at %d is not about 2^-%d" % (r, lock, lvl, lvl)
    assert (round(al[("tags", 80)] / 2, 1), round(al[("tags", 88)] / 2, 1)) == (40.0, 44.0)
    assert (round(al[("pins", 80)] / 2, 2), round(al[("pins", 88)] / 2, 2)) == (40.05, 44.05)
    n, line = _tex_line("Grover's algorithm finds a forgery at a target of")
    assert "about $2^{44}$ evaluations at $\\beta=88$" in line and "$2^{48}$ at $\\beta=96$" in line
    assert "2^{40}" not in line, "the paper does print 2^40: the ledger says it does not"


@check("scripts.a1_4_quote")
def _a1_4():
    """Documents a DRAFT ERROR: the draft quotes 'before the spend confirms'; the paper says 'is confirmed'."""
    tex = " ".join(_text(TEX).split())
    assert "the evaluations also have to finish before the spend is confirmed." in tex
    assert "before the spend confirms" not in tex, "the draft quotation IS in the paper"


# ------------------------------------------------------------------ answer 2
def _floor_bits(E, b=160):
    """-log2 of the at-rest floor (Q+1) E 2^-(b-1), per query."""
    return b - 1 - math.log2(E)


def _check_paper_floor_text():
    n, line = _tex_line("Until the owner spends, no opening is public.")
    for s in ("(Q+1)\\,E\\,2^{-159}", "fewer than a thousand in our constructions", "about 150-bit securit",
              "about $2^{75}$ Grover iterations", "at most 400 commitments (PQSB-legacy) or at most 126 (PQSB-segwit)"):
        assert s in line, "paper line lacks " + s


@check("scripts.a2_2_floor")
def _a2_2():
    _check_paper_floor_text()
    E_max = 2 * 400                                   # E counts values and links: twice the commitments of PQSB-legacy
    assert E_max < 1000 and 2 * 126 < 1000
    got = {E: _floor_bits(E) for E in (1000, 356, 113, 79)}
    assert [round(got[E], 2) for E in (1000, 356, 113)] == [149.03, 150.52, 152.18]
    assert all(149.0 <= v <= 152.7 for v in got.values()), got      # about 150 bits for every E up to a thousand


@check("scripts.a2_3_sqrt75")
def _a2_3():
    _check_paper_floor_text()
    n, line = _tex_line("Grover's algorithm finds a forgery at a target of")
    assert "for coins at rest about $2^{75}$" in line
    for E in (1000, 400):                             # reading 1: sqrt of the floor 2^159/E; reading 2: sqrt(2^160/E)
        r1, r2 = (159 - math.log2(E)) / 2, (160 - math.log2(E)) / 2
        assert abs(r1 - 75) < 0.5 and abs(r2 - 75) < 0.7, (E, r1, r2)
    assert round((159 - math.log2(1000)) / 2, 2) == 74.52 and round((159 - math.log2(400)) / 2, 2) == 75.18
    assert round((160 - math.log2(1000)) / 2) == 75


@check("scripts.a2_4_about_76")
def _a2_4():
    half = lambda E: (159 - math.log2(E)) / 2
    assert (round(half(79), 2), round(half(113), 2)) == (76.35, 76.09)
    assert round(half(2 * 79), 2) == 75.85 and round(half(2 * 113), 2) == 75.59      # links counted: E = 2N
    assert Fraction(128, 2 ** 159) == Fraction(1, 2 ** 152) and 152 / 2 == 76          # Lean's flat floor
    assert "(Q + 1)·128·2^-159 = (Q + 1)·2^-152" in _text(LEAN / "PQSB/AtRest.lean")
    for E in (79, 113, 158, 226):
        assert round(half(E)) == 76, E
    for E in (158, 226):
        assert 75.5 < half(E) < 76.5
    # the other reading, sqrt(2^160/E): half a bit more, still within one bit of 76
    assert all(abs((160 - math.log2(E)) / 2 - 76) < 1 for E in (79, 113))


# ------------------------------------------------------------------ answer 5
@check("scripts.a5_4_wide_hash")
def _a5_4():
    f = lambda E: (256 - 1 - math.log2(E)) / 2
    assert [round(f(E), 2) for E in (113, 79, 226)] == [124.09, 124.35, 123.59]
    assert all(123 < f(E) < 125 for E in (79, 113, 126, 226)), "not about 2^124"


def _script32(mod, coms_n, *args, **kw):
    """The builder's own script_of with n 32-byte commitments: OP_HASH160 -> OP_HASH256 (0xaa) and OP_RIPEMD160 ->
    OP_SHA256 (0xa8) for the commitment checks (one byte each, as before)."""
    old = mod.OP_HASH160, mod.OP_RIPEMD160
    mod.OP_HASH160, mod.OP_RIPEMD160 = 0xAA, 0xA8
    try:
        return mod.script_of([bytes([i % 251, i // 251]) * 16 for i in range(coms_n)], *args, **kw)
    finally:
        mod.OP_HASH160, mod.OP_RIPEMD160 = old


@check("scripts.a5_7_sizes32")
def _a5_7():
    m = _qsb2()
    T, P = m["T"], m["P"]
    tl, pl = T.TagLock.level(80), P.PinLock.level(80)
    assert (len(pl.script), len(tl.script)) == (1985, 2686)                          # 20-byte baselines
    pins32 = _script32(P, pl.n, pl.pub, pl.D, pl.k)
    tags32 = _script32(T, tl.n, tl.pub, tl.D, tl.sched, tl.sizes)
    assert len(pins32) == 1985 + 12 * 79 == 2933, len(pins32)
    assert len(tags32) == 2686 + 12 * 113 == 4042, len(tags32)
    assert len(T.TagLock.level(88).script) == 2686 and len(P.PinLock.level(88).script) == 1985
    assert m["sc"].count_ops(tags32) == m["sc"].count_ops(tl.script) == 201
    assert m["sc"].count_ops(pins32) == m["sc"].count_ops(pl.script)
    # the builder's own standardness figure (qsb2/model.py p2wsh_relay_rules): 3,600 bytes
    assert "len(witness[-1]) > 3600" in _text(APP / "qsb2" / "model.py")
    assert len(pins32) <= 3600 < len(tags32)
    assert abs(len(pins32) - 2930) <= 3 and abs(len(tags32) - 4040) <= 2             # Josh's rounded figures
    assert 2686 <= 2800 < len(tags32)                                                # PQV_SCRIPT_MAX of pqv.h at main


# ------------------------------------------------------------------ answer 6
def _cost_bits(N, tries_bits, alpha_bits):
    """log2 of N/theta + 1/(N alpha)."""
    return math.log2(N * 2.0 ** tries_bits + 2.0 ** alpha_bits / N)


@check("scripts.a6_3_tries")
def _a6_3():
    t = _tries_bits()
    assert [round(t[k], 2) for k in (("tags", 80), ("tags", 88), ("pins", 80), ("pins", 88))] == [27.46, 35.46, 31.79, 39.79]
    # tags: independent of owner_tries(), from ff and p_exact with the part kept read from DRAWS (19,644 of 60,000)
    m = _qsb2()
    T, pr = m["T"], m["pr"]
    draws = T.DRAWS[("AllBlCllllf", "422", 113)]
    assert sum(draws) == 60000
    kept = draws[1] / 60000                                                          # cap 1: draws leaving 1 arrangement
    for lvl in (80, 88):
        D = T.LEVELS[lvl][0]
        theta = pr.ff(113, 8) * math.prod(pr.p_exact(d) for d in D) * kept
        assert abs(-math.log2(theta) - t[("tags", lvl)]) < 1e-9
    # N passing transactions cost N/theta tries: the mean of the number of tries to N successes (exact, theta = 1/8)
    p, N = Fraction(1, 8), 5
    mean = sum(Fraction(k) * math.comb(k - 1, N - 1) * p ** N * (1 - p) ** (k - N) for k in range(N, 600))
    assert abs(float(mean) - N / float(p)) < 1e-6


@check("scripts.a6_5_amgm")
def _a6_5():
    t, al = _tries_bits(), _alphas()
    cost = lambda N, a, b: N / a + 1 / (N * b)
    rng = random.Random(65)
    cases = [(2.0 ** -t[k], 2.0 ** -al[k]) for k in t] + [(10 ** rng.uniform(-12, -1), 10 ** rng.uniform(-30, -10)) for _ in range(50)]
    for theta, alpha in cases:
        bound = 2 / math.sqrt(theta * alpha)
        Nstar = math.sqrt(theta / alpha)
        assert abs(cost(Nstar, theta, alpha) / bound - 1) < 1e-9, "the minimum is not 2/sqrt(theta alpha) at N*"
        for e in range(-8, 9):                                                       # N* shifted by 2^(e/2)
            assert cost(Nstar * 2.0 ** (e / 2), theta, alpha) >= bound * (1 - 1e-12)
    # exact: theta = 1/a^2, alpha = 1/b^2, N = m^2 (rationals): N/theta + 1/(N alpha) - 2ab = (a m - b/m)^2
    for _ in range(200):
        a, b, mm = (Fraction(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6)) for _ in range(3))
        N = mm * mm
        assert N * a * a + b * b / N - 2 * a * b == (a * mm - b / mm) ** 2 >= 0
    # success chance at the optimum: after 1/(N* alpha) tries of per-try chance p = N* alpha it is 1 - (1-p)^(1/p) = 1 - 1/e
    for theta, alpha in cases[:4]:
        p = math.sqrt(theta / alpha) * alpha
        assert abs((1 - math.exp(math.log1p(-p) / p)) - (1 - math.exp(-1))) < 1e-6 and round(1 - math.exp(-1), 2) == 0.63


@check("scripts.a6_6_tags_cost")
def _a6_6():
    t, al = _tries_bits(), _alphas()
    got = [1 + (t[("tags", b)] + al[("tags", b)]) / 2 for b in (80, 88)]
    assert [round(g, 2) for g in got] == [54.73, 62.73] and all(abs(g - w) < 0.05 for g, w in zip(got, (54.73, 62.73)))
    for b, g in zip((80, 88), got):                                                  # the cost at N*, from the sum itself
        Nstar = math.sqrt(2.0 ** -t[("tags", b)] / 2.0 ** -al[("tags", b)])
        assert abs(_cost_bits(Nstar, t[("tags", b)], al[("tags", b)]) - g) < 1e-6


@check("scripts.a6_7_pins_cost")
def _a6_7():
    t, al = _tries_bits(), _alphas()
    got = [1 + (t[("pins", b)] + al[("pins", b)]) / 2 for b in (80, 88)]
    assert [round(g, 2) for g in got] == [56.94, 64.94] and all(abs(g - w) < 0.05 for g, w in zip(got, (56.94, 64.94)))
    assert abs(87 - math.log2(120) - 80.0931) < 1e-4                                 # by hand 120 * 2^-87
    for b, g in zip((80, 88), got):
        Nstar = math.sqrt(2.0 ** -t[("pins", b)] / 2.0 ** -al[("pins", b)])
        assert abs(_cost_bits(Nstar, t[("pins", b)], al[("pins", b)]) - g) < 1e-6


@check("scripts.a6_8_right_size")
def _a6_8():
    t, al = _tries_bits(), _alphas()
    mine = {k: 1 + (t[k] + al[k]) / 2 for k in t}
    josh = {80: 55, 88: 64}                                                          # DOC:298: 2^55 at 80, 2^64 at 88
    assert all(abs(mine[(lock, b)] - josh[b]) <= 2.0 for lock in ("tags", "pins") for b in (80, 88))
    assert round(max(abs(mine[(lock, b)] - josh[b]) for lock in ("tags", "pins") for b in (80, 88)), 2) == 1.94


@check("scripts.a6_10_cap")
def _a6_10():
    t, al = _tries_bits(), _alphas()
    # log2 N* = (b - a)/2 with a = log2(1/theta), b = -log2(alpha)
    nstar = {k: (al[k] - t[k]) / 2 for k in t}
    assert (round(nstar[("tags", 80)], 2), round(nstar[("pins", 80)], 2)) == (26.27, 24.15)
    assert (round(al[("tags", 80)] - t[("tags", 80)], 2), round(al[("pins", 80)] - t[("pins", 80)], 2)) == (52.54, 48.30)
    for k in t:                                                                      # a cap helps: N = 6 costs far more than N*
        lvl = k[1]
        capped = _cost_bits(6, t[k], al[k])
        best = 1 + (t[k] + al[k]) / 2
        assert capped > best + 20, (k, capped, best)
        assert abs(capped - (al[k] - math.log2(6))) < 1e-6                           # the cost is 1/(6 alpha): loses log2 6 bits
        assert abs(_cost_bits(2 ** 10, t[k], al[k]) - (al[k] - 10)) < 1e-3          # for N far below N*: log2 N bits lost


@check("scripts.a6_14_six")
def _a6_14():
    assert round(math.log2(6), 3) == 2.585 and round(math.log2(6), 1) == 2.6
    assert 77.41 < 80 - math.log2(6) < 77.42                                         # 2^80 / 6
    assert round(1 / math.exp(-6)) == 403 and 399 < 1 / math.exp(-6) < 410          # 1 search in about 400 finds none
    t, al = _tries_bits(), _alphas()
    for k in t:                                                                      # room = 6 x expected tries: 6 passes on average
        assert abs(6 * 2.0 ** t[k] * 2.0 ** -t[k] - 6) < 1e-12
    # at N = 6 the searcher's own tries are negligible next to 1/(6 alpha)
    assert all(6 * 2.0 ** t[k] < 2.0 ** (al[k] - math.log2(6) - 40) for k in t)


@check("scripts.remark3_bits")
def _remark3():
    """Paper Remark 3 (tex:449-453): the predictable-nonce attack beats (Q+1) alpha by ~7.9 and 3.9 bits at 80, 88."""
    n, line = _tex_line("On our 113-commitment multi-position pin lock")
    assert "(by about $15.9$, $11.9$, $7.9$, and $3.9$ bits, respectively)" in line and "$0.91\\times$" in line
    assert "h=8,\\mu=1" in line.replace(" ", "")
    T = _qsb2()["T"]
    h, base = 8, (1 - math.exp(-1))
    per_h = 4 / (3 * math.sqrt(3))
    # algebra: Pr[win]/(Q alpha) with Q = 2 (4/3)^(-h/2) alpha^(-1/2) and Pr[win] = (1-1/e) theta (2/3)^h
    theta, alpha = 2.0 ** -27.46, 2.0 ** -80
    Q = 2 * (4 / 3) ** (-h / 2) * alpha ** -0.5
    assert abs(base * theta * (2 / 3) ** h / (Q * alpha) / (base * theta / (2 * alpha ** 0.5) * per_h ** h) - 1) < 1e-9
    gain = lambda lvl, a: math.log2(base * 2.0 ** -math.log2(_tries(lvl)) / (2 * a ** 0.5) * per_h ** h)

    def _tries(lvl):
        limits = (({64: 58, 72: 57, 80: 56, 88: 55, 96: 54}[lvl]),) + (59,) * 7
        return T.TagLock.generate(limits, 113, "AllBlCllllf", "422", 1).owner_tries()

    got = {lvl: gain(lvl, 2.0 ** -lvl) for lvl in (64, 72, 80, 88, 96)}
    assert [round(got[l], 1) for l in (64, 72, 80, 88)] == [15.9, 11.9, 7.9, 3.9]
    assert [round(got[l], 2) for l in (80, 88)] == [7.86, 3.86]
    assert round(2.0 ** got[96], 2) == 0.91 and got[96] < 0                          # just below the bound at 96
    al = _alphas()                                                                   # with Lean's alpha instead of the name
    assert [round(gain(l, 2.0 ** -al[("tags", l)]), 2) for l in (80, 88)] == [7.86, 3.86]


# ------------------------------------------------------------------ the nonce terms
@check("scripts.nonce_terms")
def _nonce():
    Qc = T = 2 ** 64
    assert 256 ** 32 == 2 ** 256 and (T * (T - 1)) % 2 == 0
    term = Fraction(Qc * T + T * (T - 1) // 2, 2 ** 256)
    lg = lambda x: math.log2(x.numerator) - math.log2(x.denominator)
    assert round(lg(term), 1) == -127.4 and round(lg(term), 3) == -127.415
    key = term + Fraction(1, 2 ** 177) + Fraction(2 * Qc * T, 2 ** 256)
    assert round(lg(key), 2) == -126.19
    # the forms are those of the Lean statements
    assert "((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R" in _text(LEAN / "Script/Main.lean")
    fav = _text(LEAN / "Compose/FavillaAlpha.lean")
    assert "((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R)" in fav and "(hT : T ≤ 2 ^ 64)" in fav


# ------------------------------------------------------------------ code facts (pqv.c / pqv.h)
def _src(root, name):
    return _text(root / "g0" / "src" / name)


def _sha(root, name):
    return hashlib.sha256((root / "g0" / "src" / name).read_bytes()).hexdigest()


def _defs(header):
    """{NAME: int} of the #define PQV_* of a header whose body is a plain number or a shift."""
    out = {}
    for name, body in re.findall(r"#define (PQV_\w+)\s+(\(?[0-9xXa-fA-Fu ()<]+\)?)\s*(?:/\*.*)?$", header, re.M):
        try:
            out[name] = eval(body.replace("u", ""), {})
        except Exception:                                   # noqa: BLE001 - macros with arguments etc. are skipped
            pass
    return out


def _c_cond(expr, **env):
    py = expr.replace("&&", " and ").replace("||", " or ").replace("r->", "")
    py = re.sub(r"!(?!=)", " not ", py)
    py = re.sub(r"\b(0x[0-9a-fA-F]+)u\b", r"\1", py).replace("1u <<", "1 <<")
    py = re.sub(r"\bPQV_\w+", lambda mm: str(env["K"][mm.group(0)]), py)
    return eval(py, {}, env)


def _line_of(src, fragment, expect_line=None):
    hits = [i + 1 for i, l in enumerate(src.splitlines()) if fragment in l]
    assert len(hits) == 1, "%r found on lines %s" % (fragment, hits)
    if expect_line is not None:
        assert hits[0] == expect_line, "%r is on line %d, not %d" % (fragment, hits[0], expect_line)
    return hits[0]


def _spk_forms(src):
    """The `if (COND) return 1;` lines of standard_spk, as C conditions."""
    body = re.search(r"static int standard_spk\(.*?\n\}", src, re.S).group(0)
    return re.findall(r"if \((.*)\) return 1;", body), body


def _standard(src, spk):
    return any(_c_cond(c, s=spk, n=len(spk)) for c in _spk_forms(src)[0])


@check("scripts.pqv_main_is_29e1a6f")
def _pqv_pin():
    assert _sha(KEY_MAIN, "pqv.c") == PQV_C_SHA256
    assert _sha(KEY_V1, "pqv.c") == PQV_C_V1_SHA256
    git = lambda *a: subprocess.run(["git", "-C", str(KEY_MAIN)] + list(a), capture_output=True, text=True, check=True).stdout.strip()
    assert git("rev-parse", "HEAD").startswith("991c95c")
    for f in ("pqv.c", "pqv.h"):                             # main has the same pqv.c and pqv.h as 29e1a6f
        assert git("rev-parse", "29e1a6f:g0/src/" + f) == git("rev-parse", "991c95c:g0/src/" + f)
    assert git("rev-parse", "09174b0:g0/src/pqv.c") != git("rev-parse", "991c95c:g0/src/pqv.c")


@check("scripts.a3_10_two_outputs")
def _a3_10():
    for root, line in ((KEY_MAIN, 525), (KEY_V1, 376)):                              # 29e1a6f/main, and 09174b0
        src = _src(root, "pqv.c")
        _line_of(src, "if (r->n_out < 1 || r->n_out > 2) return PQV_E_OUTPUTS;", line)
        assert _c_cond("r->n_out < 1 || r->n_out > 2", n_out=3) and not _c_cond("r->n_out < 1 || r->n_out > 2", n_out=2)
        assert _c_cond("r->n_out < 1 || r->n_out > 2", n_out=0) and not _c_cond("r->n_out < 1 || r->n_out > 2", n_out=1)
    assert "PQV_E_OUTPUTS = -3" in _src(KEY_MAIN, "pqv.h")


@check("scripts.a3_11_standard_forms")
def _a3_11():
    nonce = bytes([0x6A, 0x20]) + bytes(32)                                          # OP_RETURN <32 bytes>
    for root, (a, b), len_line, std_line in ((KEY_MAIN, (506, 512), 528, 530), (KEY_V1, (357, 363), 379, 381)):
        src = _src(root, "pqv.c")
        forms, body = _spk_forms(src)
        assert len(forms) == 4 and "0x6a" not in body.lower(), body
        assert _line_of(src, "static int standard_spk") == a and src.splitlines()[b - 1].strip() == "}"
        assert sorted(int(re.match(r"n == (\d+)", c).group(1)) for c in forms) == [22, 23, 25, 34]
        pos = [bytes([0, 0x14]) + bytes(20), bytes([0, 0x20]) + bytes(32), bytes([0x51, 0x20]) + bytes(32),
               bytes([0x76, 0xA9, 0x14]) + bytes(20) + bytes([0x88, 0xAC]), bytes([0xA9, 0x14]) + bytes(20) + bytes([0x87])]
        assert all(_standard(src, s) for s in pos)                                   # the rule runs: P2WPKH, P2WSH, P2TR, P2PKH, P2SH
        assert len(nonce) == 34 and not _standard(src, nonce)                        # ... and refuses 6a20 + 32 bytes
        _line_of(src, "if (r->spk_len[o] > 34) return PQV_E_OUTPUTS;", len_line)
        _line_of(src, "if (!standard_spk(r->spk[o], r->spk_len[o])) return PQV_E_OUTPUTS;", std_line)


@check("scripts.a3_12_value_zero")
def _a3_12():
    cond = "r->value[o] > r->amount - sum || r->value[o] == 0"
    tex_line = _tex_line("The nonce and the retry loop of Construction")[1]
    assert "zero-value \\op{OP\\_RETURN} output" in tex_line                            # the paper's nonce output has value 0
    for root, line in ((KEY_MAIN, 544), (KEY_V1, 394)):
        src = _src(root, "pqv.c")
        _line_of(src, "if (r->value[o] > r->amount - sum || r->value[o] == 0) return PQV_E_OUTPUTS;", line)
        env = dict(amount=100_000, sum=0, K={})
        assert _c_cond(cond.replace("value[o]", "value"), value=0, **env)           # value 0 is refused ...
        assert not _c_cond(cond.replace("value[o]", "value"), value=1, **env)        # ... and 1 sat is not


@check("scripts.a3_6_seq_locktime_range")
def _a3_6():
    for root, line in ((KEY_MAIN, 542), (KEY_V1, 392)):
        src = _src(root, "pqv.c")
        K = _defs(_src(root, "pqv.h"))
        assert K["PQV_SEQ_NO_RELATIVE"] == 0x80000000 and K["PQV_LT_START"] == 500_000_000 and K["PQV_LT_COUNT"] == 1 << 29
        _line_of(src, "return PQV_E_TIMELOCK;", line)
        cond = re.search(r"if \((.*)\) return PQV_E_TIMELOCK;", src).group(1)
        refused = lambda seq, lt: _c_cond(cond, seq=seq, locktime=lt, K=K)
        ok = [(0x80000000, 500_000_000), (0x80000001, 500_000_000), (0x80000000, 500_000_001), (0xFFFFFFFF, 500_000_000 + (1 << 29) - 1)]
        assert not any(refused(*c) for c in ok)                                      # several different values all pass
        assert len({c for c in ok}) == 4
        assert refused(0, 500_000_000) and refused(0x80000000, 499_999_999) and refused(0x80000000, 500_000_000 + (1 << 29))
    # the KEY enforces a range of 2^29 locktimes and 2^31 sequences, not one value
    assert K["PQV_LT_COUNT"] == 2 ** 29 and 2 ** 32 - K["PQV_SEQ_NO_RELATIVE"] == 2 ** 31


@check("scripts.a6_12_room_not_in_key")
def _a6_12():
    K = _defs(_src(KEY_MAIN, "pqv.h"))
    src = _src(KEY_MAIN, "pqv.c")
    cond = re.search(r"if \((.*)\) return PQV_E_TIMELOCK;", src).group(1)
    tags_tries = _tries_bits()
    # the nonce of the room (the vault page, DOC:321-327): k -> sequence 0x80000000 | (1 + k // 2^29), locktime 500e6 + k % 2^29
    nonce = lambda k: (0x80000000 | (1 + k // 2 ** 29), 500_000_000 + k % 2 ** 29)
    for (lock, lvl), bits in tags_tries.items():
        room = 6 * 2.0 ** bits                               # nonces k below 6 times the expected tries
        for k in (int(room) + 1, 10 * int(room), 2 ** 40, 2 ** 45):                  # outside the room
            seq, lt = nonce(k)
            assert not _c_cond(cond, seq=seq, locktime=lt, K=K), "the KEY refuses out-of-room k=%d" % k
        assert room < 2 ** 44 < K["PQV_LT_COUNT"] * 2 ** 31                          # the KEY accepts 2^60 nonces, the room is under 2^43
    # the sequence and locktime fields are read only by this check and by the digest code: no room test in pqv.c
    uses = [i + 1 for i, l in enumerate(src.splitlines()) if re.search(r"->(seq|locktime)\b|r\.seq", l)]
    assert uses == [523, 542, 566, 568, 575, 577, 599], uses
    assert "room" not in src.lower().replace("headroom", "")


@check("scripts.pqv_constants_v1_v2")
def _pqv_consts():
    K = _defs(_src(KEY_MAIN, "pqv.h"))
    m = _qsb2()
    T, P = m["T"], m["P"]
    # V2 (tags): 113 commitments, 8 positions, 3 groups (schedule AllBlCllllf, joins 422), cap 1, level bit 0x80
    limits, n, sched, joins, cap = T.LEVELS[80]
    assert (K["PQV_N_TAGS"], K["PQV_H_TAGS"], K["PQV_G"], K["PQV_CAP_TAGS"], K["PQV_TAGS"]) == (113, 8, 3, 1, 0x80)
    assert (n, len(limits), sum(c in "ABCD" for c in sched), cap) == (113, 8, 3, 1)
    assert K["PQV_N_MAX"] == 113 == max(K["PQV_N_TAGS"], K["PQV_N_PINS"]) and K["PQV_H_MAX"] == 9
    src = _src(KEY_MAIN, "pqv.c")
    assert re.search(r'TAG_SCHED\[\] = "(\w+)"', src).group(1) == sched == T.LEVELS[88][2] == "AllBlCllllf"
    tm = [int(x) for x in re.search(r"TAG_M\[PQV_G\] = \{ ([\d, ]+) \}", src).group(1).split(",")]
    assert tm == [2 if c == "2" else 3 for c in joins] == [3, 2, 2] and int(re.search(r"#define TAG_EV (\d+)", src).group(1)) == len(sched)
    assert "if (!tag_run(&P, r.ent, r.tg, idx)) return PQV_E_PINS;" in src and "left < 1 || left > PQV_CAP_TAGS" in src
    # V1 (pins): 79 commitments, 9 positions, 4 pinned, at most (9 - 4)! = 120 arrangements
    pl, pn, pk = P.LEVELS[80]
    assert (K["PQV_N_PINS"], K["PQV_H_PINS"], K["PQV_K"], K["PQV_CUTOFF"]) == (79, 9, 4, 120 == math.factorial(9 - 4) and 120)
    assert (pn, len(pl), pk) == (79, 9, 4)
    # pqv_layout: position 0 at 58 / 57 / 56 / 55 for levels 64 / 72 / 80 / 88, then 59, in both locks
    lay = dict(map(int, c) for c in re.findall(r"case (\d+): first = (\d+);", src))
    assert lay == {64: 58, 72: 57, 80: 56, 88: 55} == {b: T.LEVELS[b][0][0] for b in (64, 72, 80, 88)} == {b: P.LEVELS[b][0][0] for b in (64, 72, 80, 88)}
    assert all(T.LEVELS[b][0][1:] == (59,) * 7 for b in lay) and all(P.LEVELS[b][0][1:] == (59,) * 8 for b in (80, 88, 72, 64))
    # 09174b0 is the lock with pins only: V1 constants, no tags, as the Lean KEY model (Fin 79, 9 positions, mu = 120)
    K1 = _defs(_src(KEY_V1, "pqv.h"))
    assert (K1["PQV_N"], K1["PQV_H"], K1["PQV_K"], K1["PQV_CUTOFF"]) == (79, 9, 4, 120)
    assert "PQV_TAGS" not in _src(KEY_V1, "pqv.h") and "tag_run" not in _src(KEY_V1, "pqv.c")
    assert "PQV_CUTOFF 120" in _src(KEY_V1, "pqv.h").splitlines()[29]                 # Lean's docstring cites pqv.h line 30
    lean = _text(LEAN / "Compose/FavillaAlpha.lean")
    assert "`pqv.c` of favilla-key `09174b0`" in lean and "segwitAlpha 120 _root_.PQSB.segwitD80" in lean
    assert "Fin 79" in lean and "(by norm_num) (by norm_num) 120 _root_.PQSB.segwitD88 ord gate" in lean
    assert "commit 09174b0" in _text(LEAN / "PQSB/FavillaKeyCmp.lean")


@check("scripts.a4_3_layout_vs_lean")
def _a4_3():
    """The schedule and joins of the V2 lock: Lean's L422, the builder's LEVELS and pqv.c's TAG_SCHED/TAG_M agree."""
    T = _qsb2()["T"]
    src = _text(LEAN / "PQSB/TagsBasic.lean")
    m = re.search(r"def L422 : TagLayout :=\s*⟨\[(.*?)\], \[([\d, ]+)\]⟩", src, re.S)
    ev = [e.strip() for e in m.group(1).split(",")]
    letter = lambda e: chr(65 + int(e.split()[1])) if e.startswith(".tag") else {".look": "l", ".free": "f"}[e]
    lean_sched = "".join(letter(e) for e in ev)
    lean_joins = "".join(x.strip() for x in m.group(2).split(","))
    assert (lean_sched, lean_joins) == ("AllBlCllllf", "422")
    for b in (64, 72, 80, 88):
        assert T.LEVELS[b][2:4] == (lean_sched, lean_joins) and T.LEVELS[b][1] == 113
    assert "theorem L422_h : L422.h = 8" in src and "theorem L422_c : L422.c = 3" in src
    pq = _src(KEY_MAIN, "pqv.c")
    assert re.search(r'TAG_SCHED\[\] = "(\w+)"', pq).group(1) == lean_sched
    assert [int(c) for c in lean_joins] == [{3: 4, 2: 2}[int(x)] for x in re.search(r"TAG_M\[PQV_G\] = \{ ([\d, ]+) \}", pq).group(1).split(",")]
    ev_b, _, h = T.events(lean_sched, lean_joins)
    assert h == 8 and len(ev_b) == 11


@check("scripts.a4_4_lengths")
def _a4_4():
    """Lengths 56 (level 80) and 55 (level 88), then 59: Lean tagsD8, the builder and pqv_layout."""
    T = _qsb2()["T"]
    tn = _text(LEAN / "Compose/TagsNum.lean")
    assert "def tagsD8 (D1 : ℕ) : Fin 8 → ℕ := ![D1, 59, 59, 59, 59, 59, 59, 59]" in tn
    al = _alphas()                                           # the Lean level statements use tagsD8 56 and tagsD8 55
    assert al[("tags", 80)] and al[("tags", 88)]
    for b, D1 in ((80, 56), (88, 55)):
        assert T.LEVELS[b][0] == (D1,) + (59,) * 7
        assert "segwitAlpha 1 (tagsD8 %d) ≤ (2 : ℝ≥0∞) ^ (-(%d / 1000 : ℝ))" % (D1, round(al[("tags", b)] * 1000)) in tn
    pq = _src(KEY_MAIN, "pqv.c")
    lay = dict(map(int, c) for c in re.findall(r"case (\d+): first = (\d+);", pq))
    assert lay[80] == 56 and lay[88] == 55
    assert "for (int i = 1; i < h; i++) D[i] = 59;" in pq and "(level & PQV_TAGS) ? PQV_H_TAGS : PQV_H_PINS" in pq


@check("scripts.a4_5_cap")
def _a4_5():
    T = _qsb2()["T"]
    K = _defs(_src(KEY_MAIN, "pqv.h"))
    pq = _src(KEY_MAIN, "pqv.c")
    assert K["PQV_CAP_TAGS"] == 1 == T.LEVELS[80][4] == T.LEVELS[88][4]
    _alphas()                                                # Lean's tags alpha at 80 and 88 are stated for segwitAlpha 1 (cap mu = 1)
    _line_of(pq, "if (left < 1 || left > PQV_CAP_TAGS) return PQV_E_PINS;", 626)
    left_ok = lambda left: not (left < 1 or left > K["PQV_CAP_TAGS"])
    assert left_ok(1) and not left_ok(2) and not left_ok(0)                         # one arrangement is accepted, two are refused
    assert "tag_arrangements(&P, r.ent, r.tg, PQV_CAP_TAGS)" in pq
    assert "(levels 64 to 88)" in _src(KEY_MAIN, "pqv.h")


# ------------------------------------------------------------------ A4.11: solve_tags against the lock's rule
@check("scripts.a4_11_solve_tags")
def _a4_11():
    """Random orders of the openings: every tag set solve_tags returns passes the lock's script (qsb2 model of Script,
    tag checks and lookups of script_of(gates=False)) and the pick model `run`; perturbed tag sets are refused."""
    m = _qsb2()
    T, pr, ecc, model, sc, txm = m["T"], m["pr"], m["ecc"], m["model"], m["sc"], m["tx"]
    rng = random.Random(411)
    tx = txm.Tx(2, 0)
    tx.inputs.append(txm.Input("aa" * 32, 0, 0xFFFFFFFD))
    tx.outputs.append((99_000, b"\x00\x14" + bytes(20)))
    accepted = judged = refused = 0
    for sched, sizes, n, want, count_arr in (("AllBlCllllf", "422", 113, 8, True), ("AlBllCllllf", "224", 113, 8, True),
                                             ("AllBlClllllf", "424", 82, 4, False)):
        ev, cp, h = T.events(sched, sizes)
        groups = sorted(cp)
        openings = [ecc.der(pr.r, rng.randrange(1 << 250, 1 << 254)) for _ in range(n)]
        coms = [sc.hash160(o) for o in openings]
        tag_of = [hashlib.sha256(o).digest() for o in openings]
        script = T.script_of(coms, bytes(33), (59,) * h, sched, sizes, gates=False)

        def witness(order, aim):
            p = T.run(n, sched, sizes, order, dict(zip(groups, aim)))
            if p is None:
                return None
            w, ok = p
            return [tag_of[t] for t in aim] + [x for i in reversed(range(h)) for x in (openings[order[i]], sc.encode_num(w[i]))], w, ok

        def script_accepts(wit):
            return model.run(script, wit, tx, 0, 100_000, legacy=False)[0]

        got_cases = 0
        while got_cases < want:
            entries = tuple(rng.sample(range(n), h))
            got = T.solve_tags(n, sched, sizes, entries)
            if not got:
                continue
            got_cases += 1
            tags, w = got
            aim = [tags[g] for g in groups]
            wit, w2, ok = witness(entries, aim)
            assert ok and w2 == w, "the pick model refuses the tags solve_tags returned"
            assert script_accepts(wit), "the script refuses the tags solve_tags returned"
            assert len(set(aim)) == len(aim) and not set(aim) & set(entries)
            if count_arr:
                assert T.arrangements(n, sched, sizes, list(entries), aim) >= 1             # the spend is one of its own arrangements
            accepted += 1
            others = [t for t in range(n) if t not in entries and t not in aim]
            wrong = [aim[:g] + [t2] + aim[g + 1:] for g in range(len(groups)) for t2 in rng.sample(others, 3)]
            judged_here = 0
            for aim2 in wrong:
                r = witness(entries, aim2)
                if r is None:
                    continue                                                                    # an entry gone from the pool: no witness
                assert bool(r[2]) == script_accepts(r[0]), "script and model disagree"
                judged += 1
                refused += not r[2]
                judged_here += 1
            assert judged_here > 0
            bad = list(wit)
            bad[0] = hashlib.sha256(b"not a tag").digest()
            assert not script_accepts(bad)
            for g in range(len(groups)):                                                        # a tag that is an opening the spend needs
                r = witness(entries, aim[:g] + [entries[0]] + aim[g + 1:])
                assert r is None or not script_accepts(r[0])
    assert accepted == 8 + 8 + 4
    assert judged >= 100 and refused / judged > 0.9, (refused, judged)
