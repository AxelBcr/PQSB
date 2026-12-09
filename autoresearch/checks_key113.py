"""Checks of the key113 worker: the Favilla KEY at rest for 113 commitments (the lock with tags, V2).

`check` is injected by josh_checks.py. Everything is computed from first principles (Python integers
and fractions) or read from the sources: the Lean files of this repository, and `pqv.c` of the
favilla-key clones at 09174b0 (V1, pins, `PQSB/favilla-key`) and 991c95c (V2, tags,
`PQSB/favilla-key-main`), read only.
"""
import math
import random
import re
import subprocess
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PQSB_DIR = Path(__file__).resolve().parents[3]
LEAN = ROOT / "Paper" / "introspection-lean" / "Introspection"
PQV_V1 = PQSB_DIR / "favilla-key" / "g0" / "src" / "pqv.c"
PQV_V2 = PQSB_DIR / "favilla-key-main" / "g0" / "src" / "pqv.c"
PQV_H2 = PQSB_DIR / "favilla-key-main" / "g0" / "src" / "pqv.h"


def _read(path):
    return Path(path).read_text(encoding="utf-8")


def _at_commit(pqv_c, prefix):
    """Read pqv.c only if its clone is at the commit the claims name."""
    head = subprocess.run(["git", "-C", str(pqv_c.parents[2]), "rev-parse", "HEAD"], capture_output=True,
                          text=True, check=True).stdout.strip()
    assert head.startswith(prefix), "%s is at %s, the claims name %s" % (pqv_c.parents[2].name, head[:7], prefix)
    return _read(pqv_c)


def _function(src, header):
    i = src.index(header)
    depth, j = 0, src.index("{", i)
    for k in range(j, len(src)):
        depth += {"{": 1, "}": -1}.get(src[k], 0)
        if depth == 0:
            return src[i:k + 1]
    raise AssertionError("unbalanced braces after " + header)


def _define(header_src, name):
    m = re.search(r"#define\s+" + name + r"\s+(\d+)", header_src)
    assert m, "no #define " + name
    return int(m.group(1))


def _curve_order():
    """The secp256k1 order, read from Sampling.lean and from the bytes of NN in pqv.c, which must agree."""
    lean = int(re.search(r"def curveOrder : ℕ := (0x[0-9A-Fa-f]+)", _read(LEAN / "PQSB" / "Sampling.lean")).group(1), 16)
    nn = re.search(r"NN\[32\] = \{(.*?)\};", _at_commit(PQV_V2, "991c95c"), re.S).group(1)
    c = int.from_bytes(bytes(int(x, 16) for x in re.findall(r"0x([0-9A-Fa-f]{2})", nn)), "big")
    assert len(re.findall(r"0x([0-9A-Fa-f]{2})", nn)) == 32 and lean == c, "curve order of Sampling.lean and pqv.c differ"
    return c


def _loosest_L():
    """L of the cells: bounds(59) in pqv_derive, with the formulas of bounds() checked in the text."""
    src = _at_commit(PQV_V2, "991c95c")
    assert "int b = D - 28;" in src and "u_set_pow2(L, 8 * b - 1); u_sub(L, L, one);" in src
    assert "bounds(59, a, Lm);" in _function(src, "int pqv_derive(")
    return 2 ** (8 * (59 - 28) - 1) - 1


def _cells(n_scalars):
    n, L = _curve_order(), _loosest_L()
    lo, hi = L + 1, (n - 1) // 2 - L
    width = (hi - lo + 1) // n_scalars
    return L, width - 2 * L - 1


def _lean_literal(path, theorem):
    m = re.search(r"theorem " + theorem + r" :\s*freeWidth \(2 \^ 247 - 1\) \d+ =\s*(\d+) :=", _read(LEAN / path))
    assert m, "no literal for " + theorem
    return int(m.group(1))


def _theorem_text(path, name):
    src = _read(LEAN / path)
    i = src.index("theorem " + name + " ")
    return src[i:src.index(":= by", i)]


def _lean_rho_bound(path, name):
    m = re.search(r"≤ (\d+) / (\d+)\s*$", _theorem_text(path, name).strip())
    assert m, "no rho bound in " + name
    return Fraction(int(m.group(1)), int(m.group(2)))


def _lean_error_exponent(path, name):
    m = re.search(r"≤\s*\(2 \^ (\d+)\)⁻¹\s*$", _theorem_text(path, name).strip())
    assert m, "no 2^-k bound in " + name
    return int(m.group(1))


@check("key113.cells")
def _cells_113():
    for n_scalars, lean_file, name in ((79, "PQSB/FavillaKey.lean", "freeWidth_key"),
                                       (113, "Compose/TagsNum.lean", "freeWidth_tags_113")):
        L, spread = _cells(n_scalars)
        assert L == 2 ** 247 - 1
        assert spread == _lean_literal(lean_file, name), "freeWidth literal of %s is not the C value" % name
        assert spread >= 2 ** 200 and spread.bit_length() > 200, "pqv_derive refuses sbits <= 200"
    assert _cells(79)[1].bit_length() == 248 and _cells(113)[1].bit_length() == 245


@check("key113.sampler")
def _sampler_113():
    n = _curve_order()
    rho = {}
    for n_scalars in (79, 113):
        _, spread = _cells(n_scalars)
        k = spread.bit_length()
        rho[n_scalars] = Fraction(2 ** k - spread, 2 ** k)
    lean_rho79 = _lean_rho_bound("PQSB/FavillaKey.lean", "key_rho")
    lean_rho113 = _lean_rho_bound("Josh/Key113.lean", "key_rho_113")
    assert Fraction(39, 100) < rho[79] <= lean_rho79, "rho at 79 (Lean: key_rho)"
    assert Fraction(88, 10000) < rho[113] <= lean_rho113, "rho at 113 (Lean: key_rho_113)"
    ckey_fail = Fraction(2 ** 256 - (n - 1), 2 ** 256)           # a uniform 32-byte string is no secret key
    assert ckey_fail <= Fraction(1, 2 ** 127), "first try of the co-signature key (Lean: ckey_le)"
    assert -math.log2(ckey_fail) > 127.6
    # the refusal is `ctr > 64` after try ctr: tries 0 .. 65, so C + 1 = 66, for each scalar and for ckey
    src = _function(_at_commit(PQV_V2, "991c95c"), "int pqv_derive(")
    assert len(re.findall(r"if \(ctr > 64\) return PQV_E_INTERNAL;", src)) == 2
    tries = 66
    err79 = 79 * rho[79] ** tries + Fraction(1, 2 ** 127) + Fraction(1, 2 ** 147)
    err113 = 113 * rho[113] ** tries + Fraction(1, 2 ** 127) + Fraction(1, 2 ** 147)
    k79 = _lean_error_exponent("PQSB/FavillaKey.lean", "key_num")
    k113 = _lean_error_exponent("Josh/Key113.lean", "key_num_113")
    assert (k79, k113) == (82, 126)
    assert err79 <= Fraction(1, 2 ** k79), "Lean key_num"
    assert err113 <= Fraction(1, 2 ** k113), "Lean key_num_113"
    assert err113 > Fraction(1, 2 ** (k113 + 1)), "2^-126 is tight to a factor of 2 (2^-127 is the co-signature key)"
    # at 113 the scalars cost nothing: the error is the co-signature key and the 2^-147 term
    assert 113 * rho[113] ** tries < Fraction(1, 2 ** 430)
    assert err113 > Fraction(1, 2 ** 127)


def _num(E, queries_factor, eps=Fraction(1, 2 ** 190)):
    """favC0 E q + favC1 E q * eps as (coefficient of Q, constant) for q = queries_factor * Q (+ constant),
    with segwitLen = 2 (PQSB/FavillaKeyBasic.lean favC0, favC1), as exact fractions."""
    a = queries_factor                                           # q = a * Q
    two96, two256 = 2 ** 96, 2 ** 256
    s_w = E * (1 + two96)                                        # sum (len - 1 + 2^96 min(len, 1))
    s_a, s_l = E, 2 * E                                          # sum (len - 1), sum len
    ch2 = E * (E - 1) // 2
    # favC0 = q s_w / 2^256 + (q + 2) 2*2^96 / 2^256 + (q + 1) s_a / 2^256 + s_a s_l / 2^256
    # favC1 = (q + 1) E + C(E, 2)
    coef = Fraction(a * s_w + a * 2 * two96 + a * s_a, two256) + a * E * eps
    const = Fraction(2 * 2 * two96 + s_a + s_a * s_l, two256) + (E + ch2) * eps
    return coef, const


def _holds(E, queries_factor):
    coef, const = _num(E, queries_factor)
    c = Fraction(1, 2 ** 152)
    return coef <= c and const <= c                              # a Q + b <= (Q + 1) c for every Q >= 0


def _coincide(E):
    return (Fraction(E * (E - 1) // 2, 2 ** 190) + Fraction(E * 2 * E, 2 ** 256) +
            Fraction(E * (E - 1) // 2 * 2 ** 96, 2 ** 256))


@check("key113.numerics")
def _numerics_113():
    # (Q + 1) 2^-152 bounds the leak game for Q queries (32-byte model) up to E = 253 and for 2Q queries (64-byte
    # model, both halves) up to E = 125; 2^-147 bounds two equal commitments up to E = 128
    for E in (79, 110, 113, 126):
        assert _holds(E, 1), "favilla_num at E = %d" % E
    assert _holds(125, 2) and _holds(113, 2), "favilla_num64 at E = 113 and 125"
    assert not _holds(126, 2), "at E = 126 the 2Q-query bound exceeds (Q + 1) 2^-152: the 64-byte form stops at 125"
    assert max(E for E in range(1, 400) if _holds(E, 1)) == 253
    assert max(E for E in range(1, 400) if _holds(E, 2)) == 125
    assert all(_coincide(E) <= Fraction(1, 2 ** 147) for E in (79, 110, 113, 126)) and \
        not _coincide(129) <= Fraction(1, 2 ** 147)
    # the average guessing probability of the blocks: E (2^-204 + 2 * 2^-200) <= 2^-190 for E <= 126 (and to 496)
    assert 126 * (Fraction(1, 2 ** 204) + 2 * Fraction(1, 2 ** 200)) <= Fraction(1, 2 ** 190)
    # with the comparison of each try (33 values) the average guessing probability is E 33 (2^-204 + 2 2^-200) <= 2^-187
    # exactly for E <= 120, and 113 is within it
    eps33 = Fraction(1, 2 ** 204) + 2 * Fraction(1, 2 ** 200)
    assert max(E for E in range(1, 400) if E * 33 * eps33 <= Fraction(1, 2 ** 187)) == 120
    for fname, bound in (("Josh/Key113.lean", 126), ("Josh/Key113x64.lean", 125)):
        src = _read(LEAN / fname)
        m = re.search(r"theorem favilla_sums_%d \{E : ℕ\} \(hE : E ≤ %d\) :.*?E\.choose 2 ≤ (\d+) ∧ E \* \(E - 1\) / 2 ≤ (\d+)"
                      % (bound, bound), src, re.S)
        assert m and int(m.group(1)) == int(m.group(2)) == math.comb(bound, 2), "binomial literal in " + fname
    # the stated 2^-152 is rounded: the exact coefficients of Q at 113 are below it
    assert -math.log2(_num(113, 1)[0]) > 153 and -math.log2(_num(113, 2)[0]) > 152


@check("key113.several_vaults")
def _several_vaults():
    # V vaults of 113 commitments share one derivation: N = 113 V entries in 113 cells, and the leak game costs at most
    # V (Q + 1) 2^-152 with the average guessing probability N (2^-204 + 2 2^-200) (Lean: favilla_multi_num_126, which
    # takes N <= 126 V, V <= 2^12); two equal commitments cost at most V^2 2^-147; a refused vault costs V 2^-126
    eps204 = Fraction(1, 2 ** 204) + 2 * Fraction(1, 2 ** 200)
    c = Fraction(1, 2 ** 152)
    for V in (1, 2, 100, 2 ** 12):
        N = 126 * V
        coef, const = _num(N, 1, N * eps204)
        assert coef <= V * c and const <= V * c, "leak terms at N = 126 V, V = %d" % V
        assert _coincide(N) <= Fraction(V * V, 2 ** 147), "equal commitments at N = 126 V, V = %d" % V
    _, spread = _cells(113)
    k = spread.bit_length()
    rho = Fraction(2 ** k - spread, 2 ** k)
    for V in (1, 2, 100, 2 ** 12):
        assert V * Fraction(1, 2 ** 127) + 113 * V * rho ** 66 + Fraction(V * V, 2 ** 147) <= V * Fraction(1, 2 ** 126)


@check("key113.pqv_derive_same")
def _derive_same():
    # V2 (991c95c) is V1 (09174b0) with N_ = L->n for PQV_N: the model of FavillaKey.lean with N = E = 113
    v1 = _function(_at_commit(PQV_V1, "09174b0"), "int pqv_derive(")
    v2 = _function(_at_commit(PQV_V2, "991c95c"), "int pqv_derive(")
    h2 = _read(PQV_H2)
    assert _define(h2, "PQV_N_TAGS") == 113 and _define(h2, "PQV_N_PINS") == 79 and _define(h2, "PQV_N_MAX") == 113
    assert _define(h2, "PQV_P") == 204
    norm1 = v1.replace("PQV_N", "N_")
    for old, new in (("if (!pqv_layout(level, L->D)) return PQV_E_ARG;\n    L->level = level; L->index = index;",
                      "const int H = pqv_layout(level, L->D);\n    if (!H) return PQV_E_ARG;\n    L->level = level; "
                      "L->index = index; L->h = (uint8_t)H; L->n = (level & PQV_TAGS) ? PQV_N_TAGS : PQV_N_PINS;\n"
                      "    const int N_ = L->n;"),
                     ("u_div_small(width, t, N_);", "u_div_small(width, t, (uint32_t)N_);"),
                     ("uint8_t cells[N_];", "uint8_t cells[PQV_N_MAX];")):
        assert old in norm1, "expected V1 text missing: " + old[:40]
        norm1 = norm1.replace(old, new)
    assert norm1 == v2, "pqv_derive differs between V1 and V2 beyond PQV_N -> N_"
    for line in ("bounds(59, a, Lm);",
                 "u_sub(spread, width, Lm); u_sub(spread, spread, Lm); u_sub(spread, spread, one);",
                 "int sbits = u_bitlen(spread);",
                 "if (sbits <= 200) return PQV_E_INTERNAL;",
                 "int drop = 256 - sbits;",
                 "if (u_cmp(x, spread) < 0) break;",
                 "if (!memcmp(L->com[i], L->com[j], 20)) return PQV_E_INTERNAL;",
                 'draw(&g, "ckey", 0, ctr, L->key);',
                 "if (secp256k1_ec_seckey_verify(ctx, L->key)) break;"):
        assert line in v2, "V2 pqv_derive lacks: " + line


@check("key113.coarse_is_top_bits")
def _coarse():
    # the leak of the model (keyLeak, topBits) is s >> 204: pqv_coarse is the same in V1 and V2
    f1 = _function(_at_commit(PQV_V1, "09174b0"), "void pqv_coarse(")
    f2 = _function(_at_commit(PQV_V2, "991c95c"), "void pqv_coarse(")
    assert f1 == f2 and "out[i] = (uint8_t)(c << 4 | s[i] >> 4); c = s[i] & 0x0F;" in f2
    rng = random.Random(113)
    for _ in range(2000):
        s = rng.getrandbits(255).to_bytes(32, "big")
        c, out = 0, bytearray(7)
        for i in range(7):
            out[i] = ((c << 4) | (s[i] >> 4)) & 0xFF
            c = s[i] & 0x0F
        assert int.from_bytes(out, "big") == int.from_bytes(s, "big") >> 204


@check("key113.dry_run_reads_coarse_only")
def _dry_run():
    # before the openings, pqv_spend (V1 and V2) reads a scalar only through pqv_coarse: the answer of the KEY to
    # the phone is a function of s >> 204 and the request, which the model gives the adversary at rest
    for path, commit in ((PQV_V1, "09174b0"), (PQV_V2, "991c95c")):
        spend = _function(_at_commit(path, commit), "int pqv_spend(")
        pre = spend[:spend.index("if (!reveal) return PQV_OK;")]
        assert pre.count("L->s[") == 1 and "pqv_coarse(L->s[r.ent[i]], co)" in pre, path
        for secret_use in ("L->open", "L->key", "exact_test(", "ecdsa_sign", "L->com"):
            assert secret_use not in pre, "%s reads %s before the openings" % (path.name, secret_use)
    assert "tag_run(&P, r.ent, r.tg, idx)" in _function(_at_commit(PQV_V2, "991c95c"), "int pqv_spend(")


@check("key113.mask_is_mod")
def _mask():
    # the sampler's mask (drop = 256 - sbits bits cleared) is x mod 2^sbits, which keyTry reads: at 113 the KEY keeps
    # 245 bits (11 cleared: a zero byte and three bits), at 79 it keeps 248 (one zero byte)
    src = _function(_at_commit(PQV_V2, "991c95c"), "int pqv_derive(")
    for line in ("int drop = 256 - sbits;", "for (int b = 0; b < drop / 8; b++) x[b] = 0;",
                 "if (drop % 8) x[drop / 8] &= (uint8_t)(0xFF >> (drop % 8));"):
        assert line in src, line
    rng = random.Random(245)
    for n_scalars in (79, 113):
        sbits = _cells(n_scalars)[1].bit_length()
        for _ in range(500):
            x = bytearray(rng.getrandbits(256).to_bytes(32, "big"))
            want = int.from_bytes(x, "big") % 2 ** sbits
            drop = 256 - sbits
            for b in range(drop // 8):
                x[b] = 0
            if drop % 8:
                x[drop // 8] &= 0xFF >> (drop % 8)
            assert int.from_bytes(x, "big") == want
    assert (256 - _cells(113)[1].bit_length(), 256 - _cells(79)[1].bit_length()) == (11, 8)
