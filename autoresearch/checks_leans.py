"""Script assertions of the `leans` worker (loaded by josh_checks.py; `check` is injected).

The numbers behind Paper/introspection-lean/Introspection/Josh/LeakedScalar.lean, recomputed from
the definitions of Sampling.lean (curve order, lo, hi, width, freeWidth) and compared with the
literal that FavillaKey.lean states (`freeWidth_key`), not restated.
"""
import math
import pathlib
import re
from fractions import Fraction

_LEAN = pathlib.Path(__file__).resolve().parent.parent / "Paper" / "introspection-lean" / "Introspection" / "PQSB"


def _key_width():
    q = int(re.search(r"def curveOrder : \S+ := (0x[0-9A-Fa-f]+)", (_LEAN / "Sampling.lean").read_text(encoding="utf-8")).group(1), 16)
    big_l, cells = 2 ** 247 - 1, 79  # a 59-byte position, the KEY's 79 commitments (FavillaKey.lean freeWidth_key)
    lo, hi = big_l + 1, (q - 1) // 2 - big_l
    width = (hi - lo + 1) // cells
    return width - 2 * big_l - 1


@check("leans.leak_units")
def _leak_units():
    m = _key_width()
    lit = int(re.search(r"theorem freeWidth_key :\s*freeWidth \(2 \^ 247 - 1\) 79 =\s*(\d+)",
                        (_LEAN / "FavillaKey.lean").read_text(encoding="utf-8")).group(1))
    assert m == lit, "freeWidth of the KEY's cells differs from the literal of freeWidth_key"
    assert m >= 2 ** 200, "hm: the free width is at least 2^200"
    lg = lambda x: math.log2(x.numerator) - math.log2(x.denominator) if isinstance(x, Fraction) else math.log2(x)
    eps = Fraction(1, 2 ** 204) + 2 * Fraction(1, 2 ** 200)
    assert eps == 33 * Fraction(1, 2 ** 204), "leak_term_scalar"
    assert 124 * 33 <= 2 ** 12 < 125 * 33, "2^-192 holds exactly for E <= 124 (favilla_eps_le_192)"
    assert 79 * eps == 2607 * Fraction(1, 2 ** 204) and 79 * eps <= Fraction(1, 2 ** 192), "favilla_eps_79"
    assert round(lg(79 * eps), 2) == -192.65, lg(79 * eps)
    k = m // 2 ** 204 + 2
    true_term = 79 * Fraction(k, m)
    assert true_term <= 79 * (Fraction(1, 2 ** 204) + Fraction(1, 2 ** 246)), "leak_term_key79, first half"
    assert 79 * (Fraction(1, 2 ** 204) + Fraction(1, 2 ** 246)) <= Fraction(1, 2 ** 197), "leak_term_key79, second half"
    assert round(lg(true_term), 2) == -197.70, lg(true_term)
    # the same rule of thumb as the reply (exponent / 2), a RULE and not a theorem
    assert round(-lg(true_term) / 2, 2) == 98.85
    assert round(-lg(79 * eps) / 2, 1) == 96.3
    assert 192 / 2 == 96 and 190 / 2 == 95
