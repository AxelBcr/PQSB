#!/usr/bin/env python3
"""
bound.py: the bound of S11 as numbers, for secp256k1 and limits of 65 to 68 bytes.

The Lean theorems `gate_count`, `card_otherPairs_le` and `card_otherTypeTuples_le` bound, for one opening, the number
of digests for which some signature within the limit passes a gate:

    the intended signature          n * 4L                                    pairs (X, Y) out of n^2
    another, of the type of H       4 * sum over (r, s) in W, r != r0, of lam(r)^2 * wt(r)        out of n^2
    another, of another type        n^2 * 4 * sum over (r, s) in W of lam(r)^2                    out of n^4

W is the set of signatures of at most cap bytes, lam(r) the number of points with first number r, and wt(r) is n for
r = n - r0 and 1 otherwise. This script counts W exactly, by byte lengths, and puts in lam(r) <= 2 for r >= p - n and
lam(r) <= 4 below (`FirstCoord.lam_le_two`, `FirstCoord.lam_le_four`). Dividing by n^2 or n^4 gives a chance under
assumption A1. The division and the sum over the 255 other types are the Lean theorem `gate_chance`, and this script
evaluates its two sides. What is done here and not in Lean: counting W by byte lengths, putting in the bounds on lam,
and for two digests X the figure 1 - (1 - 4L/n)^2 for the intended signature. `gate_chance_two_digests` proves the
weaker pair: at least the chance with one digest, at most twice its upper bound.

    python3 bound.py
"""
from fractions import Fraction
from math import log2

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
TYPES = 256                               # type bytes a block accepts


def le(w):
    """How many v with 1 <= v < n encode in at most w bytes: v < 2^(8w - 1)."""
    return 0 if w < 1 else min(N - 1, 2 ** (8 * w - 1) - 1)


def eq(w):
    return le(w) - le(w - 1)


def below(bound, w):
    """How many v with 1 <= v < bound encode in exactly w bytes."""
    hi = min(bound - 1, 2 ** (8 * w - 1) - 1)
    lo = 2 ** (8 * w - 9) if w > 1 else 1
    return max(0, hi - lo + 1)


def lg(x):
    return log2(x.numerator) - log2(x.denominator) if x else float('-inf')


def parts(cap):
    """The limit L of a gate of `cap` bytes, the chance 4L / n of the construction's T, and the bounds on the others."""
    L = 2 ** (8 * (cap - 37) - 1) - 1
    room = cap - 7                                         # bytes for the two numbers
    w_all = sum(eq(lr) * le(room - lr) for lr in range(1, 34))
    w_low = sum(below(P - N, lr) * le(room - lr) for lr in range(1, 34))      # r < p - n: up to four points
    lam2 = 4 * (w_all - w_low) + 16 * w_low                # sum of lam(r)^2 over W, at most
    opposite = 4 * (N - 1) * le(room - 33)                 # the extra weight of r = n - r0: lam <= 2, wt = n
    intended = Fraction(4 * L, N)
    same = Fraction(4 * (lam2 + opposite), N * N)
    opp = Fraction(4 * 4 * N * le(room - 33), N * N)
    other = (TYPES - 1) * Fraction(4 * lam2, N * N)
    return L, intended, same, opp, other


def upper(cap):
    """The upper bound of gate_chance for one opening and one pair of digests."""
    _, intended, same, _, other = parts(cap)
    return intended + same + other


def main():
    assert le(33) == N - 1 and sum(eq(w) for w in range(1, 34)) == N - 1
    print(f'p - n = 2^{log2(P - N):.2f}; a first number of 30 bytes is at least 2^231, so it has one pair of points')
    print(f'n - r0 > 2^255 for a 30-byte r0, so it takes 33 bytes and is also at least p - n\n')
    print('cap  L          intended   others, same type   of which r = n - r0   others, other types   all others   others / intended')
    rows = []
    for cap in (65, 66, 67, 68):
        L, intended, same, opp, other = parts(cap)
        rows.append((cap, intended, same + other))
        print(f'{cap}   2^{log2(L + 1):.0f} - 1  2^{lg(intended):7.3f}  2^{lg(same):7.3f}           2^{lg(opp):7.3f}            '
              f'2^{lg(other):7.3f}            2^{lg(same + other):7.3f}    {float((same + other) / intended) * 100:.2f} %')
    print('\nThe chance that a transaction passes a gate with one opening, under A1:')
    print('cap  one digest X: at least, at most      two digests X: at least, at most')
    for cap, intended, others in rows:
        two_lo = 1 - (1 - intended) ** 2
        print(f'{cap}   2^{lg(intended):7.3f}  2^{lg(intended + others):7.3f}                '
              f'2^{lg(two_lo):7.3f}  2^{lg(two_lo + 2 * others):7.3f}')


if __name__ == '__main__':
    main()
