#!/usr/bin/env python3
"""
pool_bound.py: the owner at a pool of openings, when two families can pass together. Numbers for
gate-proof/lean/GateProof/PoolBound.lean.

1. The setup check. For two families with secret values k and k', the pairs of integers (i, j) with i k = j k'
   (mod n) are a lattice of determinant n, spanned by (k'/k, 1) and (n, 0). Lagrange's reduction finds the vector
   with the smallest larger coordinate. One less than that coordinate is the largest B for which no pair of size
   at most B is in the lattice but (0, 0): the hypothesis NoShort k k' B of card_commonPairs_le. The check is run on the secret values of the pool lock that
   gate_choice_research.py builds: nine families.
2. The bound of pool_owner_ge for that pool: nine families of 12, three pooled gates, choices of 2 and 2, 2 and 2,
   2 and 1, one pooled gate at 66 bytes and two at 67, for each place of the strict gate. Exact fractions.
   "the sum" is the number of ways times the product of the upper bounds of one way: what pool_owner_eq would
   give if no two families could pass together, which they can.

    python3 pool_bound.py              # about 1 min: the secret values are searched as gate_lock.py does
"""
import os
import sys
from fractions import Fraction
from math import comb, log2

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def no_short(k, k2):
    """The largest B for which no pair of integers (i, j) of size at most B, not both zero, has i k = j k2 (mod n).
    Lagrange's reduction gives a basis b1, b2 with |b1| <= |b2| and |b1 . b2| <= |b1|^2 / 2. A vector a b1 + c b2 with
    |a| or |c| at least 2 then has squared length at least 3 |b1|^2, so its larger coordinate is more than that of
    b1. So the vector with the smallest larger coordinate is one of b1, b2, b1 + b2, b1 - b2."""
    rho = k2 * pow(k, -1, N) % N
    norm = lambda a: a[0] * a[0] + a[1] * a[1]
    u, v = (N, 0), (rho, 1)
    if norm(u) < norm(v): u, v = v, u
    while True:
        m = (2 * (u[0] * v[0] + u[1] * v[1]) + norm(v)) // (2 * norm(v))        # the nearest integer
        u = (u[0] - m * v[0], u[1] - m * v[1])
        if norm(u) >= norm(v): break
        u, v = v, u
    sup = lambda a: max(abs(a[0]), abs(a[1]))
    return min(sup(v), sup(u), sup((u[0] + v[0], u[1] + v[1])), sup((u[0] - v[0], u[1] - v[1]))) - 1


def lg(x): return log2(x.numerator) - log2(x.denominator)
def bound(cap): return (1 << (8 * (cap - 37) - 1)) - 1


def pool_part(B, families=9, size=12, pairs=(4, 4, 2), caps=(67, 67, 66)):
    ways, G = comb(families, len(pairs)), len(pairs)
    rate = [Fraction(size * 4 * bound(c), N) for c in caps]                                  # GateSetup.rate
    low = [a * r - comb(a, 2) * r * r for a, r in zip(pairs, rate)]                          # owner_pairs_ge
    pmax = [a * r for a, r in zip(pairs, rate)]                                              # owner_le
    lat = [Fraction((2 * size) ** 2 * (2 * bound(c) // (B + 1) + 1) ** 2, N) for c in caps]  # chance_hit_same_le, 2 size centres
    q = [a * (l + a * r * r) for a, l, r in zip(pairs, lat, rate)]                           # owner_common_le
    p = Fraction(1)
    for x in low: p *= x
    Q = max(q[g0] * Fraction(1) * __import__('functools').reduce(lambda x, y: x * y, [pmax[g] for g in range(G) if g != g0], Fraction(1)) for g0 in range(G))
    total = Fraction(1)
    for x in pmax: total *= x
    lower, total = ways * p - comb(ways, 2) * Q, ways * total
    return ways, lower, total


def main():
    import random
    import gate_choice_research as research
    S3 = lambda lo, hi: [tuple(hi if h == 0 or h != g else lo for h in range(4)) for g in (1, 2, 3)]
    lock = research.PoolLock('pool twin', (2, 16), 9, 12, [(1, 1), (2, 2), (2, 2), (2, 1)], schedules=S3(67, 68))
    ks = lock.fam_k
    each = sorted(no_short(a, b) for i, a in enumerate(ks) for b in ks[i + 1:])
    worst = each[0]
    print(f'1. The setup check, on the nine secret values of the pool lock of gate_choice_research.py: {len(each)} pairs of families.')
    print(f"   The largest B for which no pair of integers of size at most B, not both zero, has i k = j k': from 2^{log2(each[0]):.2f} to 2^{log2(each[-1]):.2f} over the pairs.")
    print(f'   {sum(b >= 1 << 127 for b in each)} of the {len(each)} pairs have B at least 2^127, {sum(b >= 1 << 126 for b in each)} at least 2^126. The square root of n is 2^128.')
    rng = random.Random(1)
    sample = [no_short(rng.randrange(1, N), rng.randrange(1, N)) for _ in range(20_000)]
    f127, f126 = sum(b >= 1 << 127 for b in sample) / len(sample), sum(b >= 1 << 126 for b in sample) / len(sample)
    print(f'   Of 20,000 pairs of values drawn here: {100 * f127:.1f} % have B at least 2^127, {100 * f126:.1f} % at least 2^126.')
    print(f'   So a setup that draws the value of a family again until it has B at least 2^127 with every family before it needs about')
    print(f'   {sum(1 / f127 ** j for j in range(9)):.0f} draws for nine families in all, and about {sum(1 / f126 ** j for j in range(9)):.0f} for 2^126. [estimate, from the sample]')
    print('\n2. The owner at the pool of nine families of 12, three pooled gates with 4, 4 and 2 pairs of branches, by pool_owner_ge.')
    print(f"   {'B':>8} {'limits of the pooled gates':>28} {'ways':>5} {'at least':>10} {'the sum':>10} {'at least, of the sum':>22}")
    for B in (worst, 1 << 126, 1 << 127):
        for caps in ((66, 67, 67), (67, 66, 67), (67, 67, 66), (67, 67, 67)):
            ways, lower, total = pool_part(B, caps=caps)
            print(f"   {'2^%.1f' % log2(B):>8} {str(caps):>28} {ways:5} {'2^%.2f' % lg(lower) if lower > 0 else 'none':>10} {'2^%.2f' % lg(total):>10} "
                  f"{'%.1f %%' % (100 * float(lower / total)) if lower > 0 else 'no bound':>22}")
    print('   With the values as the lock was built, the bound says nothing: one pair of families has too short a relation.')
    print('   The bound takes every pair of ways at its worst: two ways that differ at one gate. Most pairs differ at two or three, so it is not tight.')


if __name__ == '__main__':
    main()
