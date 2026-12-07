#!/usr/bin/env python3
"""
model_check.py: the statements of the Lean development, tried on a real curve small enough to try everything.

The Lean theorems are proved for every first-number map with the stated properties. This script checks something a
proof cannot: that the definitions describe ECDSA on a curve. It takes y^2 = x^3 + 7 over a small prime field with a
group of prime order n, as on secp256k1, computes with points, and compares what it finds with the Lean statements:

  S2          the keys under which the opening verifies, found by trying every scalar
  S9, S10     the counts 2L, 4L and m * 4L, and the sets that do not meet
  S11         gate_count: n * 4L <= pairs of digests that pass <= n * 4L + 4 * sum of lam(r)^2 * wt(r)

Nothing here is imported from the rest of the repository.

    python3 model_check.py        # about a minute
"""
import random
import sys


def is_prime(m):
    return m > 1 and all(m % i for i in range(2, int(m ** 0.5) + 1))


class Curve:
    def __init__(self, p):
        self.p = p
        self.pts = [(x, y) for x in range(p) for y in range(p) if (y * y - x * x * x - 7) % p == 0]
        self.n = len(self.pts) + 1

    def add(self, a, b):
        if a is None: return b
        if b is None: return a
        p = self.p
        if a[0] == b[0] and (a[1] + b[1]) % p == 0: return None
        if a == b: lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, p) % p
        else: lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, p) % p
        x = (lam * lam - a[0] - b[0]) % p
        return x, (lam * (a[0] - x) - a[1]) % p


def find_curve(lo):
    p = lo
    while True:
        p += 1
        if not is_prime(p) or p % 3 != 1: continue
        c = Curve(p)
        if is_prime(c.n) and c.n < p and p - c.n > 8: return c


def main():
    c = find_curve(60)
    p, n = c.p, c.n
    g = c.pts[0]
    fn = [None] * n                    # fn[N]: the first number of the point N g, for N != 0
    acc = None
    for N in range(1, n):
        acc = c.add(acc, g)
        fn[N] = acc[0] % n
    assert c.add(acc, g) is None
    lam = [sum(1 for N in range(1, n) if fn[N] == r) for r in range(n)]
    inv = [0] + [pow(v, -1, n) for v in range(1, n)]
    print(f'curve y^2 = x^3 + 7 over F_{p}, group order n = {n}, p - n = {p - n}')
    print(f'first numbers with 0, 2, 4 points: {lam.count(0)}, {lam.count(2)}, {lam.count(4)}')

    def verify(q, z, r, s):
        """Verify of Basic.lean: the key is the scalar q, and q = 0 is let through as the model does."""
        if r == 0 or s == 0: return False
        N = (z * inv[s] + r * inv[s] * q) % n
        return N != 0 and fn[N] == r

    failed = []
    def check(name, ok):
        print(f"  {'ok  ' if ok else 'FAIL'} {name}")
        if not ok: failed.append(name)

    def near(L, t): return t <= L or n - t <= L
    def fits(L, t): return t != 0 and near(L, t)

    rng = random.Random(5)
    L = 3
    for trial, (want_opp, wide) in enumerate([(2, 1), (0, 1), (2, 3), (4, 2)]):
        # an opening with one pair of points for r0, in range, and with lam(n - r0) as asked
        for _ in range(100000):
            k = rng.randrange(1, n)
            r0 = fn[k]
            s0 = rng.randrange(L + 1, n)
            if r0 and lam[r0] == 2 and lam[(n - r0) % n] == want_opp and 2 * s0 + 2 * L < n: break
        else:
            print(f'  (no opening with lam(n - r0) = {want_opp} on this curve, left out)')
            continue
        # W: second numbers up to L for r0, and up to wide * L for every other first number
        W = [(r, s) for r in range(1, n) for s in range(1, n) if s <= (L if r == r0 else wide * L)]
        print(f'\nopening {trial + 1}: k = {k}, r0 = {r0}, s0 = {s0}, L = {L}, lam(n - r0) = {lam[(n - r0) % n]}, '
              f'{len(W)} signatures within the limit')

        # S2
        ok = True
        for z in range(n):
            found = sorted(q for q in range(n) if verify(q, z, r0, s0))
            want = sorted({(e * s0 * k - z) * inv[r0] % n for e in (1, -1)})
            ok &= found == want
        check('S2: the opening verifies under exactly the two keys of the formula, for every digest', ok)

        # S9
        sets = {e: {d for d in range(n) if fits(L, (e * s0 + d) % n)} for e in (1, -1)}
        check(f'S9: 2L = {2 * L} values of (Y - X) / k for each sign, and the two sets do not meet',
              all(len(v) == 2 * L for v in sets.values()) and not (sets[1] & sets[-1]))

        # S11
        intended, passing = set(), set()
        kinv = inv[k]
        for X in range(n):
            keysA = [q for q in range(n) if verify(q, X, r0, s0)]
            for Y in range(n):
                d = (Y - X) * kinv % n
                if d in sets[1] or d in sets[-1]: intended.add((X, Y))
                keysB = [q for q in range(n) if verify(q, Y, r0, s0)]
                if any(verify(B, X, r, s) and verify(A, Y, r, s) for A in keysA for B in keysB for r, s in W):
                    passing.add((X, Y))
        bound = 4 * sum(lam[r] ** 2 * (n if r == (n - r0) % n else 1) for r, s in W if r != r0)
        check(f'S11: the intended pairs are n * 4L = {n * 4 * L}', len(intended) == n * 4 * L)
        check('S11: every intended pair passes', intended <= passing)
        check(f'S11: {len(passing)} pairs pass, {len(passing - intended)} of them not intended, and the bound allows {bound}',
              len(passing) <= n * 4 * L + bound)

    # S10: a table of openings with the same k
    k = rng.randrange(1, n)
    table = [L + 1 + i * (2 * L + 1) for i in range(20) if 2 * (L + 1 + i * (2 * L + 1)) + 2 * L < n]
    alls = [{d for d in range(n) if any(fits(L, (e * s0 + d) % n) for e in (1, -1))} for s0 in table]
    union = set().union(*alls)
    print()
    check(f'S10: {len(table)} openings more than 2L apart pass for {len(table)} * 4L = {len(table) * 4 * L} values, no value twice',
          len(union) == len(table) * 4 * L == sum(len(a) for a in alls))
    close = [L + 1, L + 1 + 2 * L]                     # exactly 2L apart: not far enough
    a, b = [{d for d in range(n) if any(fits(L, (e * s0 + d) % n) for e in (1, -1))} for s0 in close]
    check('S10: two openings exactly 2L apart do share a value, so "more than 2L" cannot be weakened', bool(a & b))

    print('\nFAILED' if failed else '\nall checks passed')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
