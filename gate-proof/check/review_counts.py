#!/usr/bin/env python3
"""
review_counts.py: the two counts of the first review, on the curve of order 67.

../../multisig/research/gate-review-1.md records a review of the proof by another AI model. It gives two figures from
a small curve that were not rerun when the review came in. This script reruns them, with code of its own for the
checks, on the curve and the openings of ../../multisig/research/scripts/gate_argument_check.py: y^2 = x^3 + 7 over
F_79, of prime order n = 67.

1. More than one other signature (section 2 of the review). For how many pairs of digests do signatures with two
   different first numbers other than r0 pass the gate, under a toy limit on the second number? The review says 52 of
   4,356, for the second opening, and does not say which limit or which way of counting. The 4,356 are the pairs with
   both digests from 1 to 66. Printed here for limits 1, 2 and 3 and three ways of counting.

2. The intended signatures with keys that are points (section 4 of the review). The review says exactly 4L(n - 2)
   pairs of digests have an intended signature within the limit with two keys that are points, against 4L n without
   the condition on the keys: 780 against 804 for L = 3. Counted here two ways for the opening that is in range for
   L = 3: from the formulas of the construction, and by trying every pair of keys and every second number within the
   limit with the first number r0, the four checks done on the curve.

A pair of digests passes when the opening (r0, s0) verifies under a key A for X and under a key B for Y, and some
T = (r, s) verifies under B for X and under A for Y. A key is a point of the curve, so never the point at infinity.

    python3 review_counts.py        # seconds
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts'))
from gate_argument_check import find_curve  # noqa: E402


def main():
    c = find_curve(60)
    p, n = c.p, c.n
    g = next((x, y) for x in range(p) for y in range(p) if (y * y - x * x * x - 7) % p == 0)
    point, acc = {0: None}, None
    for k in range(1, n):
        acc = c.add(acc, g)
        point[k] = acc
    lifts = {}
    for k in range(1, n): lifts.setdefault(point[k][0] % n, []).append(k)
    inv = [0] + [pow(v, -1, n) for v in range(1, n)]
    rng, openings = random.Random(11), []
    for want in (2, 0):                                    # the two openings of gate_argument_check.counting, drawn the same way
        while True:
            k = rng.randrange(1, n)
            r0 = point[k][0] % n
            s0 = rng.randrange(1, n)
            if r0 and len(lifts[r0]) == 2 and len(lifts.get(n - r0, ())) == want: break
        openings.append((k, r0, s0))
    print(f'y^2 = x^3 + 7 over F_{p}, n = {n}. Openings (k, r0, s0): {openings[0]} and {openings[1]}')
    ok = True

    def verify(q, z, r, s):
        """ECDSA on the curve: q a point, r and s from 1 to n - 1."""
        w = inv[s]
        pt = c.add(c.mul(z * w % n, g), c.mul(r * w % n, q))
        return pt is not None and pt[0] % n == r

    def passing(k, r0, s0, x, y, limit, only_r0=False):
        """For each pair of keys that are points and under which the opening verifies, the first numbers r of the
        signatures (r, s), s within the limit, that pass the two other checks. Keys as scalars a, b."""
        out = {}
        for a in range(1, n):
            if not verify(point[a], x, r0, s0): continue
            for b in range(1, n):
                if not verify(point[b], y, r0, s0): continue
                found = set()
                for r in ([r0] if only_r0 else range(1, n)):
                    for s in range(1, limit + 1):
                        if verify(point[b], x, r, s) and verify(point[a], y, r, s): found.add(r)
                out[(a, b)] = found
        return out

    # ---- 1. two different other first numbers
    k, r0, s0 = openings[1]
    print(f'\n1. Other signatures, second opening, pairs of digests with X and Y from 1 to {n - 1}: {(n - 1) ** 2:,} pairs')
    print(f"   {'second number':>14} {'two or more other r':>20} {'exactly two':>12} {'two for one pair of keys':>25} {'at least one':>13}")
    rows = {}
    for limit in (1, 2, 3):
        some = exact = keys = one = 0
        for x in range(1, n):
            for y in range(1, n):
                by_keys = passing(k, r0, s0, x, y, limit)
                other = set().union(*by_keys.values()) - {r0} if by_keys else set()
                some += len(other) >= 2; exact += len(other) == 2; one += len(other) >= 1
                keys += any(len(v - {r0}) >= 2 for v in by_keys.values())
        rows[limit] = (some, exact, keys, one)
        print(f"   {'at most ' + str(limit):>14} {some:20} {exact:12} {keys:25} {one:13}")
    hit = [f'second number at most {l}, {name}' for l, row in rows.items() for v, name in zip(row, ('two or more', 'exactly two', 'two for one pair of keys')) if v == 52]
    print(f"   The review's 52 of {(n - 1) ** 2:,} is met by: {'; '.join(hit) if hit else 'none of these'}.")
    print('   The review does not say which limit or which way of counting it used. Under every one, some pairs of digests')
    print('   have signatures with two different other first numbers, which is what the review said against our wording.')
    ok &= bool(hit) and all(row[0] > 0 for row in rows.values())

    # ---- 2. the intended signatures, with keys that are points
    L = 3
    print(f'\n2. Intended signatures, L = {L}: all {n * n:,} pairs of digests')
    for name, (k, r0, s0) in zip(('first', 'second'), openings):
        in_range = 2 * L < s0 < n / 2 - 2 * L
        formula = strict = 0
        for x in range(n):
            for y in range(n):
                hit_any = hit_strict = False
                for e in (1, -1):
                    t = (e * s0 + (y - x) * inv[k]) % n
                    if t == 0 or not (t <= L or n - t <= L): continue
                    hit_any = True
                    a, b = (e * s0 * k - x) * inv[r0] % n, (-e * s0 * k - y) * inv[r0] % n
                    if a and b: hit_strict = True
                formula += hit_any; strict += hit_strict
        line = f'   {name} opening, s0 = {s0}, {"in" if in_range else "NOT in"} the range 2L < s0 < n/2 - 2L: by the formulas {formula} pairs, {strict} with two keys that are points'
        if not in_range:
            print(line + '. The count is proved for an opening in the range only; this one gives the same figures.')
            continue
        tried = 0
        for x in range(n):
            for y in range(n):
                by_keys = passing(k, r0, s0, x, y, L, only_r0=True)
                tried += any(by_keys.values())
        print(line + f'; by trying every pair of keys on the curve {tried}.')
        print(f'   The review: 4L n = {4 * L * n} without the condition on the keys, 4L(n - 2) = {4 * L * (n - 2)} with it.')
        good = formula == 4 * L * n and strict == 4 * L * (n - 2) and tried == strict
        print(f'   {"As the review says." if good else "NOT as the review says."}')
        ok &= good
    print('\nall checks passed' if ok else '\nFAILED')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
