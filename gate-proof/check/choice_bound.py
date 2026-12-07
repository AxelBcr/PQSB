#!/usr/bin/env python3
"""
choice_bound.py: the proved bounds for a gate lock with secret choices and schedules, as numbers.

gate-proof/lean/GateProof/Choices.lean and Schedule.lean bound the owner's chance from below and the chance of a party
with one spend from above. This script evaluates those formulas, with exact fractions, for the baseline of
multisig/research/gate-private-choices.md, section 4c: four gates with tables of 32, 30, 30 and 45; no choice at the
first gate, and first and middle choices of 3 and 2, 4 and 2, 4 and 2 at the others; the first gate at 67 bytes, and
for the other three one of the schedules (66, 67, 67), (67, 66, 67), (67, 67, 66).

    the owner, one gate      max(1 - (1 - p)^a, 1 - (1 - p)^c, a c p - choose(a c, 2) p^2)      ChoiceGate.lower
                             p = m 4L / n                                                        GateSetup.rate
    the owner, a schedule    the product over the gates                                          lock_owner_choices
    the owner, any schedule  S p_min - choose(S, 2) q, with q the largest product over the      lock_owner_schedules
                             gates of the smaller of two schedules' a c p
    a party with one spend   the product of the gates' upper bounds at the limits of the         lock_schedules_gap
                             schedule that was shown                                             (gate_chance_given)

Everything here is under the model that the digests at different places are independent uniform draws.

    python3 choice_bound.py
"""
from fractions import Fraction
from functools import reduce
from math import comb, log2

from bound import N, parts, upper


def lg(x): return log2(x.numerator) - log2(x.denominator)


def rate(m, cap): return Fraction(m * 4 * parts(cap)[0], N)


def lower(m, a, c, cap):
    p = rate(m, cap)
    return max(1 - (1 - p) ** a, 1 - (1 - p) ** c, a * c * p - comb(a * c, 2) * p * p)


def upper_hit(m, a, c, cap): return a * c * rate(m, cap)


def main():
    gates = [(32, 1, 1), (30, 3, 2), (30, 4, 2), (45, 4, 2)]                  # table, first places, second places
    schedules = [(67, 66, 67, 67), (67, 67, 66, 67), (67, 67, 67, 66)]         # the first gate is fixed at 67
    print('The baseline of gate-private-choices.md 4c: tables of 32, 30, 30, 45; choices 1x1, 3x2, 4x2, 4x2; first gate at 67 bytes.')
    print('\nThe owner, for each schedule: the product of the gates\' lower figures')
    prods = []
    for s in schedules:
        los = [lower(m, a, c, cap) for (m, a, c), cap in zip(gates, s)]
        prod = Fraction(1)
        for v in los: prod *= v
        prods.append(prod)
        print(f"   limits {s}: " + ' x '.join(f'2^{lg(v):.3f}' for v in los) + f' = 2^{lg(prod):.3f}')
    q = max(Fraction(1) if i == j else
            reduce(lambda x, y: x * y,
                                           [min(upper_hit(m, a, c, s[g]), upper_hit(m, a, c, t[g])) for g, (m, a, c) in enumerate(gates)])
            for i, s in enumerate(schedules) for j, t in enumerate(schedules) if i != j)
    p = min(prods)
    S = len(schedules)
    low = S * p - comb(S, 2) * q
    print(f'\nThe owner, any schedule: {S} x 2^{lg(p):.3f} - {comb(S, 2)} x 2^{lg(q):.3f} = 2^{lg(low):.3f}')
    print(f'   so at most {float(1 / low) / 1e9:,.0f} billion tries on average, {float(1 / low) / 2.3e9 / 60:.1f} min at 2.3 billion tries a second')
    print(f'   with one schedule alone, the best of the three: 2^{lg(max(prods)):.3f}, {float(1 / max(prods)) / 1e9:,.0f} billion tries')
    print('\nA party with one spend, held to the schedule that was shown: the product of the gates\' upper bounds')
    for s in schedules:
        prod = Fraction(1)
        for cap in s: prod *= upper(cap)
        print(f"   limits {s}: " + ' x '.join(f'2^{lg(upper(cap)):.3f}' for cap in s) + f' = 2^{lg(prod):.3f}')
    worst = max(reduce(lambda x, y: x * y, [upper(cap) for cap in s]) for s in schedules)
    print(f'\nThe owner\'s lower figure over the party\'s upper bound: 2^{lg(low / worst):.2f}')
    print('\nThe later baseline, with an exact length at every gate and choices 1x1, 4x2, 4x2, 4x2 (hitsOn_pairs_ge, hitsOn_le,')
    print('GateSetup.card_diffsExact, chance_schedules_ge): an opening passes for 4 (L - L\') differences, L\' the bound for one byte less.')
    def rate_exact(m, cap): return Fraction(m * 4 * (parts(cap)[0] - parts(cap - 1)[0]), N)
    def low_exact(m, a, c, cap):
        q = rate_exact(m, cap)
        return max(1 - (1 - q) ** a, 1 - (1 - q) ** c, a * c * q - comb(a * c, 2) * q * q)
    gates2 = [(32, 1, 1), (30, 4, 2), (30, 4, 2), (45, 4, 2)]
    prods2 = [reduce(lambda x, y: x * y, [low_exact(m, a, c, cap) for (m, a, c), cap in zip(gates2, s)]) for s in schedules]
    q2 = max(reduce(lambda x, y: x * y, [min(a * c * rate_exact(m, s[g]), a * c * rate_exact(m, t[g])) for g, (m, a, c) in enumerate(gates2)])
             for i, s in enumerate(schedules) for j, t in enumerate(schedules) if i != j)
    low2 = S * min(prods2) - comb(S, 2) * q2
    for s, pr in zip(schedules, prods2): print(f'   the owner, limits {s}: 2^{lg(pr):.3f}')
    print(f'   the owner, any schedule: {S} x 2^{lg(min(prods2)):.3f} - {comb(S, 2)} x 2^{lg(q2):.3f} = 2^{lg(low2):.3f}: '
          f'at most {float(1 / low2) / 1e9:,.0f} billion tries on average, {float(1 / low2) / 2.3e9 / 60:.1f} min')
    print(f'   a party with one spend: as above, 2^{lg(worst):.3f}; the two against each other: 2^{lg(low2 / worst):.2f}')
    print('\nThe reference build of section 4c and the two layouts with other tables. Each: no choice at the first gate, choices of 4 and 2')
    print('at the others, exact lengths, the first gate at 67 bytes and the schedules (66, 67, 67), (67, 66, 67), (67, 67, 66) for the rest.')
    print(f"   {'tables':18} {'the owner, each schedule':>26} {'the owner, any schedule: at least':>34} {'tries at most':>15} {'at 2.30e9/s':>12} {'a party with one spend: at most':>32}")
    for tables in ((32, 30, 30, 45), (30, 39, 34, 34), (36, 33, 34, 34)):
        gs = [(tables[0], 1, 1)] + [(m, 4, 2) for m in tables[1:]]
        pr = [reduce(lambda x, y: x * y, [low_exact(m, a, c, cap) for (m, a, c), cap in zip(gs, s)]) for s in schedules]
        qq = max(reduce(lambda x, y: x * y, [min(a * c * rate_exact(m, s[g]), a * c * rate_exact(m, t[g])) for g, (m, a, c) in enumerate(gs)])
                 for i, s in enumerate(schedules) for j, t in enumerate(schedules) if i != j)
        lo = S * min(pr) - comb(S, 2) * qq
        each = ' '.join(f'2^{lg(v):.2f}' for v in pr)
        print(f"   {str(tables):18} {each:>26} {'2^%.3f' % lg(lo):>34} {float(1 / lo) / 1e9:>11,.1f} bn {float(1 / lo) / 2.3e9:>9.0f} s {'2^%.3f' % lg(worst):>32}")
    print('   The owner\'s figure is a mean: one over a lower bound of the chance that a transaction passes. The time takes the rate measured for')
    print('   the lock without choices (gpu-run.md 3f) and is an assumption for these locks.')
    print('   The last column is a count in a model. It bounds the chance that one new transaction passes, for a party without a quantum computer')
    print('   that has seen one spend and is held to the opening, the branches and the schedule of that spend, when every try has new digests that')
    print('   are a uniform draw. One over it, 2^67.8, is the mean number of tries of such a party. It is not a time, and not the chance of')
    print('   winning the race to a block. It does not cover a party that gets an opening or a secret that was not shown: that rests on HASH160.')
    print('\nOne first choice of two at a gate of 67 bytes with a table of 112, against no choice:')
    p1 = rate(112, 67)
    print(f'   1 - (1 - p)^2 over p = {float((1 - (1 - p1) ** 2) / p1):.4f}')


if __name__ == '__main__':
    main()
