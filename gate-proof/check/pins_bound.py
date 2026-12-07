#!/usr/bin/env python3
"""
pins_bound.py: the P2WSH lock with pins, its levels, as numbers. For gate-proof/lean/GateProof/PinsChance.lean,
ChainFirst.lean, PinsCount.lean and PinsCases.lean.

The levels are those of qsb2/p2wsh_pins.py (branch pqai-btc-pins at 36660a8, LEVELS), and the layout of the paper's
third SegWit profile, PinLock.generate((54,) + (59,) * 7, 110, 4), which is not in LEVELS (row 91). Levels 80 and 88:
nine positions, 79 commitments, pins at the first four. Levels 77, 85 and 93: eight positions, 99 commitments, five
pins. Levels 79, 87 and 95: eight positions, 88 commitments, six pins. Row 91: eight positions, 110 commitments, four
pins. The first position is at 56, 55 or 54 bytes and the others at 59, every opening on the scalar (n + 1) / 2 with
a first number of 21 bytes. For each level, with A = (h - k)! the fewest arrangements a spend can leave
(arrangements_ge; arrangements_eq: (h - k)! times the admitted prefixes, so one admitted prefix), the cutoff of
PinLock:

0. The bound that chain_party_pins_first proves (ChainFirst.lean), the second part in the quoted form:
       A prod p_i  +  sum_{l < h} (h)_(l+1) (prod_{j<l} p_j) b_l.
   It is the quoted form with b_l, the chance of GateSetup.others at gate l, in the place of Delta_l; the two are the
   same number at every length here (checked below). For q tries, q times this (chain_party_pins_first_tries).
For each level:

1. The bound that chain_party_pins proves,
       A prod p_i  +  sum_i h (h - 1) b_i (p_far(i) + b_far(i)),
   the second part of chain_party_gates as it stands; and that of chain_party_pins_far, several gates apart. p_i, b_i
   and far(i) as in noclamp_bound.py.
2. Beside the figures of docs/pins.md and of the paper's table, which are the first part with A and the second part of
   the form sum_l (h)_l prod_{j<l} p_j Delta_l, unchanged from p2wsh.md.
3. The step outside Lean of the chain's report, counted again: whether every gate has a strict gate that shares no
   digest with it. Here the first gate alone is strict, at nine positions and at eight. The bound of 0 does not need
   it, nor does that of chain_party_pins_far.
4. The owner: the expected tries of docs/pins.md, from PinLock.owner_tries's formula (each position chooses among the
   commitments left, less those that a pin below it needs). This is a count in docs/pins.md, not a Lean theorem: Lean's
   chain_owner_exact is for a pool without pins, and the rule that the signer publishes only a spend that leaves A
   arrangements is a rule for the signer (enforced by PinLock.witness since 78df852), whose rate is a simulation:
   about 95% of solutions with 79 or 88 commitments, 97% with 99 and 98% with 110 (docs/pins.md).

What is proved in Lean is each formula with A, the count and its factorization, and the cases. The numbers here are
computed in Python, with exact fractions, from the formula.

    python3 pins_bound.py                                         # seconds, no node
    QSB2_PINS_TREE=../qsb2-pins-tree python3 pins_bound.py        # also p2wsh_pins.py's own figures and a simulation
"""
import os
import sys
from fractions import Fraction
from math import factorial, log2, perm

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from chain_bound import N, lg, product  # noqa: E402
from noclamp_bound import delta, exact, far_apart, forced, others  # noqa: E402

LEVELS = {   # lengths in the order of the script, commitments, pins, script bytes, quoted bound, quoted owner, kept
    64: ((58,) + (59,) * 8, 79, 4, 1985, -64.09, 15.79, 0.95),    # 64, 72 and 95: the PQSB repository's builder
    72: ((57,) + (59,) * 8, 79, 4, 1985, -72.09, 23.79, 0.95),
    77: ((56,) + (59,) * 7, 99, 5, 2402, -77.42, 28.11, 0.97),
    79: ((56,) + (59,) * 7, 88, 6, 2176, -79.00, 29.79, 0.95),
    80: ((56,) + (59,) * 8, 79, 4, 1985, -80.09, 31.79, 0.95),
    85: ((55,) + (59,) * 7, 99, 5, 2402, -85.42, 36.11, 0.97),
    87: ((55,) + (59,) * 7, 88, 6, 2176, -87.00, 37.79, 0.95),
    88: ((55,) + (59,) * 8, 79, 4, 1985, -88.09, 39.79, 0.95),
    91: ((54,) + (59,) * 7, 110, 4, 2629, -91.42, 42.64, 0.98),   # the paper's third profile, not in p2wsh_pins.LEVELS
    93: ((54,) + (59,) * 7, 99, 5, 2402, -93.42, 44.11, 0.97),
    95: ((55, 58) + (59,) * 6, 88, 6, 2176, -95.00, 45.79, 0.95),
}


def arr(caps, k): return factorial(len(caps) - k)


def lengths(caps):
    """The lengths of T, runs of 59 as `n x 59`."""
    head = [c for c in caps if c != 59]
    return ', '.join([str(c) for c in head] + [f'{len(caps) - len(head)} x 59'])


def first_form(caps, A):
    """chain_party_pins_first: A prod p + sum_{l<h} (h)_(l+1) prod_{j<l} p_j b_l."""
    h = len(caps)
    p, b = [forced(c) for c in caps], [others(c) for c in caps]
    return A * product(p), sum(perm(h, l + 1) * product(p[:l]) * b[l] for l in range(h))


def proved(caps, A):
    h = len(caps)
    p, b = [forced(c) for c in caps], [others(c) for c in caps]
    first = A * product(p)
    far = [min((j for j in range(h) if far_apart(i, j)), key=lambda j: (p[j] + b[j], j)) for i in range(h)]
    second = sum(h * (h - 1) * b[i] * (p[far[i]] + b[far[i]]) for i in range(h))
    return first, second, far


def proved_far(caps, A):
    """chain_party_pins_far: for each gate the set F of far gates, pairwise two or more apart and two or more from the
    gate, that makes h (h-1) .. (h-|F|) b_i prod_F (p + b) smallest, found by trying every set."""
    import itertools
    from math import perm as falling
    h = len(caps)
    p, b = [forced(c) for c in caps], [others(c) for c in caps]
    first = A * product(p)
    second, chosen = Fraction(0), []
    for i in range(h):
        cands = [j for j in range(h) if far_apart(i, j)]
        best = None
        for r in range(len(cands) + 1):
            for F in itertools.combinations(cands, r):
                if any(not far_apart(x, y) for x, y in itertools.combinations(F, 2)): continue
                term = falling(h, len(F) + 1) * b[i] * product([p[j] + b[j] for j in F])
                if best is None or term < best[0]: best = (term, F)
        second += best[0]; chosen.append(best[1])
    return first, second, chosen


def quoted(caps, A):
    h = len(caps)
    p = [forced(c) for c in caps]
    second = sum(perm(h, l) * product(p[:l - 1]) * delta(caps[l - 1]) for l in range(1, h + 1))
    return A * product(p), second


def owner(caps, n, k):
    """1 / (prod over positions of (commitments left less the pin's own needs) * p_exact), as PinLock.owner_tries."""
    ways, m = Fraction(1), n
    for i, c in enumerate(caps):
        ways *= (m - (i + 1 if i < k else 0)) * exact(c)
        m -= 2 if i < k else 1
    return ways


def main():
    bad = []
    def check(name, ok):
        if not ok: bad.append(name); print('   NOT AS EXPECTED: ' + name)

    print('A gate with a first number of 21 bytes: the construction p, the others b, and the quoted Delta, as in noclamp_bound.py.')
    for c in (54, 55, 56, 59):
        print(f"   {c} bytes: p = 2^{lg(forced(c)):.3f}, b = 2^{lg(others(c)):.3f}, Delta = 2^{lg(delta(c)):.3f}")
        check(f'{c} bytes: b and Delta agree to 0.001 bits', abs(lg(others(c)) - lg(delta(c))) < 0.001)
    print('   The statements on lengths need 9 + 21 <= the length (Width.lean): 54, 55 and 56 are covered (width_covers_55).')

    print('\n0. Each level, A = (h - k)! arrangements: the bound that chain_party_pins_first proves (a try), beside docs/pins.md.')
    print(f"   {'level':>5} {'h':>2} {'N':>4} {'k':>2} {'A':>4} {'lengths':16} {'first':>9} {'second':>9} {'together':>9} {'quoted':>8} {'diff':>7}")
    for bits, (caps, n, k, size, q_bound, q_owner, kept) in LEVELS.items():
        A = arr(caps, k)
        f1, f2 = first_form(list(caps), A)
        qf, qs = quoted(list(caps), A)
        d = lg(f1 + f2) - q_bound
        print(f"   {bits:5} {len(caps):2} {n:4} {k:2} {A:4} {lengths(caps):16} {'2^%.2f' % lg(f1):>9} {'2^%.2f' % lg(f2):>9} "
              f"{'2^%.2f' % lg(f1 + f2):>9} {'2^%.2f' % q_bound:>8} {d:+7.3f}")
        check(f'level {bits}: chain_party_pins_first gives the quoted figure to the second decimal', round(lg(f1 + f2), 2) == q_bound)
        check(f'level {bits}: the quoted form gives the quoted figure', abs(lg(qf + qs) - q_bound) < 0.005)
        check(f'level {bits}: chain_party_pins_first and the quoted form within 0.001 bits', abs(lg(f1 + f2) - lg(qf + qs)) < 0.001)
    print('   The quoted figures are the bound of chain_party_pins_first to the second decimal at every level. Its second part')
    print('   is 22 bits or more below the first.')

    print('\n1-2. The two earlier forms: chain_party_pins (one gate apart) and chain_party_pins_far (several apart).')
    rows_far = {}
    print(f"   {'level':>5} {'one apart: second':>17} {'together':>9} {'several apart: second':>21} {'together':>9} {'quoted':>8}   far gates by gate")
    for bits, (caps, n, k, size, q_bound, q_owner, kept) in LEVELS.items():
        A = arr(caps, k)
        first, second, far = proved(list(caps), A)
        _, second_f, chosen = proved_far(list(caps), A)
        qf, _ = quoted(list(caps), A)
        check(f'level {bits}: the first parts of the forms are the same', first == qf == first_form(list(caps), A)[0])
        rows_far[bits] = (first, second, second_f)
        print(f"   {bits:5} {'2^%.2f' % lg(second):>17} {'2^%.2f' % lg(first + second):>9} {'2^%.2f' % lg(second_f):>21} "
              f"{'2^%.2f' % lg(first + second_f):>9} {'2^%.2f' % q_bound:>8}   {[list(F) for F in chosen]}")
    above = [b for b, (f1, s1, sf) in rows_far.items() if sf >= f1]
    below1 = [b for b, (f1, s1, sf) in rows_far.items() if s1 < f1]
    print('   One gate apart, the second part pairs gate 1 with a gate apart from it, about ' +
          ', '.join(sorted({f'2^{lg(s1):.2f}' for f1, s1, sf in rows_far.values()})) + f': below the first part only at levels {below1}.')
    print('   Several gates apart, ' +
          ', '.join(sorted({f'2^{lg(sf):.2f}' for f1, s1, sf in rows_far.values()})) + f'; that is above the first part at levels {above},')
    print('   so chain_party_pins_far alone does not give the quoted figure there. chain_party_pins_first (0) gives it at every level.')
    check('chain_party_pins_first, not chain_party_pins_far, is what gives the quoted figure where the latter falls short',
          all(round(lg(sum(first_form(list(LEVELS[b][0]), arr(LEVELS[b][0], LEVELS[b][2])))), 2) == LEVELS[b][4] for b in above))

    print('\n3. The step outside Lean, counted again: does every gate have a strict gate (below 59 bytes) two or more apart?')
    for bits, (caps, n, k, *_) in LEVELS.items():
        strict = [i for i in range(len(caps)) if caps[i] < 59]
        lacking = [i for i in range(len(caps)) if not any(far_apart(i, j) for j in strict)]
        print(f"   level {bits} ({len(caps)} positions): strict gates {strict}; gates without one apart {lacking}")
        check(f'level {bits}: gates 0 and 1 lack a strict gate apart, and no other', lacking == [0, 1])
    print('   It fails for gates 0 and 1 at every level, at eight positions as at nine. No bound of this file needs it:')
    print('   chain_party_pins_first has no far gate, and chain_party_pins_far takes each far gate at its own length.')

    print('\n4. The owner (docs/pins.md; a count, not a Lean theorem).')
    for bits, (caps, n, k, size, q_bound, q_owner, kept) in LEVELS.items():
        w = owner(list(caps), n, k)
        print(f"   level {bits}: every solution kept: 2^{-lg(w):.2f} tries; with about {100 * kept:.0f}% kept (a simulation in docs/pins.md): "
              f"2^{-lg(w) - log2(kept):.2f}; quoted: 2^{q_owner:.2f}")
        check(f'level {bits}: the owner near the quoted figure', abs(-lg(w) - log2(kept) - q_owner) < 0.1)

    if os.environ.get('QSB2_PINS_TREE'):
        import p2wsh_pins_levels
        pins, note = p2wsh_pins_levels.builder()
        print(f"\n5. p2wsh_pins.py's own figures ({note}), in floating point, and its simulation of the signer's rule:")
        for bits, (caps, n, k, size, q_bound, q_owner, kept) in LEVELS.items():
            lk = p2wsh_pins_levels.level_lock(bits)
            hist = pins.sample(lk.n, lk.h, lk.k, 2000)
            share = sum(v for a, v in hist.items() if a <= lk.cutoff) / sum(hist.values())
            fb = log2(lk.forgery_bound())
            same = (tuple(lk.D) == caps and lk.n == n and lk.k == k and len(lk.script) == size and lk.ops() == 201
                    and lk.cutoff == arr(caps, k))
            print(f"   level {bits}: lengths, commitments, pins, script, cutoff as above: {'yes' if same else 'NO'}; bound 2^{fb:.2f}; "
                  f"{100 * share:.1f}% of 2000 simulated solutions kept, owner 2^{log2(lk.owner_tries(share)):.2f}   [simulation]")
            check(f'level {bits}: p2wsh_pins.py as above', same and round(fb, 2) == q_bound)
    print('FAILED' if bad else 'all checks passed')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
