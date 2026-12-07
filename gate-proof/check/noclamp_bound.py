#!/usr/bin/env python3
"""
noclamp_bound.py: the P2WSH lock without a clamp, its eight levels, as numbers. For gate-proof/lean/GateProof/NoClamp.lean
and Chain.lean.

The levels are those of qsb2/p2wsh.py (branch pqai-btc-main, LEVELS): ten gates with 90 commitments or nine with 121,
every opening on the scalar (n + 1) / 2 with a first number of 21 bytes, the lengths of T at each gate in the order of
the script. npool_cases (NoClamp.lean) gives the cases of a party with one spend for this lock, so the bound of
Chain.lean applies to it as to chain ten. For each level:

1. A party with one spend, one try: the bound that chain_party_gates proves,
       h! prod p_i  +  sum_i h (h - 1) b_i (p_far(i) + b_far(i)),
   with p_i the chance of the construction's T at gate i (4 L_i / n), b_i the rest of gate i's upper bound (other
   signatures of the opening's type and signatures of other types), and far(i) a gate that shares no digest with
   gate i (FarApart: two or more apart). The theorem holds for every such choice; here far(i) is the one with the
   smallest p + b. For q tries it is q times this (chain_party_tries).
2. The owner: the exact chance of chain_owner_exact for one pool of n openings, (n)_h prod_i 4 (L_i - L'_i) / n, and
   its mean tries.
3. Beside the figures quoted for the levels, which use another form,
       alpha <= h! prod p_i + sum_l (h)_l (prod_{j<l} p_j) Delta_l,
   with the difference and its reason.
4. The step outside Lean of the chain's report, counted again for each level's arrangement: whether every gate has
   a strict gate (a length below 59) that shares no digest with it. Level 64 has its two strict gates next to each
   other. The bound of part 1 does not need the step: it takes far(i) at its own length, strict or not.

What is proved in Lean is the formula and the cases. The numbers are computed here, in Python, from the formula.
p_i, b_i and the owner's chances are those of chain_bound.py (and bound.py) for a first number of 21 bytes.

    python3 noclamp_bound.py                    # seconds, no node
    QSB2_TREE=../qsb2-tree python3 noclamp_bound.py     # also p2wsh.py's own figures, from its formulas
"""
import os
import sys
from fractions import Fraction
from math import factorial, log2, perm

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from chain_bound import N, lg, parts, product  # noqa: E402

# The levels as quoted: lengths in the order of the script, commitments, script bytes, owner's tries and the bound a
# try, both in bits. The same as p2wsh.LEVELS at commit 44d80c3 of pqai-btc-main.
QUOTED = {
    64: ((58,) * 2 + (59,) * 8, 90, 2205, 21.89, -64.21),
    68: ((58,) * 3 + (59,) * 6, 121, 2861, 25.22, -68.53),
    72: ((58,) * 3 + (59,) * 7, 90, 2205, 29.89, -72.21),
    76: ((58,) * 4 + (59,) * 5, 121, 2861, 33.22, -76.53),
    80: ((58,) * 4 + (59,) * 6, 90, 2205, 37.89, -80.19),
    84: ((57,) + (58,) * 3 + (59,) * 5, 121, 2861, 41.22, -84.53),
    88: ((57,) + (58,) * 3 + (59,) * 6, 90, 2205, 45.89, -88.19),
    92: ((56,) + (58,) * 3 + (59,) * 5, 121, 2861, 49.22, -92.53),
}
RLEN = 21


def forced(c): return parts(c, RLEN, 33)[1]


def others(c):
    _, _, same, other = parts(c, RLEN, 33)
    return same + other


def exact(c):
    """A gate passes with one given opening at exactly c bytes: 4 (L_c - L_(c-1)) / n."""
    return Fraction(4 * (parts(c, RLEN, 33)[0] - parts(c - 1, RLEN, 33)[0]), N)


def far_apart(i, j): return abs(i - j) >= 2


def proved(caps):
    """chain_party_gates with the best far gate for each gate: (first part, second part, far)."""
    h = len(caps)
    p, b = [forced(c) for c in caps], [others(c) for c in caps]
    first = factorial(h) * product(p)
    far = [min((j for j in range(h) if far_apart(i, j)), key=lambda j: (p[j] + b[j], j)) for i in range(h)]
    second = sum(h * (h - 1) * b[i] * (p[far[i]] + b[far[i]]) for i in range(h))
    return first, second, far


def delta(c):
    """Delta of the quoted form (qsb2/predicate.py delta): 4 L_c / n for the first number n - r, of 33 bytes, and
    256 (16 K + 48 J) / n^2 for other first numbers and types."""
    from chain_bound import FP
    cc = c - 7 - 33
    Lc = (1 << (8 * cc - 1)) - 1 if cc >= 1 else 0
    def count(l):
        if l < 1: return 0
        lo = 1 if l == 1 else 1 << (8 * l - 9)
        return max(0, min((1 << (8 * l - 1)) - 1, N - 1) - lo + 1)
    K = J = 0
    for lx in range(1, 34):
        for lt in range(1, 34):
            if lx + lt > c - 7: continue
            K += count(lx) * count(lt)
            lo = 1 if lx == 1 else 1 << (8 * lx - 9)
            J += max(0, min((1 << (8 * lx - 1)) - 1, FP - N - 1) - lo + 1) * count(lt)
    return Fraction(4 * Lc, N) + Fraction(256 * (16 * K + 48 * J), N * N)


def quoted_form(caps):
    """h! prod p + sum_l (h)_l prod_{j<l} p_j Delta_l, from these p and Delta."""
    h = len(caps)
    p = [forced(c) for c in caps]
    second = sum(perm(h, l) * product(p[:l - 1]) * delta(caps[l - 1]) for l in range(1, h + 1))
    return factorial(h) * product(p), second


def main():
    bad = []
    def check(name, ok):
        if not ok: bad.append(name); print('   NOT AS EXPECTED: ' + name)

    print('A gate with a first number of 21 bytes (chain_bound.py, part 1):')
    print(f"   {'length':>6} {'p: construction':>16} {'b: others':>10} {'Delta (quoted form)':>20} {'exactly this length':>20}")
    for c in (56, 57, 58, 59):
        print(f"   {c:6} {'2^%.3f' % lg(forced(c)):>16} {'2^%.3f' % lg(others(c)):>10} {'2^%.3f' % lg(delta(c)):>20} {'2^%.3f' % lg(exact(c)):>20}")

    print('\n1-3. Each level: the bound for a party with one spend that the Lean theorems give (chain_party_gates, a try),')
    print("     the owner's mean tries (chain_owner_exact), and the figures quoted for the level.")
    print(f"   {'level':>5} {'gates':>5} {'coms':>4} {'lengths':34} {'proved: first':>13} {'second':>8} {'together':>9} {'quoted':>8} {'diff':>6}"
          f" {'owner':>7} {'quoted':>7}")
    rows = {}
    for bits, (caps, n, size, q_owner, q_bound) in QUOTED.items():
        h = len(caps)
        first, second, far = proved(list(caps))
        total = first + second
        owner = perm(n, h) * product([exact(c) for c in caps])
        qf, qs = quoted_form(list(caps))
        rows[bits] = dict(first=first, second=second, total=total, owner=owner, far=far, qf=qf, qs=qs)
        lengths = ', '.join(f'{k} x {c}' if k > 1 else str(c) for c, k in
                            [(c, sum(1 for _ in g)) for c, g in __import__('itertools').groupby(caps)])
        d = lg(total) - q_bound
        print(f"   {bits:5} {h:5} {n:4} {lengths:34} {'2^%.2f' % lg(first):>13} {'2^%.2f' % lg(second):>8} {'2^%.2f' % lg(total):>9} {'2^%.2f' % q_bound:>8} {d:+6.2f}"
              f" {'2^%.2f' % -lg(owner):>7} {'2^%.2f' % q_owner:>7}")
        check(f'level {bits}: the owner as quoted', abs(-lg(owner) - q_owner) < 0.005)
        check(f'level {bits}: the quoted form gives the quoted bound', abs(lg(qf + qs) - q_bound) < 0.005)
        check(f'level {bits}: the proved bound within 0.03 bits of the quoted', abs(d) < 0.03)
        check(f'level {bits}: the first parts of the two forms are the same', first == qf)
    print('   The first parts are equal: h! prod p_i in both. The two forms differ in the second part, the signatures that are')
    print("   not the construction's:")
    print(f"   {'level':>5} {'proved second part':>19} {'quoted second part':>19} {'proved - quoted, in bits of the whole':>38}")
    for bits, r in rows.items():
        print(f"   {bits:5} {'2^%.2f' % lg(r['second']):>19} {'2^%.2f' % lg(r['qs']):>19} {lg(r['total']) - lg(r['qf'] + r['qs']):+38.4f}")
    gap = min(lg(r['first']) - lg(r['second']) for r in rows.values())
    worse = [b for b, r in rows.items() if r['second'] > r['qs']]
    print('   The proved second part is h (h - 1) b_i (p_far + b_far) summed over the gates i: gate i passes by another')
    print('   signature AND a gate that shares no digest with it passes at all, two independent events')
    print('   (chance_pairEvent_inter). The quoted one is (h)_l prod_{j<l} p_j Delta_l: the gates before l pass by the')
    print("   construction and gate l by another signature. Its term l = 1, h Delta_1, has no factor p, so where the first")
    print('   gate is at 58 bytes it is about h 2^-90.2 = 2^-86.9, above the proved second part. Where the first gate is at')
    print('   56 bytes (level 92) the quoted term l = 1 is tiny, while the proved part still pays b_i of the gates at 59')
    print(f'   bytes times a gate apart: there the proved total is the larger, by 0.02 bits. Levels where the proved second')
    print(f'   part is the larger: {worse}. The second part is {gap:.2f} bits or more below the first at every level, so')
    print('   the totals differ by at most 0.02 bits, and only in the second decimal. b_i and Delta are not the same number:')
    print(f'   they agree to six digits ({max(float(others(c) / delta(c) - 1) for c in (56, 57, 58, 59)):.1e} apart at most, b the larger),'
          ' counted by bound.py\'s')
    print('   formulas (Lean: GateSetup.others) and by predicate.py\'s delta.')
    check('the second part at least 6 bits below the first at every level', gap > 6)
    check('only level 92 has the larger proved second part', worse == [92])
    check('b is above Delta at every length, by less than 2e-6', all(0 < others(c) / delta(c) - 1 < Fraction(2, 10 ** 6) for c in (56, 57, 58, 59)))

    print("\n4. The step outside Lean, counted again: does every gate have a strict gate (below 59 bytes) two or more apart?")
    for bits, (caps, n, size, _, _) in QUOTED.items():
        h = len(caps)
        strict = [i for i in range(h) if caps[i] < 59]
        lacking = [i for i in range(h) if not any(far_apart(i, j) for j in strict)]
        far = rows[bits]['far']
        print(f"   level {bits}: strict gates {strict}; "
              + ('every gate has one.' if not lacking else
                 f"gates {lacking} have none (their strict gates are next to each other or to them); "
                 f"they take the far gate {[far[i] for i in lacking]} at {[caps[far[i]] for i in lacking]} bytes.")
              + f" The far gates used: {far}.")
        if bits == 64: check('level 64: its two strict gates lack a strict gate apart', lacking == [0, 1])
    print('   The bound of part 1 takes each far gate at its own length, so it holds whether or not a strict gate is apart:')
    print('   where none is, the second part uses a gate at 59 bytes and stays far below the first part (part 1).')
    print('   So the step is no longer needed for these figures.')

    if os.environ.get('QSB2_TREE'):
        import p2wsh_levels
        p2wsh, note = p2wsh_levels.builder()
        print(f"\n5. p2wsh.py's own figures ({note}), from its formulas in floating point:")
        for bits, (caps, n, size, q_owner, q_bound) in QUOTED.items():
            limits, nn = p2wsh.LEVELS[bits]
            lk = p2wsh_levels.level_lock(bits)
            ot, fb = log2(lk.owner_tries()), log2(lk.forgery_bound())
            same = tuple(limits) == caps and nn == n and len(lk.script) == size and lk.ops() == 201
            print(f"   level {bits}: lengths and commitments as above: {'yes' if same else 'NO'}; {len(lk.script):,} bytes, {lk.ops()} operations;"
                  f" owner 2^{ot:.2f}, bound 2^{fb:.2f}")
            check(f'level {bits}: p2wsh.py as quoted', same and round(ot, 2) == q_owner and round(fb, 2) == q_bound)
    print('FAILED' if bad else 'all checks passed')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
