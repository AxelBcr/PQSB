#!/usr/bin/env python3
"""
pool_lock_bound.py: the gate lock with one pool of commitments, as numbers. For
gate-proof/lean/GateProof/PoolParty.lean and multisig/research/gate-private-choices.md, section 4k.

1. A party with one spend: g! times the product of the gates' upper bounds (pool_party_le), for eight gates with
   0 to 6 strict gates. A gate's upper bound is that of gate_chance for one opening, from bound.py: the signature
   of the construction and every other signature of at most the gate's length, of every type.
2. The same bound for a first number of 32 bytes, as the openings of gate_pool.py have: lengths of 70 and 69 bytes
   where the reference asks 68 and 67. The owner's chances are the same. The bound is not: most first numbers
   have 32 or 33 bytes, so nearly every signature with a second number of 31 bytes is then within the length.
3. The hypotheses of the bound for every pair of a gate and an opening, tested on the locks as built: gate_pool.py
   (first numbers of 32 bytes, a scalar for each opening) and gate_pool_lock.py (first numbers of 30 bytes, both
   setups).
4. The owner with one scalar for the pool: P (P - 1) .. (P - g + 1) times the product of the gates' chances
   (pool_owner_exact), and the count of the shown openings, g! times that product (pool_party_intended).

5. The pool in two banks: the owner's chance when the wallet may use either bank, between banked_owner_ge and
   banked_owner_le, and their setup conditions tested on the locks of gate_pool_lock.py.

    python3 pool_lock_bound.py              # about a minute: the locks are built for parts 3 and 5
"""
import os
import sys
from fractions import Fraction
from math import factorial, log2, perm

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
sys.path.insert(0, HERE)
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
import bound  # noqa: E402
from bound import N, P as FP, TYPES, below, eq, le, lg  # noqa: E402

G, POOL = 8, 122


def parts(cap, rlen):
    """bound.parts for a first number of rlen bytes: L, the chance of the construction's T, and the two bounds on
    every other signature of at most cap bytes. For r = n - r0 the worst length is taken, 32 bytes."""
    L = 2 ** (8 * (cap - 7 - rlen) - 1) - 1
    room = cap - 7
    w_all = sum(eq(lr) * le(room - lr) for lr in range(1, 34))
    w_low = sum(below(FP - N, lr) * le(room - lr) for lr in range(1, 34))
    lam2 = 4 * (w_all - w_low) + 16 * w_low
    opposite = 4 * (N - 1) * le(room - (33 if rlen == 30 else 32))
    return L, Fraction(4 * L, N), Fraction(4 * (lam2 + opposite), N * N), (TYPES - 1) * Fraction(4 * lam2, N * N)


def upper(cap, rlen):
    _, intended, same, other = parts(cap, rlen)
    return intended + same + other


def product(xs):
    out = Fraction(1)
    for x in xs: out *= x
    return out


def main():
    assert upper(68, 30) == bound.upper(68) and upper(67, 30) == bound.upper(67)
    print('1. A party with one spend, eight gates, a first number of 30 bytes: g! times the product of the gates\' upper bounds.')
    print(f"   a gate of 68 bytes: at most 2^{lg(upper(68, 30)):.3f}; of 67 bytes: at most 2^{lg(upper(67, 30)):.3f}; 8! = 2^{log2(factorial(G)):.3f}")
    print(f"   {'strict gates':>12} {'one placement':>14} {'any placement: at most':>23} {'mean tries at least':>20}")
    for strict in range(0, 7):
        one = upper(67, 30) ** strict * upper(68, 30) ** (G - strict)
        any_ = factorial(G) * one
        print(f"   {strict:12} {'2^%.2f' % lg(one):>14} {'2^%.2f' % lg(any_):>23} {'2^%.2f' % -lg(any_):>20}")
    print('   The reference of 4k is five strict gates. This is a count in a model: for a party without a quantum computer that has seen one')
    print('   spend and opens no commitment that was not shown, when every try has new digests that are a uniform draw.')

    print('\n2. The same upper bound of a gate for a first number of 32 bytes, as gate_pool.py builds its openings.')
    print(f"   {'length':>7} {'first number':>13} {'the construction':>17} {'others, same type':>18} {'others, other types':>20} {'upper bound':>12}")
    for cap, rlen in ((68, 30), (67, 30), (70, 32), (69, 32)):
        _, intended, same, other = parts(cap, rlen)
        up = intended + same + other
        print(f"   {cap:7} {rlen:10} by {'2^%.3f' % lg(intended):>17} {'2^%.3f' % lg(same):>18} {'2^%.3f' % lg(other):>20} "
              f"{('2^%.3f' % lg(up)) if up < 1 else 'above 1':>12}")
    print('   With 32 bytes the bound of a gate is above 1 and says nothing. The count allows for a signature T with any first number, of any')
    print('   type; a first number of 30 bytes shuts those out by the length, one of 32 bytes does not. To make such a T a party needs the')
    print('   discrete logarithm of a point that the digests fix, so this is no attack for a party without a quantum computer. It is the')
    print('   proof that does not cover these locks.')

    print('\n3. The hypotheses for every pair of a gate and an opening, on the locks as built.')
    import gate_pool
    for name in ('p40', 'p80'):
        lengths, pool = gate_pool.LAYOUTS[name]
        lock = gate_pool.Lock(lengths, pool, tag=name)
        bad = {}
        for sbytes in sorted(set(lengths)):
            L = 2 ** (8 * sbytes - 1) - 1
            bad[sbytes] = sum(1 for o in lock.open if not (L < o.s0 and 2 * o.s0 + 2 * L < N))
        low = sum(1 for o in lock.open if o.r < FP - N)
        print(f"   gate_pool.py {name}: {pool} openings, each with a scalar of its own. First numbers of 32 bytes: {sum(1 for o in lock.open if gate_pool.der_len(o.r) == 32)}. "
              f"Below p - n: {low}. Second number outside L < s0 < n/2 - L: " + ', '.join(f'{v} at a gate of {7 + 32 + b} bytes' for b, v in bad.items()))
    import gate_pool_lock
    from gate_pool_lock import GatePool, LAYOUTS, bound_of
    for shared in (True, False):
        caps = LAYOUTS['target'] if shared else [68, 67, 68]
        lock = GatePool('pool lock bound', caps, POOL if shared else 12, shared=shared)       # its own check_setup has passed
        ok = True
        for c in set(caps):
            L = bound_of(c)
            ok &= all(L < s and 2 * s + 2 * L < N for s in lock.s0)                           # InRange L s0
            if shared:
                srt = sorted(lock.s0)
                ok &= all(b - a > 2 * L for a, b in zip(srt, srt[1:]))                        # Apart L
        ok &= all(r >= FP - N and 2 ** 231 <= r < 2 ** 239 for r in lock.r) and all(k % N for k in lock.k)
        print(f"   gate_pool_lock.py, {'one scalar for the pool' if shared else 'a scalar for each opening'}, {lock.g} gates and a pool of {lock.P}: first numbers of 30 bytes, "
              f"at least p - n; every second number in range for every gate's limit" + ('; any two more than 2L apart at every gate' if shared else '')
              + (': all hold' if ok else ': NOT all'))

    print(f'\n4. The owner with one scalar for the pool of {POOL}, exact lengths: P (P - 1) .. (P - g + 1) = 2^{log2(perm(POOL, G)):.3f} ways.')
    q = {c: Fraction(4 * (bound.parts(c)[0] - bound.parts(c - 1)[0]), N) for c in (67, 68)}
    print(f"   a gate of 68 bytes passes with one given opening with chance 2^{lg(q[68]):.3f}, of 67 bytes with 2^{lg(q[67]):.3f}")
    print(f"   {'strict gates':>12} {'the owner: exactly':>19} {'mean tries':>11} {'the shown openings, g! ways: exactly':>36} {'bound of part 1':>16}")
    for strict in range(0, 7):
        one = q[67] ** strict * q[68] ** (G - strict)
        own, shown = perm(POOL, G) * one, factorial(G) * one
        any_ = factorial(G) * upper(67, 30) ** strict * upper(68, 30) ** (G - strict)
        print(f"   {strict:12} {'2^%.3f' % lg(own):>19} {'2^%.2f' % -lg(own):>11} {'2^%.3f' % lg(shown):>36} {'2^%.2f' % lg(any_):>16}")
    print('   Exact when all openings have one scalar and, at every gate, are in range and more than 2L apart for that gate\'s limit.')
    print('   The owner\'s figure is the chance that the construction finds a spend for one transaction. Its mean number of tries is one over it.')

    banked(q, upper)


def banked(q, upper):
    """Part 5: the pool in two banks. The wallet may use either bank."""
    import itertools
    from gate_pool_lock import BANKED, GatePool, LAYOUTS, bound_of
    print('\n5. The pool in two banks, one scalar: C common openings and B in each bank, M = C + B on the stack. The wallet may use either bank.')
    print('   banked_owner_le: at most 2 M (M-1) .. (M-g+1) ways. banked_owner_ge: at least that, less the ways through one bank whose openings')
    print('   at the s strict gates are common ones, C (C-1) .. (C-s+1) times (M-s) .. (M-g+1). Each times the product of the gates\' chances.')
    # the count of those ways, by listing them on a small case: g gates, the first s strict
    M, C, g, s = 7, 4, 4, 2
    listed = sum(1 for w in itertools.permutations(range(M), g) if all(x < C for x in w[:s]))
    assert listed == perm(C, s) * perm(M - s, g - s)
    print(f'   The count of those ways, listed for M = {M}, C = {C}, {g} gates, {s} strict: {listed}, and {perm(C, s)} x {perm(M - s, g - s)} by the formula. [the formula is not in Lean]')
    print(f"   {'layout':40} {'strict gates':>12} {'the owner: at least':>20} {'at most':>10} {'mean tries: at most':>20} {'at least':>9} {'against one pool of 122':>24}")
    for name, ((C, B), clamp) in list(BANKED.items()):
        M = C + B
        for strict in (3, 4, 5, 6):
            one = q[67] ** strict * q[68] ** (G - strict)
            hi = 2 * perm(M, G) * one
            lo = (2 * perm(M, G) - perm(C, strict) * perm(M - strict, G - strict)) * one
            ref = perm(POOL, G) * one
            print(f"   {name + ' (%d, %d)' % (C, B):40} {strict:12} {'2^%.3f' % lg(lo):>20} {'2^%.3f' % lg(hi):>10} {'2^%.2f' % -lg(lo):>20} {'2^%.2f' % -lg(hi):>9} "
                  f"{'%.2f to %.2f times' % (float(lo / ref), float(hi / ref)):>24}")
    print('   The reference is five strict gates. A party with one spend has eight openings as before: at most 8! times the product, 2^-80.29.')
    print('\n   The setup conditions, tested on the locks that gate_pool_lock.py builds:')
    for name, (banks, clamp) in BANKED.items():
        lock = GatePool('pool lock bound banks', LAYOUTS['target'], 0, shared=True, banks=banks, clamp=clamp)
        L, Ls = bound_of(68), bound_of(67)
        arms = [sorted(lock.s0[j] for j in lock.active(arm)) for arm in (0, 1)]
        in_range = all(L < v and 2 * v + 2 * L < N for arm in arms for v in arm)                     # InRange at the loose limit, so at every limit
        apart = all(b - a > 2 * L for arm in arms for a, b in zip(arm, arm[1:]))                     # Apart at the loose limit, within an arm
        both = sorted(set(arms[0]) | set(arms[1]))
        across = all(b - a > 2 * Ls for a, b in zip(both, both[1:]))                                 # Apart at the strict limit, across the banks
        print(f"   {name}: {len(arms[0])} openings on the stack in each arm. In range at 68 bytes: {'yes' if in_range else 'NO'}. More than 2L apart at 68 bytes within "
              f"each arm: {'yes' if apart else 'NO'}. More than 2L apart at 67 bytes across both banks: {'yes' if across else 'NO'}.")
        # a party with one spend: what pool_party_le asks of every pair of a gate and an opening of either active set
        firsts = all(2 ** 231 <= r < 2 ** 239 and r >= FP - N for r in lock.r) and all(k % N for k in lock.k)
        ranges = all(Lc < v and 2 * v + 2 * Lc < N for Lc in (L, Ls) for v in lock.s0)
        print(f"      for a party with one spend, all {lock.P} openings at both limits: first numbers of 30 bytes, at least p - n, scalar not zero: "
              f"{'yes' if firsts else 'NO'}; second number in L < s0 < n/2 - L: {'yes' if ranges else 'NO'}. The bound is that of part 1.")


if __name__ == '__main__':
    main()
