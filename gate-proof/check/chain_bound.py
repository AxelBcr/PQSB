#!/usr/bin/env python3
"""
chain_bound.py: the short first number and the chain, as numbers. For gate-proof/lean/GateProof/Width.lean and
Chain.lean, and multisig/research/gate-private-choices.md, sections 4k and 6.

The form is a reader's (29 November 2026): every opening on the scalar (n + 1) / 2, whose first number has 21 bytes,
limits of 58 and 59 bytes, and neighbouring gates that share a digest ("the chain").

1. A gate with a first number of 21 bytes: the limit, the chance of the signature of the construction and the bound on
   every other signature of at most the gate's length, beside 67 and 68 bytes with a first number of 30 bytes.
   The formulas are those of bound.py with the width as a parameter (Width.lean).
2. Digests of their own for every gate, the short first number alone: g! times the product of the gates' upper
   bounds (pool_party_le, unchanged), for today's reference and candidate.
3. The chain: g! times the product of the forced chances, plus for every gate g (g - 1) times its other signatures
   times the whole chance of a gate that shares no digest with it (chain_party_gates). For eight gates with five
   strict and ten gates with four. And for every way to place the strict gates: whether each gate has a strict gate
   that shares no digest with it, and the largest bound.
4. The owner: the exact count for one pool (chain_owner_exact) and the two bounds for two banks
   (chain_banked_owner_le, chain_banked_owner_ge), and their setup conditions tested on the locks that
   gate_pool_lock.py builds.
5. The figures of multisig/research/scripts/gate_half_chain.py beside these.

What is proved in Lean is the formula. The numbers here are computed in Python from it.

    python3 chain_bound.py              # seconds, no node
"""
import itertools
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

R_HALF = 0x3b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63
K_HALF = (N + 1) // 2


def der_len(v):
    """The bytes of a number in a signature."""
    return (v.bit_length() + 8) // 8


def parts(cap, rlen, neglen):
    """bound.parts for a first number of rlen bytes whose negative n - r0 has neglen bytes: L, the chance of the
    construction's T, the bound on the other signatures of the opening's type, and on those of the other types."""
    L = 2 ** (8 * (cap - 7 - rlen) - 1) - 1
    room = cap - 7
    w_all = sum(eq(lr) * le(room - lr) for lr in range(1, 34))
    w_low = sum(below(FP - N, lr) * le(room - lr) for lr in range(1, 34))
    lam2 = 4 * (w_all - w_low) + 16 * w_low
    opposite = 4 * (N - 1) * le(room - neglen)
    return L, Fraction(4 * L, N), Fraction(4 * (lam2 + opposite), N * N), (TYPES - 1) * Fraction(4 * lam2, N * N)


def forced(cap, rlen):
    return parts(cap, rlen, 33)[1]


def others(cap, rlen):
    _, _, same, other = parts(cap, rlen, 33)
    return same + other


def upper(cap, rlen):
    return forced(cap, rlen) + others(cap, rlen)


def product(xs):
    out = Fraction(1)
    for x in xs: out *= x
    return out


def chain_bound(caps, rlen):
    """chain_party_gates for gates that ask `caps`, in the order of the script: (first part, second part, whether
    every gate has a strict gate that shares no digest with it). far i is the gate at distance two or more with the
    smallest whole chance."""
    g = len(caps)
    p = [forced(c, rlen) for c in caps]
    b = [others(c, rlen) for c in caps]
    first = factorial(g) * product(p)
    second, strict_far = Fraction(0), True
    for i in range(g):
        far = [j for j in range(g) if abs(i - j) >= 2]
        if not far: return first, None, False
        j = min(far, key=lambda j: p[j] + b[j])
        strict_far &= caps[j] == min(caps)
        second += g * (g - 1) * b[i] * (p[j] + b[j])
    return first, second, strict_far


def main():
    bad = []
    def check(name, ok):
        if not ok: bad.append(name); print('   NOT AS EXPECTED: ' + name)

    assert all(parts(c, 30, 33) == bound.parts(c)[:3] + (bound.parts(c)[4],) for c in (67, 68))
    assert K_HALF * 2 % N == 1 and der_len(R_HALF) == 21 and der_len(N - R_HALF) == 33 and R_HALF >= FP - N
    print('1. A gate, one opening and one pair of digests. First number of 30 bytes at 67 and 68 bytes, of 21 bytes at 58 and 59.')
    print(f"   {'length':>6} {'first number':>12} {'limit L':>11} {'the construction':>17} {'others, same type':>18} {'others, other types':>20} {'others':>10} {'upper bound':>12}")
    for cap, rlen in ((67, 30), (68, 30), (58, 21), (59, 21)):
        L, intended, same, other = parts(cap, rlen, 33)
        print(f"   {cap:6} {rlen:9} by {'2^%.2f' % log2(L):>11} {'2^%.3f' % lg(intended):>17} {'2^%.3f' % lg(same):>18} {'2^%.3f' % lg(other):>20} "
              f"{'2^%.3f' % lg(same + other):>10} {'2^%.4f' % lg(intended + same + other):>12}")
    check('the limits of 58 and 59 bytes with 21 are those of 67 and 68 with 30', parts(58, 21, 33)[0] == parts(67, 30, 33)[0] and parts(59, 21, 33)[0] == parts(68, 30, 33)[0])
    print('   The limits and so the chances of the construction are the same (lenBoundW_21_58, lenBoundW_21_59). The others fall from')
    print(f"   2^{lg(others(67, 30)):.2f} and 2^{lg(others(68, 30)):.2f} to 2^{lg(others(58, 21)):.2f} and 2^{lg(others(59, 21)):.2f}: a signature with another first number has nine bytes less for its two numbers.")
    check('others at 58 bytes: 2^-90.20', abs(lg(others(58, 21)) + 90.197) < 0.002)
    check('others at 59 bytes: 2^-82.30', abs(lg(others(59, 21)) + 82.304) < 0.002)

    print('\n2. Digests of their own for every gate: g! times the product of the upper bounds (pool_party_le). Eight gates.')
    print(f"   {'strict gates':>12} {'30 bytes, 67 and 68':>20} {'21 bytes, 58 and 59':>20}")
    for s in (3, 4, 5, 6):
        old = factorial(8) * upper(67, 30) ** s * upper(68, 30) ** (8 - s)
        new = factorial(8) * upper(58, 21) ** s * upper(59, 21) ** (8 - s)
        print(f"   {s:12} {'2^%.2f' % lg(old):>20} {'2^%.2f' % lg(new):>20}")
    own5 = factorial(8) * upper(58, 21) ** 5 * upper(59, 21) ** 3
    check('five strict and three loose gates with digests of their own: 2^-80.70', abs(lg(own5) + 80.70) < 0.005)
    print("   Today's reference and candidate have five strict gates: 2^-80.29 with 30 bytes, 2^%.2f with 21." % lg(own5))

    print('\n3. The chain (chain_party_gates): g! prod p_i + sum_i g (g - 1) b_i (p_far(i) + b_far(i)). Strict gates first, as built.')
    print(f"   {'layout':44} {'first part':>11} {'second part':>12} {'together':>10} {'mean tries at least':>20}")
    rows = {}
    for name, caps, rlen in (('eight gates, 5 strict and 3 loose, 21 bytes', [58] * 5 + [59] * 3, 21),
                             ('ten gates, 4 strict and 6 loose, 21 bytes', [58] * 4 + [59] * 6, 21),
                             ('eight gates, 5 strict and 3 loose, 30 bytes', [67] * 5 + [68] * 3, 30),
                             ('ten gates, 4 strict and 6 loose, 30 bytes', [67] * 4 + [68] * 6, 30)):
        first, second, strict_far = chain_bound(caps, rlen)
        rows[name] = first + second
        print(f"   {name:44} {'2^%.2f' % lg(first):>11} {'2^%.2f' % lg(second):>12} {'2^%.2f' % lg(first + second):>10} {'2^%.2f' % -lg(first + second):>20}"
              + ('' if strict_far else '   a gate without a strict gate apart'))
    e8, e10 = rows['eight gates, 5 strict and 3 loose, 21 bytes'], rows['ten gates, 4 strict and 6 loose, 21 bytes']
    check('eight gates: 2^-80.70', abs(lg(e8) + 80.70) < 0.005)
    check('ten gates: 2^-80.20', abs(lg(e10) + 80.20) < 0.006)
    print('   With 30 bytes the second part is the larger one by far: the chain needs the short first number.')
    print('   For q tries the bound is q times this (chain_party_tries).')
    for g, t in ((8, 5), (10, 4)):
        worst, all_far, n_arr = Fraction(0), True, 0
        for strict in itertools.combinations(range(g), t):
            caps = [58 if i in strict else 59 for i in range(g)]
            first, second, strict_far = chain_bound(caps, 21)
            worst = max(worst, first + second); all_far &= strict_far; n_arr += 1
        print(f"   {g} gates with {t} strict, every one of the {n_arr} ways to place the strict gates: each gate has a strict gate that shares no digest with it: "
              f"{'yes' if all_far else 'NO'}; the largest bound 2^{lg(worst):.2f}")
        check(f'{g} gates: a strict gate apart in every arrangement', all_far)

    print('\n4. The owner, one scalar, exact lengths. A gate passes with one given opening with chance '
          f"2^{lg(Fraction(4 * (parts(59, 21, 33)[0] - parts(58, 21, 33)[0]), N)):.3f} at 59 bytes, 2^{lg(Fraction(4 * (parts(58, 21, 33)[0] - parts(57, 21, 33)[0]), N)):.3f} at 58.")
    q = {c: Fraction(4 * (parts(c, 21, 33)[0] - parts(c - 1, 21, 33)[0]), N) for c in (58, 59)}
    owner = {}
    def one_pool(name, P, g, s):
        ch = perm(P, g) * q[58] ** s * q[59] ** (g - s)
        owner[name] = (ch, ch)
        print(f"   {name:58} {P:3} openings, {g:2} gates, {s} strict: exactly 2^{lg(ch):.3f}, mean tries 2^{-lg(ch):.2f}   [chain_owner_exact]")
    def two_banks(name, C, B, g, s, thm):
        M = C + B
        one = q[58] ** s * q[59] ** (g - s)
        hi = 2 * perm(M, g) * one
        lo = (2 * perm(M, g) - perm(C, s) * perm(M - s, g - s)) * one
        owner[name] = (lo, hi)
        print(f"   {name:58} {C} common and two banks of {B}, {g} gates, {s} strict: between 2^{lg(lo):.3f} and 2^{lg(hi):.3f}, mean tries 2^{-lg(hi):.2f} to 2^{-lg(lo):.2f}   [{thm}]")
    two_banks('chain eight', 98, 29, 8, 5, 'chain_banked_owner_ge, _le')
    one_pool('chain ten', 88, 10, 4)
    one_pool('chain ten, every clamp', 70, 10, 4)
    two_banks('half reference: the reference, 21 bytes, own digests', 76, 40, 8, 5, 'banked_owner_ge, _le')
    two_banks('half candidate: the candidate, 21 bytes, own digests', 98, 29, 8, 5, 'banked_owner_ge, _le')
    print('   The ways through one bank with common openings at the s strict gates, C (C-1) .. (C-s+1) times (M-s) .. (M-g+1), are a count in Python.')

    print('\n   The setup conditions, tested on the locks that gate_pool_lock.py builds, at their targets:')
    import gate_pool_lock
    for name in gate_pool_lock.NEW_POOLS:
        lock = gate_pool_lock.build_pool(name, gate_pool_lock.caps_for(name, 'target'), label='chain bound')
        L, Ls = lock.bnd(59), lock.bnd(58)
        check(f'{name}: the limits of the lock are those of part 1', L == parts(59, 21, 33)[0] and Ls == parts(58, 21, 33)[0])
        arms = [sorted(lock.s0[j] for j in lock.active(arm)) for arm in ((0, 1) if lock.banks else (None,))]
        in_range = all(L < v and 2 * v + 2 * L < N for v in lock.s0)                                 # InRange at the loose limit, so at every limit
        apart = all(b - a > 2 * L for arm in arms for a, b in zip(arm, arm[1:]))                     # Apart at the loose limit, within an arm
        both = sorted(set(v for arm in arms for v in arm))
        across = all(b - a > 2 * Ls for a, b in zip(both, both[1:]))                                 # Apart at the strict limit, across the banks
        firsts = set(lock.r) == {R_HALF} and set(lock.k) == {K_HALF}
        print(f"   {name:24} {len(lock.s0):3} openings, {len(arms[0]):3} on the stack. All on the scalar (n + 1) / 2 and its first number: {'yes' if firsts else 'NO'}. "
              f"In range at 59 bytes: {'yes' if in_range else 'NO'}. More than 2L apart at 59 bytes{' within each arm' if lock.banks else ''}: {'yes' if apart else 'NO'}."
              + (f" More than 2L apart at 58 bytes across both banks: {'yes' if across else 'NO'}." if lock.banks else ''))
        check(f'{name}: setup conditions', firsts and in_range and apart and across)

    print('\n5. Beside gate_half_chain.py, as gate_pool_lock.py reads it.')
    print(f"   {'layout':24} {'party, here':>12} {'half_chain':>11} {'owner: most tries, here':>24} {'half_chain':>11}")
    party = {'half reference': own5, 'half candidate': own5, 'chain eight': e8, 'chain ten': e10, 'chain ten, every clamp': e10}
    for name in gate_pool_lock.NEW_POOLS:
        _, _, howner, hbound = gate_pool_lock.half_chain_figures(name)
        key = [k for k in owner if k.startswith(name + ':') or k == name][0]
        most = -lg(owner[key][0])
        print(f"   {name:24} {'2^%.2f' % lg(party[name]):>12} {'2^-%.2f' % hbound:>11} {'2^%.2f' % most:>24} {'2^%.2f' % howner:>11}")
        check(f'{name}: the owner as gate_half_chain.py counts', abs(most - howner) < 0.02)
        check(f'{name}: the party as gate_half_chain.py counts', abs(-lg(party[name]) - hbound) < 0.02)
    print('   gate_half_chain.py gives ten gates as 2^-80.21, the first part alone. With the second part it is 2^%.2f.' % lg(e10))
    print('FAILED' if bad else 'all checks passed')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
