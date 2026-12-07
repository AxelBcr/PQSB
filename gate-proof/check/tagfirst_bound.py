#!/usr/bin/env python3
"""
tagfirst_bound.py: the candidate with tags over groups (research/tagfirst/README.md on the branch pqai-btc-tagfirst),
the bound for a party with one spend as numbers, for gate-proof/lean/GateProof/TagFirstChance.lean.

chain_party_tag_first proves, for a spend that leaves A arrangements (tarrangements, claim 2),

    A prod p_i  +  sum_{l < h} (h)_(l+1) (prod_{j<l} p_j) b_l,

with p_i and b_i as in noclamp_bound.py (a first number of 21 bytes). For q tries, q times this
(chain_party_tag_first_tries). The README of the candidate quotes the first term alone; this puts the second beside it.

What stays computed, not proved: the share of draws that the signer keeps (32.2% with A = 1 for eight positions, 13.8%
with A <= 3 for nine; the README's own runs give 32.5% and 14.2%), the head start, and the signer's tries. They are
counts and simulations of count.cc and isolve.py, read here from the README, not recomputed.

    python3 tagfirst_bound.py      # seconds, no node
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from math import perm  # noqa: E402
from chain_bound import lg, product  # noqa: E402
from noclamp_bound import forced, others  # noqa: E402

ROWS = (   # layout, lengths of T, the cap on A, the README's first term
    ('8 positions, 113, AlBllCllllf 232', (56,) + (59,) * 7, 1, -80.00),
    ('8 positions, 113, AlBllCllllf 232', (55,) + (59,) * 7, 1, -88.00),
    ('8 positions, 113, AlBllCllllf 232', (54,) + (59,) * 7, 1, -96.00),
    ('8 positions, 113, AlBllCllllf 232', (53,) + (59,) * 7, 1, -104.00),
    ('9 positions, 82, AllBllClflll 324', (55,) + (59,) * 8, 3, -93.42),
    ('9 positions, 82, AllBllClflll 324', (54,) + (59,) * 8, 5, -100.68),
    ('9 positions, 82, AllBllClflll 324', (54,) + (59,) * 8, 3, -101.42),
)


def main():
    bad = []
    print('The bound of chain_party_tag_first for a spend that leaves A arrangements, A at the cap (a try).')
    print(f"   {'layout':36} {'lengths':14} {'A':>2} {'first':>9} {'second':>10} {'together':>9} {'README first':>12}")
    for name, caps, A, quoted in ROWS:
        h = len(caps)
        p, b = [forced(c) for c in caps], [others(c) for c in caps]
        first = A * product(p)
        second = sum(perm(h, l + 1) * product(p[:l]) * b[l] for l in range(h))
        lengths = f'{caps[0]}, {h - 1} x 59'
        print(f"   {name:36} {lengths:14} {A:2} {'2^%.2f' % lg(first):>9} {'2^%.2f' % lg(second):>10} "
              f"{'2^%.2f' % lg(first + second):>9} {'2^%.2f' % quoted:>12}")
        if round(lg(first), 2) != quoted: bad.append(f'{name} {caps[0]}: the first term is not the README figure')
        if not second < first / 2 ** 15: bad.append(f'{name} {caps[0]}: the second part is not 15 bits below the first')
    print('   The first terms are the README figures. The second part, which the README leaves out, is 17 bits or more below')
    print('   the first at every row, so the whole bound rounds to the first term.')
    print('FAILED' if bad else 'all checks passed')
    for x in bad: print('   ' + x)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
