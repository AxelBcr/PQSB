#!/usr/bin/env python3
"""
pool_count_check.py: what the pool's count of the stack holds, on an unmodified Bitcoin Core.

The pool of multisig/research/gate-private-choices.md, section 7i, as gate_choice_research.PoolLock builds it:
every family of openings stands in the script once, behind an OP_IF, and the witness gives a flag for each family.
After the families, `OP_DEPTH <d> OP_EQUALVERIFY` is meant to ask that exactly three families were pushed.

It asks that the stack has d items. The witness sets how many items it brings, so a witness with one flag less and
twelve items more has d items too, and the twelve items stand where the hashes of a family would. The membership
test of the first pooled gate then reads hashes that the witness supplied. gate-proof/lean/GateProof/PoolScript.lean
proves this reading of the script as built (`poolBuilt_from_any`), and that the count in front of the families
holds the number of families (`poolSelect_from_any`, `pool_exact_families`).

This script shows both on a local test network, with one spend of the owner and nothing forged:

1. As built. The owner's spend is accepted. The same transaction and signatures, with the flag of the lowest
   family cleared and that family's twelve hashes given as witness items, is accepted too. So is the same with all
   three flags cleared and the 36 hashes given.
2. With the count moved in front of the families (`OP_DEPTH <d - 36> OP_EQUALVERIFY` after the flags have gone to
   the alt stack, the same two operations): the owner's spend is accepted, and both changed witnesses are refused,
   as are one family more and one family less.

    BITCOIN_BIN=/path/to/bitcoin/bin python3 pool_count_check.py        # about 3 min
"""
import copy
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
import gate_choice_research as research  # noqa: E402
from gate_choice_research import OP_DEPTH, OP_TOALTSTACK, PoolLock  # noqa: E402
from banked_pick import selectors  # noqa: E402
from p2wsh_reveal import OP_EQUALVERIFY, OP_IF, Node, count_ops, hash160, push_num, spend  # noqa: E402
from gate_lock import OP_FROMALTSTACK  # noqa: E402
from secp256k1 import encode_der_sig  # noqa: E402


def depth(lock):
    """The number of items that PoolLock.build counts: the last signature, an opening and an index for each pooled
    gate, the items of the pooled gates, and the hashes of as many families as there are pooled gates."""
    pooled = lock.gates - 1
    return 1 + 2 * pooled + sum(lock.gate_item_count(g) for g in range(1, lock.gates)) + pooled * lock.size


def count_in_front(lock):
    """The same lock with the count of the stack in front of the families: the witness's items are counted before
    any family is pushed. The same two operations; every separator stays at its place."""
    d, pooled = depth(lock), lock.gates - 1
    old = bytes([OP_DEPTH]) + push_num(d) + bytes([OP_EQUALVERIFY])
    new = bytes([OP_DEPTH]) + push_num(d - pooled * lock.size) + bytes([OP_EQUALVERIFY])
    flags = bytes([OP_TOALTSTACK]) * lock.families + bytes([OP_FROMALTSTACK, OP_IF])
    s = lock.script
    if s.count(old) != 1 or s.count(flags) != 1 or len(old) != len(new): raise ValueError('the script is not laid out as expected')
    at = s.index(flags) + lock.families
    if s.index(old) < at: raise ValueError('the script is not laid out as expected')
    fixed = copy.copy(lock)
    fixed.script = s[:at] + new + s[at:].replace(old, b'', 1)
    return fixed


def has_count_in_front(lock):
    """PoolLock itself builds the count in front of the families. Then there is no script as built to show."""
    pooled = lock.gates - 1
    front = bytes([OP_DEPTH]) + push_num(depth(lock) - pooled * lock.size) + bytes([OP_EQUALVERIFY])
    return bytes([OP_TOALTSTACK]) * lock.families + front + bytes([OP_FROMALTSTACK, OP_IF]) in lock.script


def supplied(lock, tx, picks, fams, sched, cleared):
    """The owner's witness with the flags of the `cleared` lowest families of the spend cleared, and the hashes of
    those families given as witness items under the flags, in the order in which the script would push them."""
    items = lock.witness(tx, picks, fams, sched, flags=fams[cleared:])
    bank, c0 = picks[0][2], lock.choices[0][1]
    top = (0 if c0 == 1 else 1 + (2 if c0 >= 3 else 1)) + 5 + len(selectors(bank, lock.first.tables[0][0]))     # gate 1's items
    top += (1 + len(selectors(sched, len(lock.schedules)))) if lock.schedules else 0
    at = len(items) - top - lock.families
    own = [hash160(encode_der_sig(lock.fam_r[f], s, 1)) for f in fams[:cleared] for s in lock.fam_s0[f]]
    return items[:at] + own + items[at:]


def main():
    S3 = lambda lo, hi: [tuple(hi if h == 0 or h != g else lo for h in range(4)) for g in (1, 2, 3)]
    fams_n, size, ch = 9, 12, ((2, 2), (2, 2), (2, 1))                     # the best pool that fits 201 operations (the note, 7i)
    built = PoolLock('pool twin', (2, 16), fams_n, size, [(1, 1)] + list(ch), schedules=S3(67, 68))      # the twin that section 7i spent
    if has_count_in_front(built):
        print('PoolLock builds the count in front of the families since. Part 1, the script as it was built before, is not run.')
        cases = (('2. The count in front of the families', built, False),)
    else:
        cases = (('1. The script as built', built, True), ('2. The count in front of the families', count_in_front(built), False))
    failed = []
    def check(name, ok, detail=''):
        print(f"   {'ok  ' if ok else 'FAIL'} {name}" + (f' ({detail})' if detail else ''))
        if not ok: failed.append(name)
    node = Node()
    try:
        for title, lock, want in cases:
            print(f'{title}: {len(lock.script):,} bytes, {count_ops(lock.script)} operations')
            coins, _ = node.fund([lock.script])
            tx = spend([coins[0]], [lock.script], [[]])
            picks, fams, sched, tries = lock.solve(tx)
            def block_valid(items):
                tx.wit[0] = list(items) + [lock.script]
                r = node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)       # submit false: the block is checked and not kept
                return 'hash' in r
            word = lambda ok: 'valid' if ok else 'refused'
            for name, items, expect in (
                    (f'the same transaction, the flag of family {fams[0]} cleared and its {size} hashes given by the witness', supplied(lock, tx, picks, fams, sched, 1), want),
                    (f'the same, all three flags cleared and the {3 * size} hashes given by the witness', supplied(lock, tx, picks, fams, sched, 3), want),
                    ('one family more pushed', lock.witness(tx, picks, fams, sched, flags=fams + [min(set(range(fams_n)) - set(fams))]), False),
                    ('one family less pushed', lock.witness(tx, picks, fams, sched, flags=fams[1:]), False),
                    (f"the owner's spend, families {fams}, found after {tries} tries", lock.witness(tx, picks, fams, sched), True)):
                got = block_valid(items)
                check(f'{name}: {word(got)}', got == expect, '' if got == expect else f'expected {word(expect)}')
    finally:
        node.stop()
    print('FAILED' if failed else 'all checks passed')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
