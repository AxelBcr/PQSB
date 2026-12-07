#!/usr/bin/env python3
"""
p2wsh_levels.py: the P2WSH lock without a clamp, as qsb2/p2wsh.py builds it, for the checks of gate-proof/check/.

The builder lives on the branch pqai-btc-main of this repository, which has another tree. It is read from a separate
worktree of that branch and is not copied here. Point QSB2_TREE at that worktree:

    git fetch origin pqai-btc-main
    git worktree add ../qsb2-tree 44d80c3fff0152b5ef381e70dfbad58ad4848471
    export QSB2_TREE=$PWD/../qsb2-tree

BUILDER_COMMIT is the commit whose qsb2/p2wsh.py and qsb2/script.py built the bytes in the ChainNoClamp*.lean files. A
worktree at another commit is used only if those two files are the same as there; builder() says so.

Test locks are built from a public label, as chain_instance.py builds chain ten: the secrets follow from the label,
so they are test locks, never to be funded on any network but regtest. Lock.generate draws its secrets from the
operating system; test_lock draws them the same way from a generator seeded with the label.
"""
import hashlib
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUILDER_COMMIT = '44d80c3fff0152b5ef381e70dfbad58ad4848471'
BUILDER_FILES = ('qsb2/p2wsh.py', 'qsb2/script.py', 'qsb2/predicate.py', 'qsb2/ecc.py')
LABEL = 'p2wsh no clamp check'
LEVELS = (64, 68, 72, 76, 80, 84, 88, 92)


def tree():
    t = os.environ.get('QSB2_TREE')
    if not t or not os.path.exists(os.path.join(t, 'qsb2', 'p2wsh.py')):
        sys.exit('QSB2_TREE is not set to a worktree of the branch pqai-btc-main (see gate-proof/check/p2wsh_levels.py)')
    return os.path.abspath(t)


def builder():
    """The modules of the builder, and a line that says which commit they are."""
    t = tree()
    if t not in sys.path: sys.path.insert(0, t)
    from qsb2 import p2wsh, predicate, script  # noqa: F401
    head = subprocess.run(['git', '-C', t, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    same = subprocess.run(['git', '-C', t, 'diff', '--quiet', BUILDER_COMMIT, '--', *BUILDER_FILES]).returncode == 0
    if not same:
        sys.exit(f'{t}: {", ".join(BUILDER_FILES)} differ from commit {BUILDER_COMMIT[:7]}, which built the recorded bytes')
    note = f'qsb2/p2wsh.py of commit {BUILDER_COMMIT[:7]}' + ('' if head == BUILDER_COMMIT else
                                                               f' (read from a worktree at {head[:7]}, the same files)')
    return p2wsh, note


def test_lock(limits, n, label=LABEL):
    """A lock of p2wsh.py without a clamp, its secrets drawn as Lock.generate draws them, from a generator seeded
    with a public label."""
    p2wsh, _ = builder()
    from qsb2 import predicate as pr
    N = p2wsh.N
    rng = random.Random(hashlib.sha256(f'{label} {list(limits)} {n}'.encode()).digest())
    L = pr.bounds(max(limits))[1]
    lo, hi = L + 1, (N - 1) // 2 - L
    width = (hi - lo + 1) // n
    spread = width - 2 * L - 1
    cells = list(range(n)); rng.shuffle(cells)
    scalars = [lo + c * width + rng.randrange(spread) for c in cells]
    return p2wsh.Lock(scalars, 1 + rng.randrange(N - 1), tuple(limits), clamp=False)


def level_lock(bits, test=False, label=LABEL):
    """The lock of level `bits` (p2wsh.LEVELS): its lengths and number of commitments. test=True puts every gate at
    59 bytes, which a search in Python passes in seconds."""
    p2wsh, _ = builder()
    limits, n = p2wsh.LEVELS[bits]
    return test_lock((59,) * len(limits) if test else limits, n, label)


def describe(script):
    """(pool in the order of the script, gates as lengths, key) of a script of p2wsh.py without a clamp, read from the
    bytes alone, and checked to be in that form: pushes of 20 bytes, then for pick i <n + 3 i> OP_ROLL OP_ROLL
    <n + 3 i + 1> OP_PICK OP_HASH160 OP_EQUALVERIFY, no OP_MIN, one separator in each gate."""
    sys.path.insert(0, HERE)
    from chain_instance import tokens
    t = tokens(script)
    pool = []
    for o, d in t:
        if o != 20: break
        pool.append(d)
    n = len(pool)
    caps = [t[j + 1][1][0] for j in range(len(t)) if t[j][0] == 0x82]
    if any(o == 0xa3 for o, _ in t): raise ValueError('an OP_MIN: not the lock without a clamp')
    if sum(1 for o, _ in t if o == 0xab) != len(caps): raise ValueError('not one separator in each gate')
    num = lambda d: int.from_bytes(d, 'little')
    at = n
    for i in range(len(caps)):
        (o1, d1), (o2, _), (o3, _), (o4, d4), (o5, _), (o6, _), (o7, _) = t[at:at + 7]
        if not (num(d1) == n + 3 * i and o2 == o3 == 0x7a and num(d4) == n + 3 * i + 1 and (o5, o6, o7) == (0x79, 0xa9, 0x88)):
            raise ValueError(f'pick {i} is not in the layout of p2wsh.py')
        at += 7
    key = [d for o, d in t if d is not None][-1]
    return pool, caps, key


def adapter(tx, nin, amount):
    """An object with the bip143_digest of qsb2.tx, over a transaction of p2wsh_reveal.py, type ALL. p2wsh.Lock
    takes the digests through it."""
    import gate_rules_check as rules

    class A:
        def bip143_digest(self, index, code, amt):
            head, tail = rules.sighash(tx, nin, code, amount, 1)
            return int.from_bytes(rules.sha256d(head + tail), 'big')
    return A()
