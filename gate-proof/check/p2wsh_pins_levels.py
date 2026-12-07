#!/usr/bin/env python3
"""
p2wsh_pins_levels.py: the P2WSH lock with pins, as qsb2/p2wsh_pins.py builds it, for the checks of gate-proof/check/.

The builder lives on the branch pqai-btc-pins of this repository, which has another tree. It is read from a separate
worktree of that branch and is not copied here. Point QSB2_PINS_TREE at that worktree:

    git fetch origin pqai-btc-pins
    git worktree add ../qsb2-pins-tree 36660a8b5b119dedfb377060fb1b95193166221e
    export QSB2_PINS_TREE=$PWD/../qsb2-pins-tree

It is a variable of its own, not QSB2_TREE of p2wsh_levels.py: on pqai-btc-pins qsb2/p2wsh.py differs from the commit
that built the bytes of ChainNoClamp*.lean, and p2wsh_levels.py refuses a tree whose builder differs. BUILDER_COMMIT
here is the commit whose files the checks read; a worktree at another commit is used only if those files are the same
as there.

The bytes of PinLevel80.lean and PinLevel88.lean were built at fe0ffbb (FIRST_COMMIT). Between fe0ffbb and 36660a8 the
builder's files differ in qsb2/p2wsh_pins.py alone: six more LEVELS (2dc8be6) and a witness refused over the cutoff
(78df852). `script_of` and the drawing of a test lock are unchanged, and chain_instance.py --pins --check compares the
two files with what 36660a8 builds, byte for byte. LEVELS here are the eight of p2wsh_pins.LEVELS and the layout of the
paper's third SegWit profile, PinLock.generate((54,) + (59,) * 7, 110, 4), which is not in LEVELS (EXTRA, named 91 for
its bound 2^-91.42).

Test locks are built from a public label: the secrets follow from it, so they are test locks, never to be funded
anywhere but on a throwaway regtest node.
"""
import hashlib
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUILDER_COMMIT = '36660a8b5b119dedfb377060fb1b95193166221e'
FIRST_COMMIT = 'fe0ffbbad23432976d5b9f196e2d8af60e41c8ed'   # built the bytes of PinLevel80.lean and PinLevel88.lean
BUILDER_FILES = ('qsb2/p2wsh_pins.py', 'qsb2/p2wsh.py', 'qsb2/script.py', 'qsb2/predicate.py', 'qsb2/ecc.py')
LABEL = 'p2wsh pins check'
LEVELS = (64, 72, 77, 79, 80, 85, 87, 88, 93, 95, 91)
# Layouts not in p2wsh_pins.LEVELS at BUILDER_COMMIT, built with the same script_of through PinLock.generate: the paper's
# third SegWit profile (91), and the levels of the PQSB repository's builder (EspressoSystems/PQSB,
# pqai-btc-everything/implementation-app) that this branch lacks or has with another layout. At 95 both builders name a
# level of the same bound, signer's tries and script size; the PQSB repository's layout is the one kept.
EXTRA = {
    91: ((54,) + (59,) * 7, 110, 4),
    64: ((58,) + (59,) * 8, 79, 4),
    72: ((57,) + (59,) * 8, 79, 4),
    95: ((55, 58) + (59,) * 6, 88, 6),
}
EXTRA_WHAT = {
    91: "The layout of the paper's third SegWit profile (bound 2^-91.42)",
    64: 'Level 64 of the PQSB repository',
    72: 'Level 72 of the PQSB repository',
    95: 'Level 95 of the PQSB repository',
}
LEVEL_COMMIT = {80: FIRST_COMMIT, 88: FIRST_COMMIT}   # the commit named in a PinLevel file; BUILDER_COMMIT otherwise


def tree():
    t = os.environ.get('QSB2_PINS_TREE')
    if not t or not os.path.exists(os.path.join(t, 'qsb2', 'p2wsh_pins.py')):
        sys.exit('QSB2_PINS_TREE is not set to a worktree of the branch pqai-btc-pins (see gate-proof/check/p2wsh_pins_levels.py)')
    return os.path.abspath(t)


def builder():
    """The module p2wsh_pins of the builder, and a line that says which commit it is."""
    t = tree()
    if t not in sys.path: sys.path.insert(0, t)
    from qsb2 import p2wsh_pins
    head = subprocess.run(['git', '-C', t, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    same = subprocess.run(['git', '-C', t, 'diff', '--quiet', BUILDER_COMMIT, '--', *BUILDER_FILES]).returncode == 0
    if not same:
        sys.exit(f'{t}: {", ".join(BUILDER_FILES)} differ from commit {BUILDER_COMMIT[:7]}, which the checks read')
    note = f'qsb2/p2wsh_pins.py of commit {BUILDER_COMMIT[:7]}' + ('' if head == BUILDER_COMMIT else
                                                                    f' (read from a worktree at {head[:7]}, the same files)')
    return p2wsh_pins, note


def test_lock(limits, n, k, label=LABEL):
    """A PinLock, its secrets drawn as Lock.generate draws them, from a generator seeded with a public label."""
    pins, _ = builder()
    from qsb2 import predicate as pr
    N = pins.p2wsh.N
    rng = random.Random(hashlib.sha256(f'{label} {list(limits)} {n} {k}'.encode()).digest())
    L = pr.bounds(max(limits))[1]
    lo, hi = L + 1, (N - 1) // 2 - L
    width = (hi - lo + 1) // n
    spread = width - 2 * L - 1
    cells = list(range(n)); rng.shuffle(cells)
    scalars = [lo + c * width + rng.randrange(spread) for c in cells]
    return pins.PinLock(scalars, 1 + rng.randrange(N - 1), tuple(limits), k)


def level_lock(bits, test=False, label=LABEL):
    """The lock of level `bits` (p2wsh_pins.LEVELS); test=True puts every position at 59 bytes."""
    pins, _ = builder()
    limits, n, k = EXTRA[bits] if bits in EXTRA else pins.LEVELS[bits]
    return test_lock((59,) * len(limits) if test else limits, n, k, label)


def describe(script):
    """(pool in the order of the script, k, lengths of the gates, key), read from the bytes alone: pushes of 20 bytes,
    then the picks, the pinned ones with OP_RIPEMD160, then the gates with one OP_SIZE each."""
    sys.path.insert(0, HERE)
    from chain_instance import tokens
    t = tokens(script)
    pool = []
    for o, d in t:
        if o != 20: break
        pool.append(d)
    caps = [t[j + 1][1][0] for j in range(len(t)) if t[j][0] == 0x82]
    k = sum(1 for o, _ in t if o == 0xa6)
    if any(o == 0xa3 for o, _ in t): raise ValueError('an OP_MIN: not the lock with pins')
    if sum(1 for o, _ in t if o == 0xab) != len(caps): raise ValueError('not one separator in each gate')
    key = [d for o, d in t if d is not None][-1]
    return pool, k, caps, key


def spec(script, near=False):
    """The lock as one line for XEmitCheck.lean, with its bytes for the parser."""
    pool, k, caps, key = describe(script)
    w = ['pinnear' if near else 'pinlock', str(len(pool))] + [c.hex() for c in pool] + [str(k), str(len(caps))]
    for c in caps: w += ['0', str(c)]
    return ' '.join(w + [key.hex(), script.hex()])
