#!/usr/bin/env python3
"""
tagfirst_levels.py: the candidate with tags over groups, checked first, interleaved, as research/tagfirst/ilock.py
builds it, for the checks of gate-proof/check/.

The candidate lives on the branch pqai-btc-tagfirst of this repository, which has another tree. It is read from a
separate worktree of that branch and is not copied here. Point QSB2_TAGFIRST_TREE at that worktree:

    git fetch origin pqai-btc-tagfirst
    git worktree add ../qsb2-tagfirst-tree 33dbd7be5d9169a518f1ad716c433c0f167bfab1
    export QSB2_TAGFIRST_TREE=$PWD/../qsb2-tagfirst-tree

BUILDER_COMMIT is the commit whose files built the bytes of TagLevel8.lean and TagLevel9.lean; a worktree at another
commit is used only if those files are the same as there.

Test locks are built from a public label: the secrets follow from it, so they are test locks, never to be funded
anywhere but on a throwaway regtest node.
"""
import hashlib
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUILDER_COMMIT = '33dbd7be5d9169a518f1ad716c433c0f167bfab1'
BUILDER_FILES = ('research/tagfirst/ilock.py', 'research/tagfirst/isolve.py', 'research/tagfirst/irun.py',
                 'research/tagfirst/count.cc', 'qsb2/p2wsh.py', 'qsb2/script.py', 'qsb2/predicate.py', 'qsb2/ecc.py')
LABEL = 'tagfirst check'
# name: (schedule, joins, commitments, lengths of T by position, the most arrangements a published spend may leave)
LAYOUTS = {
    8: ('AlBllCllllf', '232', 113, (56,) + (59,) * 7, 1),
    9: ('AllBllClflll', '324', 82, (55,) + (59,) * 8, 3),
}


def tree():
    t = os.environ.get('QSB2_TAGFIRST_TREE')
    if not t or not os.path.exists(os.path.join(t, 'research', 'tagfirst', 'ilock.py')):
        sys.exit('QSB2_TAGFIRST_TREE is not set to a worktree of the branch pqai-btc-tagfirst (see gate-proof/check/tagfirst_levels.py)')
    return os.path.abspath(t)


def modules():
    """The modules ilock, isolve and irun of the candidate, and a line that says which commit they are."""
    t = tree()
    for p in (t, os.path.join(t, 'research', 'tagfirst')):
        if p not in sys.path: sys.path.insert(0, p)
    import ilock
    import isolve
    import irun
    head = subprocess.run(['git', '-C', t, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    same = subprocess.run(['git', '-C', t, 'diff', '--quiet', BUILDER_COMMIT, '--', *BUILDER_FILES]).returncode == 0
    if not same:
        sys.exit(f'{t}: {", ".join(BUILDER_FILES)} differ from commit {BUILDER_COMMIT[:7]}, which built the recorded bytes')
    note = f'research/tagfirst/ilock.py of commit {BUILDER_COMMIT[:7]}' + ('' if head == BUILDER_COMMIT else
                                                                            f' (read from a worktree at {head[:7]}, the same files)')
    return (ilock, isolve, irun), note


def test_lock(limits, n, sched, sizes, cutoff, label=LABEL):
    """An ILock of irun.py, its secrets drawn as p2wsh.Lock.generate draws them, from a generator seeded with a public
    label."""
    (ilock, isolve, irun), _ = modules()
    from qsb2 import predicate as pr, p2wsh
    N = p2wsh.N
    rng = random.Random(hashlib.sha256(f'{label} {sched} {sizes} {list(limits)} {n} {cutoff}'.encode()).digest())
    L = pr.bounds(max(limits))[1]
    lo, hi = L + 1, (N - 1) // 2 - L
    width = (hi - lo + 1) // n
    spread = width - 2 * L - 1
    cells = list(range(n)); rng.shuffle(cells)
    scalars = [lo + c * width + rng.randrange(spread) for c in cells]
    return irun.ILock(scalars, 1 + rng.randrange(N - 1), tuple(limits), sched, sizes, cutoff)


def layout_lock(name, test=False, label=LABEL):
    """The lock of LAYOUTS[name]; test=True puts every position at 59 bytes."""
    sched, sizes, n, limits, cutoff = LAYOUTS[name]
    return test_lock((59,) * len(limits) if test else limits, n, sched, sizes, cutoff, label)


def resolve(sched, sizes):
    """The events of ilock.events, as the REv of TagFirst.lean: ('grp', g, kind, qs), ('look', g, j, p), ('free', p);
    and the number of groups."""
    (ilock, _, _), _ = modules()
    ev, cp, h = ilock.events(sched, sizes)
    out = []
    for typ, g, j, above, p in ev:
        if typ == 'T': out.append(('grp', g, int(sizes[g]), cp[g]))
        elif typ == 'l': out.append(('look', g, j, p))
        else: out.append(('free', p))
    return out, len(cp), h


def lean_evs(evs):
    def one(e):
        if e[0] == 'grp': return f'.grp {e[1]} {e[2]} [{", ".join(map(str, e[3]))}]'
        if e[0] == 'look': return f'.look {e[1]} {e[2]} {e[3]}'
        return f'.free {e[1]}'
    return '[' + ', '.join(one(e) for e in evs) + ']'


def spec(lock):
    """The lock as one line for TagEmitCheck.lean: pool, groups, events, lengths, key, and the builder's bytes."""
    evs, ng, h = resolve(lock.sched, lock.sizes)
    pool = list(reversed(lock.coms))                    # in the order of the pushes: C_n first
    w = ['tlock', str(len(pool))] + [c.hex() for c in pool] + [str(ng), str(len(evs))]
    for e in evs:
        if e[0] == 'grp': w += ['g', str(e[1]), str(e[2]), str(len(e[3]))] + [str(q) for q in e[3]]
        elif e[0] == 'look': w += ['l', str(e[1]), str(e[2]), str(e[3])]
        else: w += ['f', str(e[1])]
    w += [str(len(lock.D))] + [str(c) for c in lock.D]
    return ' '.join(w + [lock.pub.hex(), lock.script.hex()])
