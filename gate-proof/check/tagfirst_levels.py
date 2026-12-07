#!/usr/bin/env python3
"""
tagfirst_levels.py: the candidate with tags over groups, checked first, interleaved, as research/tagfirst/ilock.py
builds it, for the checks of gate-proof/check/.

In this repository (veilgets/test-pqsb-stuff, branch tagfirst-levels) the candidate was copied from the branch
pqai-btc-tagfirst at 33dbd7b into pqai-btc-everything/implementation-app/research/tagfirst/, beside this repository's
qsb2, on the branch tagfirst-import. That tree is read by default; QSB2_TAGFIRST_TREE may name another tree laid out
the same way (research/tagfirst/ and qsb2/ side by side).

BUILDER_COMMIT is still the commit of pqai-btc-tagfirst whose files first built the bytes of TagLevel8.lean and
TagLevel9.lean; with this repository's qsb2 they build the same bytes. The check of the files is now by content: each
of BUILDER_FILES must have the git blob id it has on the branch tagfirst-import (commit 5de2bce), so no history of
that branch is needed.

Test locks are built from a public label: the secrets follow from it, so they are test locks, never to be funded
anywhere but on a throwaway regtest node.
"""
import hashlib
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUILDER_COMMIT = '33dbd7be5d9169a518f1ad716c433c0f167bfab1'
# The files that build the bytes, relative to the tree, with their git blob ids on the branch tagfirst-import (5de2bce)
BUILDER_FILES = {
    'research/tagfirst/ilock.py': 'd3f3fd7290473751bcb0e1b1df8f462eed1e5444',
    'research/tagfirst/isolve.py': '78804e4e908a8847628c93a1ec8802255188a39a',
    'research/tagfirst/irun.py': '59bb78437bc8d69db8ac8ae76f1ac97407119aee',
    'research/tagfirst/count.cc': 'a72c52b026574fd43b72bf07553134cfacb2a3a4',
    'qsb2/p2wsh.py': 'fa0759509535ea9568fff843dd1c05e87d8901cc',
    'qsb2/script.py': '14c16855e3444abf1e4c48e3598259b785ef5089',
    'qsb2/predicate.py': 'b7d2de31d7608fa1957852d535e8eeb8d8e0ef4d',
    'qsb2/ecc.py': 'e4ab4f20903159b07a19c4334077f012a572d43b',
}
IMPORT = 'tagfirst-import (5de2bce)'
DEFAULT_TREE = os.path.join(HERE, '..', '..', 'pqai-btc-everything', 'implementation-app')
LABEL = 'tagfirst check'
# name: (schedule, joins, commitments, lengths of T by position, the most arrangements a published spend may leave)
LAYOUTS = {
    8: ('AlBllCllllf', '232', 113, (56,) + (59,) * 7, 1),
    9: ('AllBllClflll', '324', 82, (55,) + (59,) * 8, 3),
}


def tree():
    t = os.environ.get('QSB2_TAGFIRST_TREE') or DEFAULT_TREE
    if not os.path.exists(os.path.join(t, 'research', 'tagfirst', 'ilock.py')):
        sys.exit(f'{t} has no research/tagfirst/ilock.py: set QSB2_TAGFIRST_TREE (see gate-proof/check/tagfirst_levels.py)')
    return os.path.abspath(t)


def blob_id(path):
    """The git blob id of a file's bytes, as git hash-object computes it."""
    data = open(path, 'rb').read()
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def modules():
    """The modules ilock, isolve and irun of the candidate, and a line that says which files they are."""
    t = tree()
    differ = [f for f, want in BUILDER_FILES.items()
              if not os.path.exists(os.path.join(t, f)) or blob_id(os.path.join(t, f)) != want]
    if differ:
        sys.exit(f'{t}: {", ".join(differ)} differ from the branch {IMPORT}, whose files build the recorded bytes')
    for p in (t, os.path.join(t, 'research', 'tagfirst')):
        if p not in sys.path: sys.path.insert(0, p)
    import ilock
    import isolve
    import irun
    note = (f'research/tagfirst/ilock.py of commit {BUILDER_COMMIT[:7]} with this repository\'s qsb2, the files of '
            f'{IMPORT}, read from {os.path.relpath(t, os.path.join(HERE, "..", ".."))}')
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


def level_rows():
    """The rows of research/tagfirst/levels/levels.json in the tree (written by levels.py on the branch
    tagfirst-levels), one for each distinct lock: [(names of the targets, row)]. Rows with the same schedule, joins,
    commitments, lengths and cap are one lock."""
    import json
    path = os.path.join(tree(), 'research', 'tagfirst', 'levels', 'levels.json')
    out = {}
    for d in json.load(open(path))['levels']:
        if d.get('none'): continue
        key = (d['sched'], d['sizes'], d['n'], tuple(d['lengths']), d['cap'])
        out.setdefault(key, ([], d))[0].append(d['target'])
    return list(out.values())


def near_rows():
    """The rows of research/tagfirst/levels/near.json (levels_near.py) whose lock is not a row of levels.json:
    [(name, row)], the name the shipped level it is near (near77, ...)."""
    import json
    path = os.path.join(tree(), 'research', 'tagfirst', 'levels', 'near.json')
    return [(d['target'], d) for d in json.load(open(path))['near'] if not d.get('same_as')]


def level_lock(row, test=False, label=LABEL):
    """The lock of a row of levels.json; test=True puts every position at 59 bytes."""
    limits = tuple(row['lengths'])
    return test_lock((59,) * len(limits) if test else limits, row['n'], row['sched'], row['sizes'], row['cap'], label)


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
