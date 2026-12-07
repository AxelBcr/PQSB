#!/usr/bin/env python3
"""
tagfirst_check.py: the Lean model of the candidate with tags over groups (gate-proof/lean/GateProof/TagFirst.lean,
TagFirstCases.lean) against research/tagfirst/ of the branch pqai-btc-tagfirst, read from a worktree named by
QSB2_TAGFIRST_TREE (tagfirst_levels.py). Test locks from a public label; nothing is funded.

1. The bytes. Both layouts of the README, at their lengths and with every gate at 59 bytes, described to Lean by their
   commitments, groups, events (as ilock.events resolves the schedule), lengths and key (a `tlock` line of
   TagEmitCheck.lean). The model's script has to be ilock.script_of's byte for byte, `TLock.ok` and `TLock.cover` have
   to hold, the parser of TagFirstBytes.lean has to read the builder's bytes back as the model's script, and the script
   has 201 operations.
2. The arrangements. Both schedules without their free lookup, on a pool of 16: the spends that count.cc draws
   (std::mt19937_64 with the seed given, reproduced here), the tags that isolve.solve_tags finds for each, and then
   for each spend Lean's `tarrangements` (run by TagEmitCheck.lean, not computed in Python) against
   isolve.count_forge, and the histogram of Lean's counts against count.cc's own, built with g++ from the worktree.

    QSB2_TAGFIRST_TREE=../qsb2-tagfirst-tree python3 tagfirst_check.py           # 400 draws, an hour or more in Lean's interpreter; g++
    QSB2_TAGFIRST_TREE=../qsb2-tagfirst-tree python3 tagfirst_check.py --quick   # 60 draws
    QSB2_TAGFIRST_TREE=../qsb2-tagfirst-tree python3 tagfirst_check.py --bytes   # part 1 alone, seconds
    python3 tagfirst_check.py --bytes --levels       # part 1 for the README's layouts and every lock of levels.json
    python3 tagfirst_check.py --quick --levels       # and part 2 for their schedules too
    python3 tagfirst_check.py --bytes --near         # part 1 for the new locks of near.json too
"""
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', 'lean')
sys.path.insert(0, HERE)
import tagfirst_levels as T  # noqa: E402

SMALL = (('AlBllCllll', '232'), ('AllBllCllll', '324'))     # the two schedules without their free lookup
POOL, SEED, CAP = 16, 7, 40


def lean_run(lines):
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
        f.write('\n'.join(lines))
    try:
        env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ['PATH'])
        out = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join('..', 'check', 'TagEmitCheck.lean'), f.name],
                             cwd=LEAN, env=env, capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if out.returncode: sys.exit('TagEmitCheck.lean failed:\n' + out.stdout[-2000:] + out.stderr[-2000:])
    res, cur = [], {}
    for line in out.stdout.splitlines():
        k, _, rest = line.partition(' ')
        if k == 'end': res.append(cur); cur = {}
        else: cur[k] = rest
    return res


class MT64:
    """std::mt19937_64, as count.cc draws with it."""
    W, N, M, MASK = 64, 312, 156, (1 << 64) - 1

    def __init__(self, seed):
        self.mt = [0] * self.N
        self.mt[0] = seed & self.MASK
        for i in range(1, self.N):
            self.mt[i] = (6364136223846793005 * (self.mt[i - 1] ^ (self.mt[i - 1] >> 62)) + i) & self.MASK
        self.i = self.N

    def __call__(self):
        if self.i >= self.N:
            for k in range(self.N):
                x = (self.mt[k] & 0xFFFFFFFF80000000) | (self.mt[(k + 1) % self.N] & 0x7FFFFFFF)
                xa = x >> 1
                if x & 1: xa ^= 0xB5026F5AA96619E9
                self.mt[k] = self.mt[(k + self.M) % self.N] ^ xa
            self.i = 0
        y = self.mt[self.i]; self.i += 1
        y ^= (y >> 29) & 0x5555555555555555
        y ^= (y << 17) & 0x71D67FFFEDA60000 & self.MASK
        y ^= (y << 37) & 0xFFF7EEE000000000 & self.MASK
        y ^= y >> 43
        return y & self.MASK


def draws(n, h, runs, seed):
    """The openings count.cc draws, by position."""
    rng = MT64(seed)
    out = []
    for _ in range(runs):
        perm = list(range(n))
        for k in range(h):
            j = k + rng() % (n - k)
            perm[k], perm[j] = perm[j], perm[k]
        out.append(perm[:h])
    return out


def entry(j): return bytes([j + 1]) * 20


def ev_words(evs):
    w = []
    for e in evs:
        if e[0] == 'grp': w += ['g', str(e[1]), str(e[2]), str(len(e[3]))] + [str(q) for q in e[3]]
        elif e[0] == 'look': w += ['l', str(e[1]), str(e[2]), str(e[3])]
        else: w += ['f', str(e[1])]
    return w


def main():
    (ilock, isolve, irun), note = T.modules()
    from qsb2.script import count_ops
    bad = []

    print(f'1. The bytes, from {note}.')
    names, locks = [], []
    for name in T.LAYOUTS:
        for test in (False, True):
            lk = T.layout_lock(name, test=test)
            names.append(f"{name} positions, {T.LAYOUTS[name][0]} {T.LAYOUTS[name][1]}" + (', every gate at 59' if test else ''))
            locks.append(lk)
    if '--levels' in sys.argv:
        for tnames, row in T.level_rows():
            for test in (False, True):
                lk = T.level_lock(row, test=test)
                names.append(f"level {'/'.join(tnames)}, {row['sched']} {row['sizes']}" + (', every gate at 59' if test else ''))
                locks.append(lk)
    if '--near' in sys.argv:
        for tname, row in T.near_rows():
            for test in (False, True):
                lk = T.level_lock(row, test=test)
                names.append(f"level {tname}, {row['sched']} {row['sizes']}" + (', every gate at 59' if test else ''))
                locks.append(lk)
    res = lean_run([T.spec(lk) for lk in locks])
    print(f"   {'lock':52} {'bytes':>6} {'ops':>4} {'same bytes':>10} {'ok':>3} {'parser':>6}")
    for nm, lk, r in zip(names, locks, res):
        same = bytes.fromhex(r['script']) == lk.script
        ok = r.get('ok') == '1'
        parsed = r.get('parsed') == 'same'
        ops = count_ops(lk.script)
        if not (same and ok and parsed and (ops <= 201 if nm.startswith('level') else ops == 201)): bad.append(nm)
        print(f"   {nm:52} {len(lk.script):6,} {ops:4} {'yes' if same else 'NO':>10} {'yes' if ok else 'NO':>3} {'same' if parsed else 'NOT':>6}")
    for name, size in ((8, 2686), (9, 2036)):
        lk = T.layout_lock(name)
        if len(lk.script) != size: bad.append(f'layout {name}: {len(lk.script)} bytes, the README says {size:,}')

    if '--bytes' in sys.argv:
        print('FAILED' if bad else 'all checks passed')
        for b in bad: print('   ' + b)
        sys.exit(1 if bad else 0)
    runs = 60 if '--quick' in sys.argv else 400
    print(f'\n2. The arrangements, both schedules without their free lookup, a pool of {POOL}, the first {runs} spends that')
    print(f'   count.cc draws with seed {SEED}: Lean\'s tarrangements against isolve.count_forge for each spend, and the histogram')
    print(f'   of Lean\'s counts against count.cc\'s own (capped at {CAP}).')
    exe = os.path.join(tempfile.gettempdir(), 'tagfirst_count')
    src = os.path.join(T.tree(), 'research', 'tagfirst', 'count.cc')
    built = subprocess.run(['g++', '-O2', '-o', exe, src], capture_output=True, text=True).returncode == 0
    if not built: bad.append('count.cc did not build')
    small = list(SMALL)
    if '--levels' in sys.argv:              # the schedules of levels.json without their free lookup
        for _, row in T.level_rows():
            k = (row['sched'].replace('f', ''), row['sizes'])
            if k not in small: small.append(k)
    for sched, sizes in small:
        evs, ng, h = T.resolve(sched, sizes)
        lines, py, nodraw = [], [], 0
        for bypos in draws(POOL, h, runs, SEED):
            got = isolve.solve_tags(POOL, sched, sizes, bypos)
            if not got:
                nodraw += 1; py.append(None); continue
            tags = [got[0][g] for g in sorted(got[0])]
            py.append(isolve.count_forge(POOL, sched, sizes, list(bypos), tags, 10 ** 6))
            lines.append(' '.join(['tarr', str(POOL)] + [entry(j).hex() for j in range(POOL)] + [str(ng), str(h), str(len(evs))]
                                  + ev_words(evs) + [entry(j).hex() for j in bypos] + [entry(t).hex() for t in tags]))
        lean = [int(r['arrangements']) for r in lean_run(lines)]
        it = iter(lean)
        pairs = [(p, next(it) if p is not None else None) for p in py]
        agree = sum(1 for p, l in pairs if p is not None and p == l)
        spends = sum(1 for p, _ in pairs if p is not None)
        hist = {}
        hist[0] = nodraw
        for p, l in pairs:
            if l is None: continue
            k = min(l, CAP + 1); hist[k] = hist.get(k, 0) + 1
        mine = ' '.join(f'{c}:{hist.get(c, 0)}' for c in range(CAP + 2))
        cc = subprocess.run([exe, sched, sizes, str(POOL), str(runs), str(SEED), str(CAP)], capture_output=True,
                            text=True).stdout.strip() if built else ''
        cch = cc.split(' hist ')[-1] if ' hist ' in cc else ''
        same_hist = cch == mine
        print(f"   {sched} {sizes}: {spends} spends with tags, {nodraw} without; Lean and isolve.count_forge agree on "
              f"{agree} of {spends}; counts {sorted(set(l for _, l in pairs if l is not None))}; the histogram is count.cc's: "
              f"{'yes' if same_hist else 'NO'}")
        if agree != spends: bad.append(f'{sched}: Lean and count_forge differ')
        if not same_hist:
            bad.append(f'{sched}: histogram differs')
            print(f'      Lean:     {mine}\n      count.cc: {cch}')
    print('FAILED' if bad else 'all checks passed')
    for b in bad: print('   ' + b)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
