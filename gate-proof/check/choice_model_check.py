#!/usr/bin/env python3
"""
choice_model_check.py: the Lean model of the gate lock with secret choices and schedules, against the scripts that
gate_lock.py builds, and against Bitcoin Core.

xlock_model_check.py compares the model with Bitcoin Core on scripts that the model wrote out, in the layout of a
reader's scripts. gate_lock.py builds the form since, in a layout of its own: the block of schedules pushes the
limits before the hash and fetches the secret with OP_ROLL, a middle choice can have 3 or 4 branches, and the length
test can stand in front of the two checks. XGate.lean and XLock.lean have these now. This script compares, for
every lock of gate_lock.choice_locks(), among them the reference build of section 4c with its exact lengths
(`ref`, 3,594 bytes and 201 operations) and its two layouts with other tables:

1. The bytes. XEmitCheck.lean runs the Lean definitions on a description of the lock: the hashes, the limits, the
   shape. The bytes it prints have to be the bytes of GateLock.script, and the place that the model gives every
   separator has to be GateLock's slot_at and mids_at.
2. The parser (XParse.lean). XEmitCheck.lean is given GateLock's bytes as well. It parses them to a script of the
   model and compares that with the model's own script, inside Lean.
3. The verdict. For locks that Python can search: spends by the owner's arithmetic of gate_rules_check.py, each
   changed in one place, 36 kinds of change, and two kinds of spend that are built to fail: signatures made for
   another branch than the one shown, and a T over the limit of the schedule shown. The model's verdict comes from
   an interpreter for the script that Lean printed. Bitcoin Core is asked twice: an unmodified node for block
   validity, and its consensus library when ../../verifier is built.

    BITCOIN_BIN=/path/to/bitcoin/bin python3 choice_model_check.py            # about 6 min
    BITCOIN_BIN=/path/to/bitcoin/bin python3 choice_model_check.py --quick    # fewer cases
    python3 choice_model_check.py --bytes                                     # parts 1 and 2 alone, no node
"""
import multiprocessing
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
LEAN = os.path.join(HERE, '..', 'lean')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
sys.path.insert(0, HERE)
import gate_lock  # noqa: E402
import gate_rules_check as rules  # noqa: E402
from gate_rules_check import N, Library, OwnerChoice, change_choice, check_sig, fresh_sig_choice, hash160, truthy, witness_choice  # noqa: E402
from p2wsh_reveal import Node, Tx  # noqa: E402
from xlock_model_check import parse, xrun  # noqa: E402

LABEL = 'choice model check'            # one label for every lock: the secret values k of the gates are searched once
JUDGED = ['3e small', '3a baseline, twin', '3b reader, every gate at 67, twin',
          '3c relayed, four gates, middle choices of 4, twin', '3c relayed, five gates, twin',
          '3e small, exact', 'ref, twin']                       # the last two ask exact lengths; 'ref' is the reference build of 4c


def order(lo, hi):
    """The leaves of GateLock.branch_tree in the order of the script: OP_IF takes the upper half."""
    if hi - lo == 1: return [lo]
    mid = (lo + hi) // 2
    return order(mid, hi) + order(lo, mid)


def tree(lo, hi, leaf):
    if hi - lo == 1: return ['L'] + leaf(lo)
    mid = (lo + hi) // 2
    return ['N'] + tree(mid, hi, leaf) + tree(lo, mid, leaf)


def spec(lock, with_bytes=True):
    """The lock as words for XEmitCheck.lean: its shape, its hashes and its limits. Nothing of the script's bytes
    goes in but as the last word, for the parser."""
    w = []
    if lock.schedules:
        # gate_lock.py has two orders of the schedule check: its own, with OP_ROLL, and the reader's (sched_swap), which is
        # the order of the model's first block
        w += ['sched' if getattr(lock, 'sched_swap', False) else 'schedroll', str(len(lock.sched_vary))]
        w += tree(0, len(lock.schedules), lambda s: [hash160(lock.u_sched[s]).hex()] + [str(lock.schedules[s][g]) for g in lock.sched_vary])
    for g in range(lock.gates):
        a, c = lock.choices[g]
        w.append('gate')
        if a == 1: w += ['lead', 'none' if g == 0 and lock.bare_first else 'sep']
        else: w += ['lead', 'choice'] + tree(0, a, lambda i: ['1', hash160(lock.u_first[g][i]).hex()])
        banks, n = lock.tables[g]
        w += ['bank', str(n)] + tree(0, banks, lambda b: [hash160(gate_lock.encode_der_sig(lock.r[g], s, lock.hashtype)).hex() for s in lock.s0[g][b]])
        exact = 'eq' if getattr(lock, 'exact', False) else ''
        if g in lock.sched_vary:
            if not lock.fold: raise ValueError('a limit from the alt stack with the length test in front is not in the model')
            w += ['cap', 'alt' + exact]
        elif lock.fold: w += ['cap', 'fixed' + exact, str(lock.caps[g])]
        else:
            if exact: raise ValueError('an exact length with the length test in front is not in the model')
            w += ['cap', 'plain', str(lock.caps[g])]
        hs = [hash160(u).hex() for u in lock.u_mid[g]]
        if c == 1: w += ['mid', 'sep']
        else: w += ['mid', {2: 'choice', 3: 'three', 4: 'four'}[c]] + [x for j in order(0, c) for x in ('1', hs[j])]
    if lock.pad: raise ValueError('padding: not used by these locks')
    if with_bytes: w += ['bytes', lock.script.hex()]
    return ' '.join(w + ['pad', 'none', 'fresh', lock.fresh_pub.hex()])


def lean_emit(specs):
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
        f.write('\n'.join(specs))
    try:
        env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ['PATH'])
        out = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join('..', 'check', 'XEmitCheck.lean'), f.name],
                             cwd=LEAN, env=env, capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if out.returncode: sys.exit('XEmitCheck.lean failed:\n' + out.stdout[-2000:] + out.stderr[-2000:])
    res, cur = [], None
    for line in out.stdout.splitlines():
        kind, _, rest = line.partition(' ')
        if kind == 'script': cur = dict(script=bytes.fromhex(rest), parsed=None)
        elif kind == 'words':
            cur['words'] = rest.split()
            cur['ops'] = sum(1 for w in cur['words'] if not w.startswith(('push:', 'num:')))     # what Bitcoin counts: all but pushes
            cur['seps'] = [int(w[4:]) for w in cur['words'] if w.startswith('sep:')]
        elif kind == 'parsed': cur['parsed'] = rest
        elif kind == 'end': res.append(cur)
    if len(res) != len(specs): sys.exit('XEmitCheck.lean printed another number of locks')
    return res


def places_match(lock, seps):
    """The place that the model gives every separator, against GateLock's slot_at and mids_at."""
    it = iter(seps)
    for g in range(lock.gates):
        a, c = lock.choices[g]
        if a == 1 and g == 0 and lock.bare_first:
            if lock.slot_at[g] != (0,): return False
        else:
            for i in order(0, a):
                if lock.slot_at[g][i] != next(it, None): return False
        for j in order(0, c):
            if lock.mids_at[g][j] != next(it, None): return False
    return next(it, None) is None


def model_accepts(script, prog, tx, items):
    if len(items) > 1000 or any(len(i) > 520 for i in items): return False          # Core's two limits on a witness
    sig_ok = lambda sep, sig, key: check_sig(tx, 0, script[sep:], sig, key)
    st = [list(items), [], 0]
    return xrun(prog, st, sig_ok) and len(st[0]) == 1 and truthy(st[0][0])


def judge_lock(job):
    """One lock: spends that pass, changes, the model and both judges. As gate_rules_check.run_choice_lock, with the
    model's verdict from the script that Lean printed."""
    name, worker, words, bases, changes, seed = job
    rng = random.Random(seed * 1000 + worker)
    rules.p2wsh_reveal.RPC_PORT = 18790 + worker
    lock = gate_lock.build_choice_lock(name, label=LABEL)
    prog, end = parse(words, 0)
    assert end == len(words)
    owner, lib, node = OwnerChoice(lock), Library(), Node()
    tally, wrong = {}, []
    try:
        coins, _ = node.fund([lock.script])
        def judge(label, tx, items):
            tx.wit[0] = list(items) + [lock.script]
            model = model_accepts(lock.script, prog, tx, items)
            libv = lib.accepts(lock.script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            t = tally.setdefault(label, [0, 0, 0])
            t[0] += 1; t[1] += model; t[2] += core
            if model != core or (libv is not None and libv != core): wrong.append((name, label, model, core, libv))
        def new_tx():
            tx = Tx(); tx.vin.append(coins[0]); tx.wit.append([])
            tx.vout.append((1_000, b'\x00\x14' + b'\x11' * 20))
            return tx
        for _ in range(bases):
            tx = new_tx()
            sols, s = owner.search(tx, 0, rng)
            gi = [owner.gate_items(g, sol, (rng.randrange(3), rng.randrange(3)) if rng.randrange(4) == 0 else (0, 0)) for g, sol in enumerate(sols)]
            sched = owner.sched_items(s)
            last = fresh_sig_choice(lock, tx, 0, gi, 1, rng)
            judge('unchanged', tx, witness_choice(gi, last, sched))
            for _ in range(changes):
                label, tx2, items = change_choice(lock, owner, tx, gi, last, sched, s, rng)
                judge(label, tx2, items)
        fg = [g for g in range(lock.gates) if lock.choices[g][0] > 1]
        mg = [g for g in range(lock.gates) if lock.choices[g][1] > 1]
        for _ in range(max(2, bases // 2)):
            # signatures that fit another branch's digest, with the branch items and the secret of the pair that a spend showed
            tx = new_tx()
            sols, s = owner.search(tx, 0, rng)
            g = rng.choice(fg + mg)
            i, j = sols[g][7], sols[g][8]
            if g in fg and (g not in mg or rng.randrange(2)): oi, oj = (i + rng.randrange(1, lock.choices[g][0])) % lock.choices[g][0], j
            else: oi, oj = i, (j + rng.randrange(1, lock.choices[g][1])) % lock.choices[g][1]
            force = [None] * lock.gates; force[g] = (oi, oj)
            tx2 = new_tx()
            sols2, s2 = owner.search(tx2, 0, rng, force=force, schedule=s)
            gi = [owner.gate_items(h, sol) for h, sol in enumerate(sols2)]
            shown = owner.gate_items(g, sols[g])
            gi[g]['first'], gi[g]['mid'] = shown['first'], shown['mid']
            judge('the branches that were shown, the signatures made for another branch', tx2,
                  witness_choice(gi, fresh_sig_choice(lock, tx2, 0, gi, 1, rng), owner.sched_items(s2)))
            if lock.schedules:
                # T over the limit that the shown schedule gives its strict gate, every check valid
                strict = [h for h in lock.sched_vary if lock.schedules[s][h] < lock.caps[h]][0]
                while True:
                    tx3 = new_tx()
                    sols3, _ = owner.search(tx3, 0, rng, meet=list(lock.caps))
                    if min(sols3[strict][6], N - sols3[strict][6]) > owner.bound(lock.schedules[s][strict]): break
                gi = [owner.gate_items(h, sol) for h, sol in enumerate(sols3)]
                judge('T over the limit of the strict gate of the shown schedule, all checks valid', tx3,
                      witness_choice(gi, fresh_sig_choice(lock, tx3, 0, gi, 1, rng), owner.sched_items(s)))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    return name, tally, wrong, lib.proc is not None, len(lock.script), lock.gates


def main():
    t0 = time.time()
    names = list(gate_lock.choice_locks())
    locks = {name: gate_lock.build_choice_lock(name, label=LABEL) for name in names}
    emitted = dict(zip(names, lean_emit([spec(locks[name]) for name in names])))
    print(f'1. The bytes. {len(names)} locks of gate_lock.choice_locks(), each described to XLock.lean by its shape, hashes and limits.')
    print(f"   {'lock':62} {'bytes':>6} {'ops':>4}  {'same bytes':>10} {'same places':>11} {'parser':>8}")
    bad = []
    for name in names:
        lock, lean = locks[name], emitted[name]
        same = lean['script'] == lock.script
        places = places_match(lock, lean['seps'])
        ops = gate_lock.count_ops(lock.script)
        parsed = lean['parsed'] == 'same'
        if not (same and places and parsed and ops == lean['ops']): bad.append(name)
        print(f"   {name:62} {len(lock.script):6,} {ops:4}  {'yes' if same else 'NO':>10} {'yes' if places else 'NO':>11} {'same' if parsed else 'NOT':>8}"
              + ('' if ops == lean['ops'] else f"   the model counts {lean['ops']} operations"))
    print(f"   {len(names) - len(bad)} of {len(names)}: the model's script is GateLock's script byte for byte, every separator sets the place that GateLock")
    print('   records for its branch, and the bytes of GateLock, parsed by XParse.lean, are the script of the model.')
    if bad: print('   NOT the same:', bad)
    if '--bytes' in sys.argv:
        print('FAILED' if bad else 'all checks passed')
        sys.exit(1 if bad else 0)

    bases, changes = (2, 12) if '--quick' in sys.argv else (8, 40)
    print('\n2. The verdict. The script that XLock.lean writes out, run by the model and by Bitcoin Core.')
    jobs = [(name, k, emitted[name]['words'], bases, changes, 2031) for k, name in enumerate(JUDGED)]
    with multiprocessing.Pool(min(len(jobs), os.cpu_count() or 1)) as pool:
        results = pool.map(judge_lock, jobs, chunksize=1)
    rows, total, accepted, wrong, with_lib = {}, 0, 0, [], True
    for name, tally, w, has_lib, size, gates in results:
        wrong += w; with_lib &= has_lib
        cases, acc = sum(t[0] for t in tally.values()), sum(t[2] for t in tally.values())
        total += cases; accepted += acc
        print(f'   {name:62} {gates} gates, {size:5,} bytes: {cases:4} cases, {acc:3} accepted')
        for kind, t in tally.items():
            r = rows.setdefault(kind, [0, 0, 0])
            for j in range(3): r[j] += t[j]
    print('   Judges: an unmodified node asked for block validity' + (", and Bitcoin Core's consensus library." if with_lib else '; the consensus library was NOT built and not asked.'))
    print(f"\n   {'the change':84} {'cases':>6} {'model':>6} {'node':>6}")
    for kind in sorted(rows): print(f'   {kind:84} {rows[kind][0]:6} {rows[kind][1]:6} {rows[kind][2]:6}')
    print(f'\n   {total:,} cases, {accepted:,} accepted by the node and {total - accepted:,} refused; the model and Bitcoin Core disagree in {len(wrong)}')
    for w in wrong[:20]: print('   DISAGREE', w)
    print(f'\n{time.time() - t0:.0f} s')
    print('FAILED' if wrong or bad else 'all checks passed')
    sys.exit(1 if wrong or bad else 0)


if __name__ == '__main__':
    main()
