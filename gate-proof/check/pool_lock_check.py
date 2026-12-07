#!/usr/bin/env python3
"""
pool_lock_check.py: the Lean model of the gate lock with one pool of commitments, against the scripts that
gate_pool.py builds, and against Bitcoin Core.

gate-proof/lean/GateProof/PoolLock.lean models the lock of multisig/research/gate-private-choices.md, section 4k:
the pool pushed once, for each gate the index, the clamp, the OP_ROLL, the OP_PICK of the opening, OP_HASH160 and
OP_EQUALVERIFY, then the drops and the gates. This script compares:

1. The bytes. For every layout of gate_pool.py (first numbers of 32 bytes, a scalar for each opening) and of
   gate_pool_lock.py (first numbers of 30 bytes; one scalar for the pool, and a small lock with a scalar for each
   opening), XEmitCheck.lean writes the script out from the pool's hashes, the gates' lengths and the key. It has
   to be the builder's script byte for byte, every separator has to set the place that the builder records, and the
   parser of XParse.lean has to read the builder's bytes back as the model's script.
2. The verdict, on a local test network. For five locks that Python searches in seconds: spends by the owner's
   arithmetic of the builder, each changed in one place, among them an index that names another commitment, an
   index below the pool, an opening whose commitment an earlier gate took, and another placement of openings that
   passes. The model's verdict comes from an interpreter for the script that Lean printed. Bitcoin Core is asked
   twice: an unmodified node for block validity, and its consensus library when ../../verifier is built.

    BITCOIN_BIN=/path/to/bitcoin/bin python3 pool_lock_check.py            # about 3 min
    BITCOIN_BIN=/path/to/bitcoin/bin python3 pool_lock_check.py --quick    # fewer cases
    python3 pool_lock_check.py --bytes                                     # part 1 alone, no node
"""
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
import gate_pool  # noqa: E402
import gate_pool_lock  # noqa: E402
from gate_pool_lock import GatePool  # noqa: E402
import gate_rules_check as rules  # noqa: E402
from gate_pool import ALL, N, Lock, assemble, ecdsa_sign, encode_der_sig, passing, placement  # noqa: E402
from gate_rules_check import Library, check_sig, digest, truthy  # noqa: E402
from p2wsh_reveal import LABEL_SATS, Node, Tx  # noqa: E402
from xlock_model_check import parse, xrun  # noqa: E402

JUDGED = ['small', 'p40', 'p48']
SMALL = 'gate_pool_lock.py three gates, a pool of 12, a scalar for each opening'
SMALL_BANKS = {'all': 'gate_pool_lock.py three gates, banks of 4 and 8 common, every clamp',
               'last': 'gate_pool_lock.py three gates, banks of 4 and 8 common, the clamp at the last gate'}
JUDGED2 = ['gate_pool_lock.py loose, one scalar', SMALL, SMALL_BANKS['all'], SMALL_BANKS['last'],
           'gate_pool_lock.py two banks, every clamp, every gate at 68', 'gate_pool_lock.py two banks, the clamp at the last gate, every gate at 68']


def caps_of(lock):
    """The length each gate asks of T: gate_pool.py has first numbers of 32 bytes, gate_pool_lock.py of 30."""
    return list(lock.caps) if isinstance(lock, GatePool) else [7 + 32 + b for b in lock.lengths]


def banks_of(lock):
    """(common, a bank, only the last pick has its clamp) for a lock with one pair of banks, or None. gate_pool.py
    calls them pairs and last_clamp_only, gate_pool_lock.py banks and clamp."""
    if isinstance(lock, GatePool): return (lock.banks[0], lock.banks[1], lock.clamp == 'last') if lock.banks else None
    pairs = getattr(lock, 'pairs', ())
    if len(pairs) != 1: return None
    mins = sum(1 for o, item in gate_pool.parse(lock.script) if o == 0xa3)           # OP_MIN: one for each clamp
    return lock.C, pairs[0], mins == 1 and lock.g > 1


def spec(lock):
    """The lock as one line for XEmitCheck.lean: the pool in the order of the script, the gates, the key, and the
    bytes of the builder for the parser. For a pool in two banks: the bank of a true flag, the other bank, the common
    commitments, and whether only the last pick has its clamp."""
    hashes = [item[1:] for o, item in gate_pool.parse(lock.script) if o == 20]             # the commitments, as the script has them
    banks = banks_of(lock)
    if banks:
        C, B, few = banks
        assert len(hashes) == C + 2 * B
        w = ['bpoollock', str(B)] + [h.hex() for h in hashes[:2 * B]] + [str(C)] + [h.hex() for h in hashes[2 * B:]]
        w += ['1' if few else '0', str(lock.g)]
    else:
        w = ['poollock', str(len(hashes))] + [h.hex() for h in hashes] + [str(lock.g)]
    for k, cap in enumerate(caps_of(lock)): w += ['1' if k else '0', str(cap)]
    fresh = lock.fresh_pub if isinstance(lock, GatePool) else lock.final_pub
    return ' '.join(w + [fresh.hex(), lock.script.hex()])


def built():
    """Every lock that is compared: the layouts of gate_pool.py, and those of gate_pool_lock.py with one scalar for
    the pool, and a small one with a scalar for each opening. Layouts of gate_pool.py with two pairs of banks are
    left out: the model has one pair."""
    out = {}
    for name, layout in gate_pool.LAYOUTS.items():
        lengths, pool, more = layout[0], layout[1], (layout[2] if len(layout) > 2 else {})
        if len(more.get('pairs', ())) > 1: continue           # two pairs of banks, each with its own OP_IF: not in the model
        out['gate_pool.py ' + name] = Lock(lengths, pool, tag=name, **more)
    for name, caps in gate_pool_lock.LAYOUTS.items():
        out['gate_pool_lock.py ' + name + ', one scalar'] = GatePool('pool lock check', caps, 122, shared=True)
    out[SMALL] = GatePool('pool lock check small', [68, 68, 68], 12, shared=False)
    for name, (banks, clamp) in gate_pool_lock.BANKED.items():                 # the reader's two layouts, at the target's lengths
        out['gate_pool_lock.py ' + name] = GatePool('pool lock check banks', gate_pool_lock.LAYOUTS['target'], 0, shared=True, banks=banks, clamp=clamp)
        out['gate_pool_lock.py ' + name + ', every gate at 68'] = GatePool('pool lock check banks', gate_pool_lock.LAYOUTS['loose'], 0, shared=True, banks=banks, clamp=clamp)
    for clamp in ('all', 'last'):
        out[SMALL_BANKS[clamp]] = GatePool('pool lock check small banks', [68, 68, 68], 0, shared=True, banks=(8, 4), clamp=clamp)
    return out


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
            cur['ops'] = sum(1 for w in cur['words'] if not w.startswith(('push:', 'num:')))
            cur['seps'] = [int(w[4:]) for w in cur['words'] if w.startswith('sep:')]
        elif kind == 'parsed': cur['parsed'] = rest
        elif kind == 'end': res.append(cur)
    if len(res) != len(specs): sys.exit('XEmitCheck.lean printed another number of locks')
    return res


def model_accepts(script, prog, tx, items):
    if len(items) > 1000 or any(len(i) > 520 for i in items): return False
    sig_ok = lambda sep, sig, key: check_sig(tx, 0, script[sep:], sig, key)
    st = [list(items), [], 0]
    return xrun(prog, st, sig_ok) and len(st[0]) == 1 and truthy(st[0][0])


def owner(lock, tx, rng):
    """A locktime at which every gate has an opening that passes and the openings can be placed, each once.
    Returns the sets of passing openings for each gate and one placement."""
    codes = lock.codes()
    while True:
        tx.locktime = rng.randrange(1 << 31)
        sets = []
        for k in range(lock.g):
            x, y = digest(tx, 0, codes[2 * k], LABEL_SATS, ALL), digest(tx, 0, codes[2 * k + 1], LABEL_SATS, ALL)
            sets.append(passing(lock, (y - x) % N, lock.lengths[k]))
            if not sets[-1]: break
        else:
            pick = placement(sets)
            if pick: return sets, pick


def gate_items(lock, tx, k, j):
    """T, A, H, B of gate k with opening j, or None if its T has not the asked length."""
    codes = lock.codes()
    x, y = digest(tx, 0, codes[2 * k], LABEL_SATS, ALL), digest(tx, 0, codes[2 * k + 1], LABEL_SATS, ALL)
    sol = lock.open[j].solve(x, y, lock.lengths[k])
    return None if sol is None else [sol[0], sol[1], lock.open[j].sig, sol[2]]


def indexes(lock, pick):
    left, idx = list(range(lock.P)), []
    for j in pick: idx.append(left.index(j)); left.remove(j)
    return idx


def last_sig(lock, tx, ty=ALL):
    r, s = ecdsa_sign(lock.final_priv, digest(tx, 0, lock.codes()[-1], LABEL_SATS, ty) % N)[:2]
    return encode_der_sig(r, min(s, N - s), ty)


def changes(lock, tx, sets, pick, rng):
    """The owner's spend, and the same changed in one place. Yields (name, transaction, items)."""
    import copy
    gates = [gate_items(lock, tx, k, pick[k]) for k in range(lock.g)]
    idx, fs = indexes(lock, pick), last_sig(lock, tx)
    num = lambda v: b'' if v == 0 else v.to_bytes((v.bit_length() + 8) // 8, 'little')
    yield 'unchanged', tx, assemble(gates, idx, fs)
    k = rng.randrange(lock.g)
    i2 = list(idx); i2[k] = (idx[k] + rng.randrange(1, lock.P - k)) % (lock.P - k)
    yield 'a gate points at another commitment of the pool', tx, assemble(gates, i2, fs)
    i2 = list(idx); i2[k] = lock.P + rng.randrange(1, 40)
    last_left = idx[k] == lock.P - k - 1
    yield ('an index below the pool, clamped to the last entry, which is the right one' if last_left else
           'an index below the pool, clamped to the last entry'), tx, assemble(gates, i2, fs)
    items = assemble(gates, idx, fs)
    items[len(items) - 1 - k] = b'\x81'
    yield 'an index of minus one', tx, items
    items = assemble(gates, idx, fs)
    items[len(items) - 1 - k] = (num(idx[k]) + b'\x00') if idx[k] else b'\x80'
    yield 'an index in another form, the same number', tx, items
    if lock.g > 1:
        a, b = rng.sample(range(lock.g), 2)
        g2 = [list(x) for x in gates]; g2[b][2] = gates[a][2]
        yield 'a gate brings the opening of another gate, under its own index', tx, assemble(g2, idx, fs)
        lo, hi = min(a, b), max(a, b)
        g2 = [list(x) for x in gates]; g2[hi][2] = gates[lo][2]
        i2 = list(idx); i2[hi] = 0
        yield 'a later gate brings the opening of an earlier gate, whose commitment is gone', tx, assemble(g2, i2, fs)
        g2 = [list(x) for x in gates]; g2[a], g2[b] = gates[b], gates[a]
        yield 'the items of two gates exchanged, the indexes kept', tx, assemble(g2, idx, fs)
    other = next(j for j in rng.sample(range(lock.P), lock.P) if j not in pick)
    g2 = [list(x) for x in gates]; g2[k][2] = lock.open[other].sig
    yield 'another opening of the pool under the same index', tx, assemble(g2, idx, fs)
    # another placement that passes, where a gate has a second opening that passes and is not used
    alt = [(g, j) for g in range(lock.g) for j in sets[g] if j not in pick]
    if alt:
        g, j = rng.choice(alt); p2 = list(pick); p2[g] = j
        g2 = [list(x) for x in gates]; g2[g] = gate_items(lock, tx, g, j)
        yield 'another opening that passes at a gate, with its index', tx, assemble(g2, indexes(lock, p2), fs)
    T = gates[k][0]; lr = T[3]; r = int.from_bytes(T[4:4 + lr], 'big'); s = int.from_bytes(T[6 + lr:-1], 'big')
    g2 = [list(x) for x in gates]; g2[k][0] = encode_der_sig(r, N - s, ALL)
    yield 'the other form of T, a byte or more longer', tx, assemble(g2, idx, fs)
    g2 = [list(x) for x in gates]; g2[k][1], g2[k][3] = gates[k][3], gates[k][1]
    yield 'keys exchanged', tx, assemble(g2, idx, fs)
    items = assemble(gates, idx, fs)
    yield rng.choice([('an item more at the bottom', tx, [b'\x01'] + items), ('an item more on top', tx, items + [b'\x01'])])
    items = assemble(gates, idx, fs); del items[rng.randrange(len(items))]
    yield 'an item less', tx, items
    tx2 = copy.deepcopy(tx); tx2.vout[0] = (tx2.vout[0][0] - 1, tx2.vout[0][1])
    yield 'an output changed', tx2, assemble(gates, idx, fs)
    yield 'an output changed, last signature remade', tx2, assemble(gates, idx, last_sig(lock, tx2))
    yield 'last signature of another type', tx, assemble(gates, idx, last_sig(lock, tx, rng.choice([2, 3, 0x81, 0x83])))


def changes2(lock, tx, sol, rng):
    """The same for a lock of gate_pool_lock.py, from its own witness: changes of the items alone. With a pool in two
    banks the flag of the arm is on top of the indexes."""
    items = lock.witness(tx, sol)
    g, P = lock.g, lock.M
    top = 1 if lock.banks else 0
    yield 'unchanged', tx, items
    k = rng.randrange(g); at = len(items) - 1 - top - k
    cur = int.from_bytes(items[at], 'little')
    it = list(items); it[at] = gate_pool_lock.number((cur + rng.randrange(1, P - k)) % (P - k))
    yield 'a gate points at another commitment of the pool', tx, it
    it = list(items); it[at] = gate_pool_lock.number(P + rng.randrange(1, 40))
    if lock.clamp == 'last' and k < g - 1: name = 'an index below the pool, at a gate without a clamp'
    elif cur == P - k - 1: name = 'an index below the pool, clamped to the last entry, which is the right one'
    else: name = 'an index below the pool, clamped to the last entry'
    yield name, tx, it
    if lock.clamp == 'last' and g > 1:
        # an index that names an item of the witness under the pool: the other indexes, the gates' items, the last signature
        j = rng.randrange(g - 1); at2 = len(items) - 1 - top - j
        it = list(items); it[at2] = gate_pool_lock.number((P - j) + rng.randrange(len(items) - top - j - 1))
        yield 'an index that names an item of the witness, at a gate without a clamp', tx, it
    it = list(items); it[at] = b'\x81'
    yield 'an index of minus one', tx, it
    h_at = lambda j: 1 + 4 * (g - 1 - j) + 2
    a, b = rng.sample(range(g), 2)
    it = list(items); it[h_at(b)] = items[h_at(a)]
    yield 'a gate brings the opening of another gate, under its own index', tx, it
    it = list(items); it[h_at(a)], it[h_at(b)] = items[h_at(b)], items[h_at(a)]
    yield 'the openings of two gates exchanged, the rest kept', tx, it
    other = next(j for j in rng.sample(range(lock.P), lock.P) if j not in [j for j, _ in sol])
    it = list(items); it[h_at(k)] = lock.openings[other]
    yield 'another opening of the pool under the same index', tx, it
    if lock.banks:
        C = lock.banks[0]
        common = all(j < C for j, _ in sol)
        it = list(items); it[-1] = b'' if items[-1] else b'\x01'
        yield ('the other bank, every opening a common one' if common else 'the other bank, an opening of a bank among them'), tx, it
        it = list(items); it[-1] = rng.choice([b'\x02', b'\x00\x01']) if items[-1] else rng.choice([b'\x00', b'\x80'])
        yield 'the flag of the bank in another form, the same truth value', tx, it
    yield rng.choice([('an item more at the bottom', tx, [b'\x01'] + items), ('an item more on top', tx, items + [b'\x01'])])
    it = list(items); del it[rng.randrange(len(it))]
    yield 'an item less', tx, it


def judge_lock2(name, lock, words, bases, seed, port):
    rng = random.Random(seed)
    rules.p2wsh_reveal.RPC_PORT = port
    prog, end = parse(words, 0)
    assert end == len(words)
    lib, node = Library(), Node()
    tally, wrong = {}, []
    try:
        (coin,), _ = node.fund([lock.script])
        for _ in range(bases):
            tx = Tx(); tx.vin.append(coin); tx.wit.append([])
            tx.vout.append((1_000, b'\x00\x14' + b'\x11' * 20))
            sol, _ = lock.solve(tx, start=rng.randrange(1 << 30))
            for kind, tx2, items in changes2(lock, tx, sol, rng):
                tx2.wit[0] = list(items) + [lock.script]
                model = model_accepts(lock.script, prog, tx2, items)
                libv = lib.accepts(lock.script, tx2, 0)
                core = 'hash' in node.call('generateblock', node.addr, [tx2.full().hex()], False, ok_error=True)
                t = tally.setdefault(kind, [0, 0, 0])
                t[0] += 1; t[1] += model; t[2] += core
                if model != core or (libv is not None and libv != core): wrong.append((name, kind, model, core, libv))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    return tally, wrong, lib.proc is not None, lock


def judge_lock(name, words, bases, seed, port):
    rng = random.Random(seed)
    rules.p2wsh_reveal.RPC_PORT = port
    lengths, P = gate_pool.LAYOUTS[name][:2]
    lock = Lock(lengths, P, tag=name)
    prog, end = parse(words, 0)
    assert end == len(words)
    lib, node = Library(), Node()
    tally, wrong = {}, []
    try:
        (coin,), _ = node.fund([lock.script])
        for _ in range(bases):
            tx = Tx(); tx.vin.append(coin); tx.wit.append([])
            tx.vout.append((1_000, b'\x00\x14' + b'\x11' * 20))
            sets, pick = owner(lock, tx, rng)
            for kind, tx2, items in changes(lock, tx, sets, pick, rng):
                tx2.wit[0] = list(items) + [lock.script]
                model = model_accepts(lock.script, prog, tx2, items)
                libv = lib.accepts(lock.script, tx2, 0)
                core = 'hash' in node.call('generateblock', node.addr, [tx2.full().hex()], False, ok_error=True)
                t = tally.setdefault(kind, [0, 0, 0])
                t[0] += 1; t[1] += model; t[2] += core
                if model != core or (libv is not None and libv != core): wrong.append((name, kind, model, core, libv))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    return tally, wrong, lib.proc is not None, lock


def main():
    t0 = time.time()
    locks = built()
    names = list(locks)
    emitted = dict(zip(names, lean_emit([spec(locks[name]) for name in names])))
    print(f'1. The bytes. {len(names)} locks of gate_pool.py and gate_pool_lock.py, each described to PoolLock.lean by its pool, its lengths and its key.')
    print(f"   {'lock':74} {'gates':>5} {'pool':>5} {'bytes':>6} {'ops':>4}  {'same bytes':>10} {'same places':>11} {'parser':>8}")
    bad = []
    for name in names:
        lock, lean = locks[name], emitted[name]
        same = lean['script'] == lock.script
        places = lean['seps'] == lock.sep[1:]                   # sep starts with 0: the first digest takes in the whole script
        parsed = lean['parsed'] == 'same'
        if not (same and places and parsed and lean['ops'] == lock.ops()): bad.append(name)
        print(f"   {name:74} {lock.g:5} {lock.P:5} {len(lock.script):6,} {lock.ops():4}  {'yes' if same else 'NO':>10} {'yes' if places else 'NO':>11} {'same' if parsed else 'NOT':>8}"
              + ('' if lean['ops'] == lock.ops() else f"   the model counts {lean['ops']} operations"))
    print(f"   {len(names) - len(bad)} of {len(names)}: the model's script is the builder's script byte for byte, every separator sets the place that it")
    print('   records, and its bytes, parsed by XParse.lean, are the script of the model.')
    if '--bytes' in sys.argv:
        print('FAILED' if bad else 'all checks passed')
        sys.exit(1 if bad else 0)

    bases = 3 if '--quick' in sys.argv else 12
    print('\n2. The verdict. The script that PoolLock.lean writes out, run by the model and by Bitcoin Core.')
    rows, total, accepted, wrong, with_lib, results = {}, 0, 0, [], True, []
    for i, name in enumerate(JUDGED):
        tally, w, has_lib, lock = judge_lock(name, emitted['gate_pool.py ' + name]['words'], bases, 2040 + i, 18810 + i)
        results.append(('gate_pool.py ' + name, tally, w, has_lib, lock))
    for i, name in enumerate(JUDGED2):
        tally, w, has_lib, lock = judge_lock2(name, locks[name], emitted[name]['words'], bases, 2050 + i, 18815 + i)
        results.append((name, tally, w, has_lib, lock))
    for name, tally, w, has_lib, lock in results:
        wrong += w; with_lib &= has_lib
        cases, acc = sum(t[0] for t in tally.values()), sum(t[2] for t in tally.values())
        total += cases; accepted += acc
        print(f'   {name:74} {lock.g} gates, a pool of {lock.P:3}, {len(lock.script):5,} bytes: {cases:4} cases, {acc:3} accepted')
        for kind, t in tally.items():
            r = rows.setdefault(kind, [0, 0, 0])
            for j in range(3): r[j] += t[j]
    print('   Judges: an unmodified node asked for block validity' + (", and Bitcoin Core's consensus library." if with_lib else '; the consensus library was NOT built and not asked.'))
    print(f"\n   {'the change':80} {'cases':>6} {'model':>6} {'node':>6}")
    for kind in sorted(rows): print(f'   {kind:80} {rows[kind][0]:6} {rows[kind][1]:6} {rows[kind][2]:6}')
    print(f'\n   {total:,} cases, {accepted:,} accepted by the node and {total - accepted:,} refused; the model and Bitcoin Core disagree in {len(wrong)}')
    for w in wrong[:20]: print('   DISAGREE', w)
    print(f'\n{time.time() - t0:.0f} s')
    print('FAILED' if wrong or bad else 'all checks passed')
    sys.exit(1 if wrong or bad else 0)


if __name__ == '__main__':
    main()
