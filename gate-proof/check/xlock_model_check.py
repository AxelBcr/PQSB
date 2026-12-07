#!/usr/bin/env python3
"""
xlock_model_check.py: the Lean model of the gate lock with secret choices and schedules, against Bitcoin Core.

gate-proof/lean/GateProof/XScript.lean, XGate.lean and XLock.lean model the gate lock of
multisig/research/gate-private-choices.md, section 4c: OP_IF as an instruction, OP_CODESEPARATOR inside its branches,
a choice of the first and of the middle separator behind hashed secrets, the length test inside the second check, no
separator at the start of the first gate, and a block of schedules that hands the limits to the gates over the alt
stack. The model says that only a separator that runs sets where the script code starts. This script tests that
against an unmodified Bitcoin Core, by consensus rules alone:

    the model says the lock accepts the witness    <=>    Bitcoin Core accepts

For each lock, XEmitCheck.lean runs the Lean definitions on a description of the lock and prints the bytes of the
script and the script as the model runs it, every separator with the place it sets. The witnesses are made here,
with the owner's arithmetic of multisig/research/scripts/gate_rules_check.py: for a transaction, a schedule, and for
every gate a branch of each choice and an opening for which the construction's T is within the limit. Each spend
that passes is then changed in one place. The model's verdict comes from an interpreter for the printed script,
written here from xrun and xstep. Bitcoin Core is asked twice, as in banked_model_check.py: an unmodified node for
block validity, and its consensus library when ../../verifier is built.

The layout of the scripts is the one of section 4d of the note, read there from a reader's scripts, which are not
in the repository. No such script is built by gate_lock.py yet. So the bytes are compared with two things: Bitcoin
Core's verdict on them, and the size of the reader's script with the three schedules, 3,573 bytes and 201 counted
operations, which the model's script of the same layout has to have.

    BITCOIN_BIN=/path/to/bitcoin/bin python3 xlock_model_check.py            # about 3 min
    BITCOIN_BIN=/path/to/bitcoin/bin python3 xlock_model_check.py --quick    # a third of the cases
    python3 xlock_model_check.py --layout                                    # the size of the baseline alone, no node
"""
import copy
import hashlib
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
import gate_rules_check as rules  # noqa: E402
from banked_model_check import of_num, step as base_step  # noqa: E402
from gate_rules_check import (FRESH, Library, N, Owner, TestLock, check_sig, der_sig, digest, hash160, key_bytes,  # noqa: E402
                              mul_g, parse_key, parse_sig, truthy)
from p2wsh_reveal import LABEL_SATS, Node, Tx  # noqa: E402

ONE, ZERO = b'\x01', b''
N2 = ('N', ('L',), ('L',))
N3 = ('N', ('N', ('L',), ('L',)), ('L',))
N4 = ('N', ('N', ('L',), ('L',)), ('N', ('L',), ('L',)))

# A lock: its schedules, as limits for the gates that read theirs from the alt stack, and its gates. A gate: its lead
# (none, sep, or a tree with one flag a leaf: does the branch have a separator), banks and openings a bank, its limit
# (a number, or 'alt'), and its middle (sep, or two flags).
LOCKS = [
    ('two gates, the second with both choices, no schedule', None, [
        dict(lead='none', banks=1, n=4, cap=68, mid='sep'),
        dict(lead=(N2, [1, 1]), banks=2, n=4, cap=68, mid=(1, 1))]),
    ('three schedules of two limits, first choices of 3 and 4', (N3, [(67, 68), (68, 67), (68, 68)]), [
        dict(lead='sep', banks=2, n=8, cap=68, mid='sep'),
        dict(lead=(N3, [1, 1, 1]), banks=2, n=8, cap='alt', mid=(1, 1)),
        dict(lead=(N4, [1, 1, 1, 1]), banks=3, n=5, cap='alt', mid=(1, 1))]),
    ('a branch with no separator, which takes the digest of the gate before', None, [
        dict(lead='none', banks=1, n=6, cap=68, mid=(1, 1)),
        dict(lead=(N2, [0, 1]), banks=1, n=6, cap=68, mid='sep'),
        dict(lead=(N3, [0, 1, 1]), banks=2, n=3, cap=68, mid=(1, 1))]),
    ('the three schedules of section 4c, one limit lower in each', (N3, [(67, 68, 68), (68, 67, 68), (68, 68, 67)]), [
        dict(lead='none', banks=2, n=8, cap=68, mid='sep'),
        dict(lead=(N3, [1, 1, 1]), banks=2, n=8, cap='alt', mid=(1, 1)),
        dict(lead=(N4, [1, 1, 1, 1]), banks=2, n=8, cap='alt', mid=(1, 1)),
        dict(lead=(N4, [1, 1, 1, 1]), banks=3, n=5, cap='alt', mid=(1, 1))]),
    ('exact lengths: OP_SIZE <limit> OP_EQUALVERIFY, with three schedules', (N3, [(67, 68, 68), (68, 67, 68), (68, 68, 67)]), [
        dict(lead='sep', banks=2, n=8, cap=68, mid='sep', exact=True),
        dict(lead=(N4, [1, 1, 1, 1]), banks=2, n=8, cap='alt', mid=(1, 1), exact=True),
        dict(lead=(N4, [1, 1, 1, 1]), banks=2, n=8, cap='alt', mid=(1, 1), exact=True),
        dict(lead=(N4, [1, 1, 1, 1]), banks=3, n=5, cap='alt', mid=(1, 1), exact=True)]),
]


def secret(*tag): return hashlib.sha256(repr(tag).encode()).digest()[:20]


def leaves(tree, path=()):
    """The leaves of a tree in the order of the script, each as the items that lead to it, the outer first."""
    if tree[0] == 'L': return [path]
    return leaves(tree[1], path + (True,)) + leaves(tree[2], path + (False,))


def tree_words(tree, payloads):
    """A tree as words for XEmitCheck.lean. payloads: the words of each leaf, in the order of the script."""
    it = iter(payloads)
    def go(t): return ['L'] + next(it) if t[0] == 'L' else ['N'] + go(t[1]) + go(t[2])
    return go(tree)


def bank_tree(lo, hi):
    if hi - lo == 1: return ('L', lo)
    mid = (lo + hi) // 2
    return ('N', bank_tree(mid, hi), bank_tree(lo, mid))


class XLock:
    """A lock of the new form: the secrets of a TestLock, a script that Lean wrote out, and where every branch sets
    the start of the script code."""
    def __init__(self, name, sched, gates):
        self.name, self.sched, self.gates = name, sched, gates
        alt = [i for i, g in enumerate(gates) if g['cap'] == 'alt']
        top = lambda i: g_cap if (g_cap := gates[i]['cap']) != 'alt' else max(s[alt.index(i)] for s in sched[1])
        assert len({(g['banks'], g['n']) for g in gates}) >= 1
        # one TestLock a gate, so that every gate has its own table size; the secrets are those of gate 0 of each
        self.locks = [TestLock(f'xlock model check {name} {i}', 1, g['banks'], g['n'], cap=top(i), first=False, hashtype=1,
                               spaced=True, slots=False, tight=True) for i, g in enumerate(gates)]
        self.owners = [Owner(lock) for lock in self.locks]
        self.fresh_pub = self.locks[0].fresh_pub
        self.alt = alt
        self.lead_secrets = [[secret(name, 'lead', i, j) for j in range(len(g['lead'][1]))] if g['lead'] not in ('none', 'sep') else [] for i, g in enumerate(gates)]
        self.mid_secrets = [[secret(name, 'mid', i, j) for j in range(2)] if g['mid'] != 'sep' else [] for i, g in enumerate(gates)]
        self.sched_secrets = [secret(name, 'sched', j) for j in range(len(sched[1]))] if sched else []

    def spec(self):
        w = []
        if self.sched:
            tree, rows = self.sched
            w += ['sched', str(len(rows[0]))] + tree_words(tree, [[hash160(s).hex()] + [str(c) for c in row] for s, row in zip(self.sched_secrets, rows)])
        for i, g in enumerate(self.gates):
            w += ['gate']
            if g['lead'] in ('none', 'sep'): w += ['lead', g['lead']]
            else: w += ['lead', 'choice'] + tree_words(g['lead'][0], [[str(f), hash160(s).hex()] for f, s in zip(g['lead'][1], self.lead_secrets[i])])
            lock = self.locks[i]
            payload = lambda leaf: [hash160(lock.opening(0, leaf, lock.n - 1 - j)).hex() for j in range(lock.n)]
            def bank_words(t): return ['L'] + payload(t[1]) if t[0] == 'L' else ['N'] + bank_words(t[1]) + bank_words(t[2])
            w += ['bank', str(g['n'])] + bank_words(bank_tree(0, g['banks']))
            eq = 'eq' if g.get('exact') else ''
            w += ['cap', 'alt' + eq] if g['cap'] == 'alt' else ['cap', 'fixed' + eq, str(g['cap'])]
            if g['mid'] == 'sep': w += ['mid', 'sep']
            else: w += ['mid', 'choice', str(g['mid'][0]), hash160(self.mid_secrets[i][0]).hex(), str(g['mid'][1]), hash160(self.mid_secrets[i][1]).hex()]
        return ' '.join(w + ['pad', 'none', 'fresh', self.fresh_pub.hex()])

    def take(self, lean):
        """The script and, from the separators in the order of the script, the place of every branch."""
        self.script, self.prog = lean['script'], lean['prog']
        seps = iter(lean['seps'])
        self.lead_place, self.mid_place = [], []
        for g in self.gates:
            if g['lead'] == 'none': self.lead_place.append(None)                     # the script code stays where it was
            elif g['lead'] == 'sep': self.lead_place.append([next(seps)])
            else: self.lead_place.append([next(seps) if f else None for f in g['lead'][1]])
            self.mid_place.append([next(seps)] if g['mid'] == 'sep' else [next(seps) if f else None for f in g['mid']])
        assert next(seps, None) is None


def baseline_spec(exact=False):
    """The layout of section 4c's baseline, with stand-ins for the hashes: a block of three schedules; a first gate
    with a separator, a table of 32 and the limit 67; three gates with first choices of 3, 4 and 4, middle choices of
    2, tables of 30, 30 and 45, and their limit from the alt stack. The reader's script of this layout has 3,573
    bytes and 201 counted operations (the note, section 4d). exact: the later baseline, with an exact length at
    every gate and a first choice of 4 at the second gate too: 3,594 bytes and 201 operations."""
    count = [0]
    def h():
        count[0] += 1
        return hashlib.sha256(str(count[0]).encode()).hexdigest()[:40]
    def bank(lo, hi, n):
        if hi - lo == 1: return ['L'] + [h() for _ in range(n)]
        mid = (lo + hi) // 2
        return ['N'] + bank(mid, hi, n) + bank(lo, mid, n)
    w = ['sched', '3'] + tree_words(N3, [[h(), '66', '67', '67'], [h(), '67', '66', '67'], [h(), '67', '67', '66']])
    eq = 'eq' if exact else ''
    w += ['gate', 'lead', 'sep', 'bank', '16'] + bank(0, 2, 16) + ['cap', 'fixed' + eq, '67', 'mid', 'sep']
    for tree, leaves_n, banks, n in ((N4 if exact else N3, 4 if exact else 3, 2, 15), (N4, 4, 2, 15), (N4, 4, 3, 15)):
        w += ['gate', 'lead', 'choice'] + tree_words(tree, [['1', h()] for _ in range(leaves_n)])
        w += ['bank', str(n)] + bank(0, banks, n) + ['cap', 'alt' + eq, 'mid', 'choice', '1', h(), '1', h()]
    return ' '.join(w + ['pad', 'none', 'fresh', '02' + '11' * 32])


def lean_emit(locks):
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
        f.write('\n'.join([lock.spec() for lock in locks] + [baseline_spec(), baseline_spec(exact=True)]))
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
        if kind == 'script': cur = dict(script=bytes.fromhex(rest))
        elif kind == 'words':
            words = rest.split()
            cur['ops'] = sum(1 for w in words if not w.startswith(('push:', 'num:')))     # what Bitcoin counts: all but pushes
            cur['seps'] = [int(w[4:]) for w in words if w.startswith('sep:')]
            cur['prog'], end = parse(words, 0)
            assert end == len(words)
        elif kind == 'end': res.append(cur)
    if len(res) != len(locks) + 2: sys.exit('XEmitCheck.lean printed another number of locks')
    return res


# ------------------------------------------------------------------ the model's verdict: XScript.lean, in Python

def parse(words, i):
    """The printed script as a tree: an opcode, a separator with its place, or ('if', then, else)."""
    out = []
    while i < len(words) and words[i] not in ('else', 'endif'):
        if words[i] == 'if':
            thn, i = parse(words, i + 1)
            els = []                                                    # an OP_IF with no OP_ELSE: Prog.when
            if words[i] == 'else': els, i = parse(words, i + 1)
            assert words[i] == 'endif'
            out.append(('if', thn, els)); i += 1
        else:
            out.append(words[i]); i += 1
    return out, i


def xrun(prog, st, sig_ok):
    """xrun of XScript.lean. st: [stack with its top last, alt stack with its top last, start of the script code]."""
    for ins in prog:
        if isinstance(ins, tuple):
            if not st[0]: return False
            if not xrun(ins[1] if truthy(st[0].pop()) else ins[2], st, sig_ok): return False
        elif ins.startswith('sep:'): st[2] = int(ins[4:])
        elif ins == 'swap':
            if len(st[0]) < 2: return False
            st[0][-1], st[0][-2] = st[0][-2], st[0][-1]
        elif ins == '2rot':
            if len(st[0]) < 6: return False
            st[0].extend([st[0].pop(-6), st[0].pop(-5)])                    # the sixth, then the fifth, so the fifth is on top
        elif ins == 'toaltstack':
            if not st[0]: return False
            st[1].append(st[0].pop())
        elif ins == 'fromaltstack':
            if not st[1]: return False
            st[0].append(st[1].pop())
        elif ins == 'depth':
            if len(st[0]) >= 1 << 31: return False
            st[0].append(of_num(len(st[0])))
        elif not base_step(ins, st[0], st[2], sig_ok): return False
    return True


def model_accepts(lock, tx, items):
    if len(items) > 1000 or any(len(i) > 520 for i in items): return False          # Core's two limits on a witness
    sig_ok = lambda sep, sig, key: check_sig(tx, 0, lock.script[sep:], sig, key)
    st = [list(items), [], 0]
    return xrun(lock.prog, st, sig_ok) and len(st[0]) == 1 and truthy(st[0][0])


# ------------------------------------------------------------------ the owner

def bound(cap): return (1 << (8 * (cap - 37) - 1)) - 1


def solve(lock, tx, rng):
    """Vary the locktime until some schedule and, at every gate, some branches and an opening pass. Returns the
    schedule, the gates' solutions and the place of the last separator that ran."""
    scheds = range(len(lock.sched[1])) if lock.sched else [None]
    def gates_from(i, sep, caps):
        if i == len(lock.gates): return [], sep
        g, owner = lock.gates[i], lock.owners[i]
        cap = g['cap'] if g['cap'] != 'alt' else caps[lock.alt.index(i)]
        owner.lock.bounds[0] = bound(cap)
        leads = [(None, sep)] if lock.lead_place[i] is None else [(j, p if p is not None else sep) for j, p in enumerate(lock.lead_place[i])]
        for j, pos_x in rng.sample(leads, len(leads)):
            x = digest(tx, 0, lock.script[pos_x:], LABEL_SATS, 1)
            mids = [(j2, p if p is not None else pos_x) for j2, p in enumerate(lock.mid_place[i])]
            for j2, pos_y in rng.sample(mids, len(mids)):
                y = digest(tx, 0, lock.script[pos_y:], LABEL_SATS, 1)
                sol = owner.gate(0, x, y)
                if sol is None: continue
                if g.get('exact') and min(sol[4], N - sol[4]) <= bound(cap - 1): continue     # T would be shorter than the gate asks
                rest = gates_from(i + 1, pos_y, caps)
                if rest is None: continue
                return [dict(lead=j, mid=j2, cap=cap, sol=(x, y) + sol)] + rest[0], rest[1]
        return None
    while True:
        tx.locktime = rng.randrange(1 << 31)
        for s in rng.sample(list(scheds), len(scheds)):
            got = gates_from(0, 0, lock.sched[1][s] if lock.sched else None)
            if got is not None: return s, got[0], got[1]


def sel_items(tree, j):
    """The items for leaf j of a tree, bottom first: the item for the outer OP_IF is the last."""
    return [ONE if b else ZERO for b in reversed(leaves(tree)[j])]


def gate_fields(lock, i, s, forms=(0, 0)):
    g = lock.gates[i]
    lock.owners[i].lock.bounds[0] = bound(s['cap'])
    it = lock.owners[i].gate_items(0, s['sol'], forms)
    it['lead'] = [] if s['lead'] is None or g['lead'] == 'sep' else [lock.lead_secrets[i][s['lead']]] + sel_items(g['lead'][0], s['lead'])
    it['mid'] = [] if g['mid'] == 'sep' else [lock.mid_secrets[i][s['mid']], ONE if s['mid'] == 0 else ZERO]
    it['lead_leaf'], it['mid_leaf'] = s['lead'], s['mid']
    return it


def last_sig(lock, tx, pos, ty, rng):
    z = digest(tx, 0, lock.script[pos:], LABEL_SATS, ty)
    while True:
        k = rng.randrange(1, N)
        r = mul_g(k)[0] % N
        s = (z + r * FRESH) * pow(k, -1, N) % N
        if r and s: return der_sig(r, min(s, N - s), ty)


def sched_items(lock, s):
    return [] if s is None else [lock.sched_secrets[s]] + sel_items(lock.sched[0], s)


def witness(lock, sched, gates, last):
    """Bottom first: the last signature; for each gate from the last to the first its middle secret and selector, T,
    A, H, B, the index, the bank items, the lead's secret and items; then the schedule's secret and items."""
    items = [last]
    for g in reversed(gates):
        items += g['mid'] + [g['T'], g['A'], g['H'], g['B'], g['index']] + g['sel'] + g['lead']
    return items + sched


def change(lock, tx, s, gates, last, pos, rng):
    """One change to a spend that passes. Returns (name, transaction, items)."""
    gates, tx2 = copy.deepcopy(gates), copy.deepcopy(tx)
    sched = sched_items(lock, s)
    i = rng.randrange(len(gates))
    it, g = gates[i], lock.gates[i]
    done = lambda name: (name, tx2, witness(lock, sched, gates, last))
    other_form = lambda v: rng.choice([b'\x02', b'\x00\x01', b'\x80\x00', b'\xff' * 9]) if truthy(v) else rng.choice([b'\x00', b'\x80', b'\x00\x00'])
    kind = rng.randrange(20)
    if kind == 0: return done('unchanged')
    if kind == 1:
        for h in gates:
            h['lead'] = h['lead'][:1] + [other_form(v) for v in h['lead'][1:]]
            h['mid'] = h['mid'][:1] + [other_form(v) for v in h['mid'][1:]]
        sched = sched[:1] + [other_form(v) for v in sched[1:]]
        return done('branch items in another form, same truth value')
    if kind in (2, 3, 4) and it['lead']:
        n_leaves = len(g['lead'][1])
        j = (it['lead_leaf'] + rng.randrange(1, n_leaves)) % n_leaves
        if kind == 2: it['lead'] = it['lead'][:1] + sel_items(g['lead'][0], j); return done('first choice: another branch, the secret of the one shown')
        if kind == 3: it['lead'] = [lock.lead_secrets[i][j]] + sel_items(g['lead'][0], j); return done('first choice: another branch with its own secret')
        it['lead'] = [secret('wrong', rng.random())] + it['lead'][1:]; return done('first choice: a wrong secret')
    if kind in (5, 6, 7) and it['mid']:
        j = 1 - it['mid_leaf']
        if kind == 5: it['mid'] = [it['mid'][0], ONE if j == 0 else ZERO]; return done('middle choice: the other branch, the secret of the one shown')
        if kind == 6: it['mid'] = [lock.mid_secrets[i][j], ONE if j == 0 else ZERO]; return done('middle choice: the other branch with its own secret')
        it['mid'] = [secret('wrong', rng.random()), it['mid'][1]]; return done('middle choice: a wrong secret')
    if kind in (8, 9, 10) and lock.sched:
        j = (s + rng.randrange(1, len(lock.sched[1]))) % len(lock.sched[1])
        if kind == 8: sched = sched_items(lock, j); return done('another schedule with its own secret')
        if kind == 9: sched = sched[:1] + sel_items(lock.sched[0], j); return done('another schedule, the secret of the one shown')
        sched = [secret('wrong', rng.random())] + sched[1:]; return done('schedule: a wrong secret')
    r, sv, ty = parse_sig(it['T'])
    if kind == 11: it['T'] = der_sig(r, N - sv, ty); return done('the other form of T')
    if kind == 12: it['T'] = it['T'][:-1] + bytes([rng.choice([0, 2, 3, 0x81, 0x83])]); return done('type byte of T changed')
    if kind == 13: it['A'], it['B'] = it['B'], it['A']; return done('keys exchanged')
    if kind == 14: it[rng.choice('AB')] = key_bytes(mul_g(rng.randrange(1, N)), rng.randrange(3)); return done('a key replaced by another point')
    if kind == 15:
        for h in gates:
            for f in 'AB': h[f] = key_bytes(parse_key(h[f]), rng.randrange(3))
        return done('keys in other encodings')
    if kind == 16:
        items = witness(lock, sched, gates, last)
        return rng.choice([('an item more at the bottom', tx2, [ONE] + items), ('an item more on top', tx2, items + [ONE])])
    if kind == 17:
        items = witness(lock, sched, gates, last)
        del items[rng.randrange(len(items))]
        return 'an item less', tx2, items
    if kind == 18:
        tx2.vout[0] = (tx2.vout[0][0] - 1, tx2.vout[0][1])
        return 'an output changed, last signature remade', tx2, witness(lock, sched, gates, last_sig(lock, tx2, pos, 1, rng))
    if kind == 19:
        return 'last signature of another type', tx2, witness(lock, sched, gates, last_sig(lock, tx2, pos, rng.choice([2, 3, 0x81, 0x83]), rng))
    return done('unchanged')


def judge_lock(lock, bases, changes, seed, port):
    rng = random.Random(seed)
    rules.p2wsh_reveal.RPC_PORT = port
    lib, node = Library(), Node()
    tally, wrong = {}, []
    try:
        (coin,), _ = node.fund([lock.script])
        def judge(kind, tx, items):
            tx.wit[0] = list(items) + [lock.script]
            model = model_accepts(lock, tx, items)
            library = lib.accepts(lock.script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            t = tally.setdefault(kind, [0, 0, 0])
            t[0] += 1; t[1] += model; t[2] += core
            if model != core or (library is not None and library != core): wrong.append((lock.name, kind, model, core, library))
        for _ in range(bases):
            tx = Tx()
            tx.vin.append(coin); tx.wit.append([])
            tx.vout.append((1_000, b'\x00\x14' + b'\x11' * 20))
            s, sols, pos = solve(lock, tx, rng)
            gates = [gate_fields(lock, i, sol, (rng.randrange(3), rng.randrange(3))) for i, sol in enumerate(sols)]
            last = last_sig(lock, tx, pos, 1, rng)
            judge('unchanged', tx, witness(lock, sched_items(lock, s), gates, last))
            for _ in range(changes):
                kind, tx2, items = change(lock, tx, s, gates, last, pos, rng)
                judge(kind, tx2, items)
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    return tally, wrong, lib.proc is not None


def main():
    t0 = time.time()
    bases, changes = (3, 20) if '--quick' in sys.argv else (6, 32)
    locks = [XLock(*spec) for spec in LOCKS]
    emitted = lean_emit(locks)
    for lock, lean in zip(locks, emitted): lock.take(lean)
    base, exact = emitted[-2], emitted[-1]
    same_size = (len(base['script']), base['ops'], len(exact['script']), exact['ops']) == (3573, 201, 3594, 201)
    print(f"1. The layout. The baseline of section 4c, written out by XLock.lean with stand-ins for its hashes: {len(base['script']):,} bytes and "
          f"{base['ops']} counted operations. The reader's script of this layout: 3,573 and 201.")
    print(f"   The same with an exact length at every gate and a first choice of 4 at the second: {len(exact['script']):,} bytes and {exact['ops']} "
          f"operations. The reader's: 3,594 and 201. {'Both the same.' if same_size else 'NOT the same.'}")
    if '--layout' in sys.argv: sys.exit(0 if same_size else 1)
    print('\n2. The verdict. The script that XLock.lean writes out, run by the model and by Bitcoin Core.')
    rows, total, accepted, wrong, with_lib = {}, 0, 0, [], True
    for i, lock in enumerate(locks):
        tally, bad, has_lib = judge_lock(lock, bases, changes, 2030 + i, 18770 + i)
        wrong += bad; with_lib &= has_lib
        cases, acc = sum(t[0] for t in tally.values()), sum(t[2] for t in tally.values())
        total += cases; accepted += acc
        print(f'   {lock.name:72} {len(lock.gates)} gates, {len(lock.script):5,} bytes: {cases:4} cases, {acc:3} accepted')
        for kind, t in tally.items():
            r = rows.setdefault(kind, [0, 0, 0])
            for j in range(3): r[j] += t[j]
    print('   Judges: an unmodified node asked for block validity' + (", and Bitcoin Core's consensus library." if with_lib else '; the consensus library was NOT built and not asked.'))
    print(f"\n   {'the change':66} {'cases':>6} {'model':>6} {'node':>6}")
    for kind in sorted(rows): print(f'   {kind:66} {rows[kind][0]:6} {rows[kind][1]:6} {rows[kind][2]:6}')
    print(f'\n   {total:,} cases, {accepted:,} accepted by the node and {total - accepted:,} refused; the model and Bitcoin Core disagree in {len(wrong)}')
    for w in wrong[:20]: print('   DISAGREE', w)
    print(f'\n{time.time() - t0:.0f} s')
    print('FAILED' if wrong or not same_size else 'all checks passed')
    sys.exit(1 if wrong or not same_size else 0)


if __name__ == '__main__':
    main()
