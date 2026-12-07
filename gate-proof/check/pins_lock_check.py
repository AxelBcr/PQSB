#!/usr/bin/env python3
"""
pins_lock_check.py: the Lean model of the P2WSH lock with pins (gate-proof/lean/GateProof/Pins.lean) against the scripts
that qsb2/p2wsh_pins.py builds, against an unmodified Bitcoin Core and its consensus library, and contract 6 on the node.

The builder is qsb2/p2wsh_pins.py on the branch pqai-btc-pins, read from a worktree named by QSB2_PINS_TREE
(p2wsh_pins_levels.py). Its locks are built from a public label: test locks, never funded anywhere but on a throwaway
regtest node.

1. The bytes. Every level of p2wsh_pins_levels.LEVELS (77, 79, 80, 85, 87, 88, 93, 95 of p2wsh_pins.LEVELS and the
   paper's third SegWit profile, 91), at their lengths and with every gate at 59 bytes, described to Lean by their
   commitments, the number of pins, their lengths and their key (a `pinlock` line of XEmitCheck.lean). The model's script
   has to be the builder's byte for byte, every separator has to set the place that the builder records (Lock.codes),
   and the parser of PinsBytes.lean has to read the builder's bytes back as the model's script.
2. The verdict. The script that Pins.lean writes out is run by an interpreter for the words that Lean printed (with
   OP_ADD and OP_RIPEMD160 added to xlock_model_check.py's), and an unmodified Bitcoin Core is asked for block validity of
   the same spend, Bitcoin Core's consensus library too when ../../verifier is built. Levels 80 and 88 (nine positions,
   four pins), and one lock of each layout of eight positions: level 77 (99 commitments, five pins), level 79 (88, six
   pins) and the third profile, 91 (110, four pins); every gate at 59 bytes. The witnesses:
     * the honest spend;
     * each pinned index at every value from 0 to past the depth of the stack;
     * at each pin, an item planted in the witness equal to RIPEMD160 of the tag, the index set so that the pin's pick
       takes it: every place and every index value tried in the model, and those that pass the pin judged by the node;
       then the same with one more item of the witness taken out, so that the later picks pass;
     * at each pin, the tag replaced by SHA256 of a gate's own opening, by another pin's tag, and by a commitment;
     * two pinned positions with their openings exchanged, and an opening moved from an unpinned position to a pinned
       one, with the indexes and the tags that a party with the spend would use.
   For each refused witness the model's run says where it ended.
3. The walk of claim 3. On a small lock (a pool of 14, 5 positions, 2 pins), the picks of p2wsh_pins.py alone
   (`script_of(..., gates=False)`), every order of one spend's openings with every tag the party could show, judged by
   the node and the library. The orders accepted, with some choice of tags, are those that Lean's `pwalk` takes, and
   their number is Lean's `arrangements`; both are run by XEmitCheck.lean, not computed in Python.
4. The variant with the tag next to the pool (`pinnear` of XEmitCheck.lean, not a lock that anyone builds): a witness
   whose first pin is met with no tag, by an item of the witness whose RIPEMD160 is the commitment that the tag's fetch
   reads from the pool. The variant accepts it, in the model and on the node. The lock of Pins.lean refuses the same
   attempt: the run ends in the first gate.
5. Contract 6: OP_HASH160 of an item is OP_RIPEMD160 of OP_SHA256 of it, on the node and the library, for items of 0,
   1, 20, 32, 33 and 75 bytes.

    QSB2_PINS_TREE=../qsb2-pins-tree python3 pins_lock_check.py --bytes                                 # part 1, no node
    QSB2_PINS_TREE=../qsb2-pins-tree BITCOIN_BIN=/path/to/bitcoin/bin python3 pins_lock_check.py --quick     # about 3 min
    QSB2_PINS_TREE=../qsb2-pins-tree BITCOIN_BIN=/path/to/bitcoin/bin python3 pins_lock_check.py             # about 15 min
"""
import copy
import hashlib
import itertools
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
import p2wsh_pins_levels  # noqa: E402

PICK_U, PICK_P = 7, 14               # words of a position without a pin; of a pinned one, without its <i> OP_ADD
GATE_WORDS = 14


def ripemd(b): return hashlib.new('ripemd160', b).digest()
def sha(b): return hashlib.sha256(b).digest()
def h160(b): return ripemd(sha(b))


# ------------------------------------------------------------------ Lean

def lean_run(lines):
    """Runs XEmitCheck.lean on the lines. Returns one dict per `end`."""
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
        f.write('\n'.join(lines))
    try:
        env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ['PATH'])
        out = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join('..', 'check', 'XEmitCheck.lean'), f.name],
                             cwd=LEAN, env=env, capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if out.returncode: sys.exit('XEmitCheck.lean failed:\n' + out.stdout[-2000:] + out.stderr[-2000:])
    res, cur = [], {}
    for line in out.stdout.splitlines():
        kind, _, rest = line.partition(' ')
        if kind == 'script': cur['script'] = bytes.fromhex(rest)
        elif kind == 'words':
            cur['words'] = rest.split()
            cur['ops'] = sum(1 for w in cur['words'] if not w.startswith(('push:', 'num:')))
            cur['seps'] = [int(w[4:]) for w in cur['words'] if w.startswith('sep:')]
        elif kind == 'parsed': cur['parsed'] = rest
        elif kind == 'walk': cur.setdefault('walk', []).append(rest == '1')
        elif kind == 'arrangements': cur['arrangements'] = int(rest)
        elif kind == 'end': res.append(cur); cur = {}
    if len(res) != len(lines): sys.exit('XEmitCheck.lean printed another number of results')
    return res


# ------------------------------------------------------------------ the model's run, word by word

def pstep(w, st, sep, sig_ok):
    """pstep of Pins.lean: OP_ADD and OP_RIPEMD160, and stepOp of Script.lean for the rest."""
    from banked_model_check import num_of, of_num, step
    if w == 'add':
        if len(st) < 2: return False
        kb, ka = num_of(st.pop()), num_of(st.pop())
        if ka is None or kb is None: return False
        st.append(of_num(ka + kb)); return True
    if w == 'ripemd160':
        if not st: return False
        st.append(ripemd(st.pop())); return True
    return step(w, st, sep, sig_ok)


def trace(words, items, sig_ok, probe=None):
    """The model's run on a stack, top last: (accepted, index of the word where it failed, or None if every word ran).
    probe = (word index, item): also says whether, right after that word, the top of the stack is that very item
    (the same object), and then returns (accepted, index, taken)."""
    from gate_rules_check import truthy
    st, sep, taken = list(items), 0, False
    if len(items) > 1000 or any(len(i) > 520 for i in items): return (False, -1, False) if probe else (False, -1)
    for i, w in enumerate(words):
        if w.startswith('sep:'): sep = int(w[4:]); continue
        if not pstep(w, st, sep, sig_ok): return (False, i, taken) if probe else (False, i)
        if probe and i == probe[0]: taken = bool(st) and st[-1] is probe[1]
    ok = len(st) == 1 and truthy(st[0])
    return (ok, None, taken) if probe else (ok, None)


def regions(lock):
    """(first word, last word + 1, name) of each part of the script, in the order of the words."""
    out, at = [], lock.n
    out.append((0, at, 'the pushes'))
    for i in range(lock.h):
        w = (PICK_P + (2 if i else 0)) if i < lock.k else PICK_U
        out.append((at, at + w, f'pick {i}')); at += w
    left = lock.n - lock.h - lock.k
    d = left // 2 + left % 2
    out.append((at, at + d, 'the drops')); at += d
    for i in range(lock.h):
        out.append((at, at + GATE_WORDS, 'the first gate' if i == 0 else f'gate {i}')); at += GATE_WORDS
    out.append((at, 10 ** 9, 'the end'))
    return out


def where(lock, i, model=True):
    if i is None: return 'accepted' if model else 'the end, more than one item left'
    if i < 0: return 'the witness limits'
    for a, b, name in regions(lock):
        if a <= i < b: return name
    return 'the end'


def pin_roll_word(lock, i):
    """The index of the word with which pinned position i's pin takes its item."""
    start = regions(lock)[1 + i][0]
    return start + (9 if i == 0 else 11)


def rank(lock, i):
    """How far a run got: the index of its region."""
    if i is None: return 10 ** 6
    for j, (a, b, _) in enumerate(regions(lock)):
        if a <= i < b: return j
    return 10 ** 5


# ------------------------------------------------------------------ spends

def search(lock, tx, rng, amount):
    a = p2wsh_pins_levels_adapter(tx, amount)
    while True:
        tx.locktime = rng.randrange(500_000_000)
        sol = lock.try_tx(a, amount)
        if sol and lock.items_ok(a, amount, sol): return sol


def p2wsh_pins_levels_adapter(tx, amount):
    import gate_rules_check as rules

    class A:
        def bip143_digest(self, index, code, amt):
            head, tail = rules.sighash(tx, 0, code, amount, 1)
            return int.from_bytes(rules.sha256d(head + tail), 'big')
    return A()


class Spend:
    """An honest spend of a pin lock, as groups by position, top first: idx B H A T [tag]; and the last signature."""

    def __init__(self, lock, tx, sol, amount):
        a = p2wsh_pins_levels_adapter(tx, amount)
        wit = lock.witness(a, amount, sol)[:-1]
        self.lock, self.sol = lock, sol
        self.last = wit[0]
        self.groups, at = [], len(wit)
        for i in range(lock.h):
            size = 6 if i < lock.k else 5
            g = wit[at - size:at]; at -= size
            top_first = list(reversed(g))                  # idx B H A T [tag]
            self.groups.append(top_first)
        assert at == 1
        pins = __import__('qsb2.p2wsh_pins', fromlist=['picks'])
        self.idx, self.tag_places = pins.picks(lock.n, lock.k, [j for j, _ in sol])

    def items(self, groups=None, last=None, bottom=()):
        """The witness, bottom first: bottom items, the last signature, then the groups, the first position's on top."""
        groups = groups if groups is not None else self.groups
        out = list(bottom) + [last if last is not None else self.last]
        for g in reversed(groups): out += list(reversed(g))
        return out


def num(v):
    from qsb2.script import encode_num
    return encode_num(v)


def witnesses(sp, rng, quick, words, sig_ok_for):
    """(kind, items bottom first) for part 2. `words` and `sig_ok_for` let the search for planted items run the model."""
    lock, n, h, k = sp.lock, sp.lock.n, sp.lock.h, sp.lock.k
    yield 'honest', sp.items()
    entries = [j for j, _ in sp.sol]
    # each pinned index at every value
    for i in range(k):
        depth = n + len(sp.items()) + 2
        for v in (range(depth) if not quick else sorted(set(range(0, depth, 7)) | {sp.idx[i], depth - 1})):
            g = copy.deepcopy(sp.groups); g[i][0] = num(v)
            kind = ('a pinned index, the honest value' if v == sp.idx[i] else
                    'a pinned index at another entry of the pool' if v < n - 2 * i else
                    'a pinned index below the pool' if v < depth - 2 else 'a pinned index past the stack')
            yield kind, sp.items(g)
    # tags replaced
    for i in range(k):
        for j in range(h):
            g = copy.deepcopy(sp.groups); g[i][5] = sha(sp.groups[j][2])
            yield 'a pin\'s tag replaced by SHA256 of a gate\'s own opening', sp.items(g)
        for j in range(k):
            if j == i: continue
            g = copy.deepcopy(sp.groups); g[i][5] = sp.groups[j][5]
            yield 'a pin\'s tag replaced by another pin\'s tag', sp.items(g)
        g = copy.deepcopy(sp.groups); g[i][5] = lock.coms[rng.randrange(n)]
        yield 'a pin\'s tag replaced by a commitment', sp.items(g)
    # openings exchanged, with the indexes and tags a party would use
    known = {lock.tags[t]: t for t in sp.tag_places}
    known.update({lock.tags[e]: e for e in entries})

    def reorder(perm):
        order = [entries[p] for p in perm]
        pool, idx, tags = list(range(n)), [], []
        for pos, e in enumerate(order):
            if e not in pool:                                  # a pin before took this entry: no index can name it
                idx.append(0)
                if pos < k: tags.append(sp.groups[pos][5])
                continue
            d = pool.index(e); pool.pop(d); idx.append(d)
            if pos < k:
                if d + pos < len(pool):
                    c = pool.pop(d + pos)
                    tags.append(lock.tags[c] if lock.tags[c] in known else sp.groups[pos][5])
                else: tags.append(sp.groups[pos][5])
        g = copy.deepcopy(sp.groups)
        for pos in range(h):
            g[pos][0] = num(idx[pos]); g[pos][2] = sp.groups[perm[pos]][2]
            if pos < k: g[pos][5] = tags[pos]
        return sp.items(g)
    for a, b in itertools.combinations(range(k), 2):
        perm = list(range(h)); perm[a], perm[b] = perm[b], perm[a]
        yield 'two pinned positions with their openings exchanged', reorder(perm)
    for a in range(k):
        for b in range(k, h):
            perm = list(range(h)); perm[a], perm[b] = perm[b], perm[a]
            yield 'an opening moved from an unpinned position to a pinned one', reorder(perm)
    yield rng.choice([('an item more at the bottom', [b'\x01'] + sp.items()), ('an item more on top', sp.items() + [b'\x01'])])


def deep_spend(lock, tx, rng, amount, i):
    """A transaction and an order of entries at which pinned position i takes an entry so deep in the pool that the
    entry i places below it is no entry of the pool, and every other position picks as the lock does. A party with one
    spend may try such an order; the signer never makes one. Returns (digests, entries, indexes, pin entries)."""
    a = p2wsh_pins_levels_adapter(tx, amount)
    n, h, k = lock.n, lock.h, lock.k
    for _ in range(200_000):
        tx.locktime = rng.randrange(500_000_000)
        dig = [a.bip143_digest(0, lock.script[c:], amount) for c in lock.codes]
        cand = [lock.matches(dig[j + 1], dig[j], lock.D[j]) for j in range(h)]
        if not all(cand): continue
        out = []

        def go(j, pool):
            if j == h: return True
            for e, sgn in cand[j]:
                if e not in pool or any(e == x[0] for x in out): continue
                d = pool.index(e); p2 = pool[:d] + pool[d + 1:]
                pin = None
                if j < k and j != i:
                    if d + j >= len(p2): continue
                    pin = p2[d + j]; p2 = p2[:d + j] + p2[d + j + 1:]
                if j == i and d + j < len(p2): continue                    # position i: no entry i places below
                # the pin then takes item d + i - |pool| of what the earlier positions left above this one's items:
                # B H A T of each earlier position. An earlier position reads its own opening H, so the planted item
                # can stand in for B, A or T only
                if j == i and (d + j - len(p2)) % 4 == 1: continue
                out.append((e, sgn, d, pin))
                if go(j + 1, p2): return True
                out.pop()
            return False
        if go(0, list(range(n))):
            return dig, [(e, s) for e, s, _, _ in out], [d for _, _, d, _ in out], [p for _, _, _, p in out]
    return None


def planted(lock, tx, words, rng, quick, amount):
    """At each pin, an item planted in the witness equal to RIPEMD160 of the tag, the index set so that the pin's pick
    takes it; then the same with the rest of the witness shifted so that the later picks pass. The position takes an
    entry deep in the pool (deep_spend), so that its pin reads below the pool. Every place of the planted item, of the
    tag and of one item taken out is tried in the model; a witness is kept if the pin's pick takes the planted item (the
    same object), and the one that gets furthest is judged by the node."""
    from gate_rules_check import check_sig
    from qsb2 import ecc, predicate as pr
    n, h, k = lock.n, lock.h, lock.k
    for i in range(k):
        got = deep_spend(lock, tx, rng, amount, i)
        if got is None: continue
        dig, sol, idx, pins = got
        t = sha(bytes([i]) + b' a tag that the party chose')
        last = ecc.der(*ecc.sign(lock.key, dig[-1]))
        groups = []
        for j, (e, sgn) in enumerate(sol):
            T, A, B = pr.items(dig[j + 1], dig[j], lock.s[e], sgn)
            tag = t if j == i else (lock.tags[pins[j]] if j < k else None)
            groups.append([num(idx[j]), B, lock.openings[e], A, T] + ([tag] if j < k else []))
        base = [last]
        for g in reversed(groups): base += list(reversed(g))
        sig_ok_for = lambda items: (lambda sep, sig, key: check_sig(tx, 0, lock.script[sep:], sig, key))
        probe_at = pin_roll_word(lock, i)
        best_plain, best_shift = None, None
        P = ripemd(t)
        for q in range(len(base) + 1):
            items = base[:q] + [P] + base[q:]
            ok, at, taken = trace(words, items, sig_ok_for(items), (probe_at, P))
            if best_plain is None or (taken, rank(lock, at)) > (best_plain[2], rank(lock, best_plain[0])):
                best_plain = (at, items, taken)
            # one item out, so that the places below it move up by one: the pin's pick can take the planted item and
            # the later picks find their items, the pool being one commitment longer than the script counts
            for d in range(len(items)):
                if items[d] is P or items[d] is t: continue
                it2 = items[:d] + items[d + 1:]
                ok2, at2, taken2 = trace(words, it2, sig_ok_for(it2), (probe_at, P))
                if taken2 and (best_shift is None or rank(lock, at2) > rank(lock, best_shift[0])):
                    best_shift = (at2, it2)
        if best_plain: yield 'a pin: an item planted equal to RIPEMD160 of the tag, where the pin\'s index points', best_plain[1]
        if best_shift: yield 'a pin: the same, the witness shifted so that the later picks pass', best_shift[1]


def judge(name, lock, words, rng, quick, port, amount):
    import p2wsh_reveal
    from gate_rules_check import Library, check_sig
    from p2wsh_reveal import Node, Tx
    p2wsh_reveal.RPC_PORT = port
    lib, node = Library(), Node()
    tally, wrong, ends = {}, [], {}
    try:
        (coin,), _ = node.fund([lock.script], amount)
        tx = Tx(); tx.vin.append(coin); tx.wit.append([])
        tx.vout.append((1_000, b'\x00\x14' + b'\x11' * 20))
        t0 = time.time()
        sol = search(lock, tx, rng, amount)
        sp = Spend(lock, tx, sol, amount)
        print(f'   {name}: a spend found in {time.time() - t0:.1f} s')
        sig_ok_for = lambda items: (lambda sep, sig, key: check_sig(tx, 0, lock.script[sep:], sig, key))
        for kind, items in itertools.chain(witnesses(sp, rng, quick, words, sig_ok_for),
                                           planted(lock, tx, words, rng, quick, amount)):
            tx.wit[0] = list(items) + [lock.script]
            model, at = trace(words, items, sig_ok_for(items))
            libv = lib.accepts(lock.script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            t = tally.setdefault(kind, [0, 0, 0, 0])
            t[0] += 1; t[1] += model; t[2] += core; t[3] += bool(libv)
            e = ends.setdefault(kind, {}); w = where(lock, at, model); e[w] = e.get(w, 0) + 1
            if model != core or (libv is not None and libv != core): wrong.append((name, kind, model, core, libv))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    return tally, wrong, ends, lib.proc is not None


# ------------------------------------------------------------------ part 3: the walk on a small lock

def walk_part(port, quick):
    import p2wsh_reveal
    from gate_rules_check import Library
    from p2wsh_reveal import Node, Tx
    from qsb2 import ecc, predicate as pr
    pins, _ = p2wsh_pins_levels.builder()
    p2wsh_reveal.RPC_PORT = port
    rng = random.Random(7); n, h, k = 14, 5, 2
    lib, node = Library(), Node()
    disagree, rows, spends = [], [], 1 if quick else 2
    try:
        for _ in range(spends):
            openings = [ecc.der(pr.r, rng.randrange(1 << 250, 1 << 254)) for _ in range(n)]
            coms = [h160(o) for o in openings]; tag_of = [sha(o) for o in openings]
            script = pins.script_of(coms, bytes(33), (59,) * h, k, gates=False)
            while True:
                entries = rng.sample(range(n), h); got = pins.picks(n, k, entries)
                if got: break
            known = [tag_of[t] for t in got[1]] + [tag_of[e] for e in entries]        # the spend's tags and every opening's own
            orders = list(itertools.permutations(entries))
            line = ['pwalk', str(k), str(len(known))] + [ripemd(t).hex() for t in known] + [str(n)] + [c.hex() for c in coms]
            line += [str(h)] + [coms[e].hex() for e in entries] + [str(len(orders))]
            for o in orders: line += [coms[e].hex() for e in o]
            lean = lean_run([' '.join(line)])[0]
            (coin,), _ = node.fund([script])
            accepted_orders = set()
            tries = 0
            for oi, order in enumerate(orders):
                shown_sets = list(itertools.product(known, repeat=k))
                if quick and not lean['walk'][oi]: shown_sets = rng.sample(shown_sets, 4)
                for shown in shown_sets:
                    w = picks_witness(n, k, order, shown, openings)
                    tx = Tx(); tx.vin.append(coin); tx.wit.append(w + [script])
                    tx.vout.append((1_000, b'\x00\x14' + b'\x22' * 20))
                    libv = lib.accepts(script, tx, 0)
                    core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
                    tries += 1
                    if libv is not None and libv != core: disagree.append(('library', order, shown))
                    if core: accepted_orders.add(order)
            lean_orders = {o for o, ok in zip(orders, lean['walk']) if ok}
            same = accepted_orders == lean_orders
            rows.append((tries, len(accepted_orders), len(lean_orders), lean['arrangements'],
                         pins.arrangements(n, h, k, entries, got[1]), same))
            if not same: disagree.append(('walk', sorted(accepted_orders ^ lean_orders)))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    print('\n3. The walk of claim 3: a pool of 14, 5 positions, 2 pins, the picks of p2wsh_pins.py alone, every order of a spend\'s')
    print('   openings with every tag the party could show (the spend\'s tags and every opening\'s own).')
    for tries, acc, lw, la, pa, same in rows:
        print(f'   {tries:5} witnesses judged by the node: {acc} orders accepted with some tags; Lean\'s pwalk takes {lw}, '
              f'Lean\'s arrangements {la}, p2wsh_pins.arrangements {pa}; the same orders: {"yes" if same else "NO"}')
    return disagree + [r for r in rows if not (r[1] == r[2] == r[3] == r[4] and r[5])]


def picks_witness(n, k, order, shown, openings):
    """A witness of the picks alone (p2wsh_pins.script_of with gates=False), bottom first, as tests/pins.py builds it."""
    pool, groups = list(range(n)), []
    for i, e in enumerate(order):
        d = pool.index(e) if e in pool else 0
        if e in pool: pool.pop(d)
        if i < k and d + i < len(pool): pool.pop(d + i)
        groups.append(([shown[i]] if i < k else []) + [openings[e], num(d)])
    return [x for g in reversed(groups) for x in g]


# ------------------------------------------------------------------ part 4: the variant with the tag next to the pool

def variant_part(lock, near, real, port, amount):
    """lock: a PinLock at 59 bytes. near, real: what Lean printed for the variant and for the lock of Pins.lean."""
    import p2wsh_reveal
    from gate_rules_check import Library, check_sig
    from p2wsh_reveal import Node, Tx
    from qsb2.script import separators_after
    p2wsh_reveal.RPC_PORT = port
    n, h, k = lock.n, lock.h, lock.k
    rng = random.Random(11)
    out = []
    lib, node = Library(), Node()
    try:
        for kind, info in (('variant', near), ('real', real)):
            lk = copy.copy(lock); lk.script = info['script']; lk.codes = [0] + separators_after(lk.script)
            (coin,), _ = node.fund([lk.script], amount)
            tx = Tx(); tx.vin.append(coin); tx.wit.append([])
            tx.vout.append((1_000, b'\x00\x14' + b'\x33' * 20))
            a = p2wsh_pins_levels_adapter(tx, amount)
            # a transaction at which position 0 can take the deepest entry, n - 1, and the others an order the picks take
            while True:
                tx.locktime = rng.randrange(500_000_000)
                dig = {}
                def D(i):
                    if i not in dig: dig[i] = a.bip143_digest(0, lk.script[lk.codes[i]:], amount)
                    return dig[i]
                cand = [lk.matches(D(i + 1), D(i), lk.D[i]) for i in range(h)]
                if not all(cand) or (n - 1) not in [j for j, _ in cand[0]]: continue
                sol = assign_after_deep(lk, cand, n)
                if sol: break
            dg = [D(i) for i in range(h + 1)]
            from qsb2 import ecc, predicate as pr
            items_of = [pr.items(dg[i + 1], dg[i], lk.s[j], e) for i, (j, e) in enumerate(sol)]
            pool = list(range(n)); pool.remove(n - 1); pool.remove(n - 2)        # position 0 takes n - 1; the fetch n - 2
            idx, tagp = [n - 1], [None]
            for i, (j, _) in enumerate(sol[1:], start=1):
                d = pool.index(j); pool.pop(d); idx.append(d)
                if i < k: tagp.append(pool.pop(d + i))
            X = ripemd(lk.coms[n - 2])                                           # RIPEMD160 of the commitment the fetch reads
            last = ecc.der(*ecc.sign(lk.key, dg[-1]))
            groups = []
            for i, (j, e) in enumerate(sol):
                T, A, B = items_of[i]
                tag = X if i == 0 else (lk.tags[tagp[i]] if i < k else None)
                if kind == 'variant':                                            # top first: tag idx B H A T
                    g = ([tag] if i < k else []) + [num(idx[i]), B, lk.openings[j], A, T]
                else:                                                            # the lock of Pins.lean: idx B H A T tag
                    g = [num(idx[i]), B, lk.openings[j], A, T] + ([tag] if i < k else [])
                groups.append(g)
            items = [last]
            for g in reversed(groups): items += list(reversed(g))
            tries = [items]
            if kind == 'real':                                                   # X at every place, the tag slot X or the commitment
                for slot in (X, lk.coms[n - 2]):
                    base = [slot if x == X else x for x in items]
                    tries += [base[:q] + [X] + base[q:] for q in range(len(base) + 1)]
            best = None
            for it in tries:
                tx.wit[0] = list(it) + [lk.script]
                sig_ok = lambda sep, sig, key: check_sig(tx, 0, lk.script[sep:], sig, key)
                model, at = trace(info['words'], it, sig_ok)
                if model: best = (model, at, it); break
                if best is None or rank(lk, at) > rank(lk, best[1]): best = (model, at, it)
            model, at, it = best
            tx.wit[0] = list(it) + [lk.script]
            libv = lib.accepts(lk.script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            out.append((kind, len(tries), model, where(lk, at, model), core, libv))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    print('\n4. The variant with each tag next to the pool, against the lock of Pins.lean. A witness whose first pin is met with')
    print('   no tag: position 0 takes the deepest entry; the pin takes an item of the witness equal to RIPEMD160 of the next')
    print('   commitment, which the variant\'s fetch of the tag reads from the pool.')
    for kind, nt, model, w, core, libv in out:
        print(f"   {'the variant' if kind == 'variant' else 'the lock of Pins.lean':24} {nt:3} witnesses tried, the furthest: model "
              f"{'accepts' if model else 'refuses, in ' + w}; node {'accepts' if core else 'refuses'}; library "
              f"{'-' if libv is None else 'accepts' if libv else 'refuses'}")
    ok = (out[0][2] and out[0][4] and out[0][5] is not False and not out[1][2] and not out[1][4] and not out[1][5])
    print(f"   The variant accepts, the lock refuses: {'yes' if ok else 'NO'}.")
    return [] if ok else ['variant']


def assign_after_deep(lk, cand, n):
    """An assignment for the variant test: position 0 takes entry n - 1; the tag's fetch then takes n - 2; the later
    positions pick as the lock does, each pin with an entry i places below."""
    out = [(n - 1, next(e for j, e in cand[0] if j == n - 1))]

    def go(i, pool):
        if i == lk.h: return True
        for j, e in cand[i]:
            if j in pool and all(j != x for x, _ in out):
                d = pool.index(j); p2 = pool[:d] + pool[d + 1:]
                if i < lk.k:
                    if d + i >= len(p2): continue
                    p2 = p2[:d + i] + p2[d + i + 1:]
                out.append((j, e))
                if go(i + 1, p2): return True
                out.pop()
        return False
    pool = [x for x in range(n) if x not in (n - 1, n - 2)]
    return list(out) if go(1, pool) else None



# ------------------------------------------------------------------ part 5: contract 6

def hash_part(port):
    import p2wsh_reveal
    from gate_rules_check import Library
    from p2wsh_reveal import Node, Tx, push
    p2wsh_reveal.RPC_PORT = port
    OP_HASH160, OP_SHA256, OP_RIPEMD160, OP_EQUAL, OP_DUP, OP_SWAP = 0xa9, 0xa8, 0xa6, 0x87, 0x76, 0x7c
    lib, node = Library(), Node()
    rows = []
    try:
        items = [b'', b'\x01', bytes(range(20)), sha(b'tag'), bytes(33), bytes(range(75))]
        scripts = []
        for x in items:
            # <x> OP_HASH160 <x> OP_SHA256 OP_RIPEMD160 OP_EQUAL, and the same with HASH160 against RIPEMD160 alone
            scripts.append(push(x) + bytes([OP_HASH160]) + push(x) + bytes([OP_SHA256, OP_RIPEMD160, OP_EQUAL]))
            scripts.append(push(x) + bytes([OP_HASH160]) + push(x) + bytes([OP_RIPEMD160, OP_EQUAL]))
        coins, _ = node.fund(scripts)
        for i, (script, coin) in enumerate(zip(scripts, coins)):
            tx = Tx(); tx.vin.append(coin); tx.wit.append([script])
            tx.vout.append((1_000, b'\x00\x14' + b'\x44' * 20))
            libv = lib.accepts(script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            x = items[i // 2]
            want = (h160(x) == ripemd(sha(x))) if i % 2 == 0 else (h160(x) == ripemd(x))
            rows.append((len(x), 'RIPEMD160 of SHA256' if i % 2 == 0 else 'RIPEMD160 alone', want, core, libv))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    print('\n5. Contract 6: OP_HASH160 of an item against OP_RIPEMD160 of OP_SHA256 of it, and against OP_RIPEMD160 alone.')
    bad = []
    for ln, what, want, core, libv in rows:
        print(f"   {ln:3} bytes, HASH160 = {what:20} expected {'yes' if want else 'no':3}; node {'yes' if core else 'no':3}; library "
              f"{'-' if libv is None else 'yes' if libv else 'no'}")
        if core != want or (libv is not None and libv != want): bad.append(ln)
    print(f"   OP_HASH160 is OP_RIPEMD160 after OP_SHA256, on the node{' and the library' if rows and rows[0][4] is not None else ''}: "
          f"{'yes' if not bad else 'NO'}.")
    return bad


# ------------------------------------------------------------------ main

def main():
    t0 = time.time()
    pins, note = p2wsh_pins_levels.builder()
    locks = {}
    for bits in p2wsh_pins_levels.LEVELS:
        locks[f'level {bits}'] = p2wsh_pins_levels.level_lock(bits)
        locks[f'level {bits}, every gate at 59'] = p2wsh_pins_levels.level_lock(bits, test=True)
    names = list(locks)
    lines = [p2wsh_pins_levels.spec(locks[k].script) for k in names]
    near_line = p2wsh_pins_levels.spec(locks['level 80, every gate at 59'].script, near=True)
    emitted = lean_run(lines + [near_line])
    near = emitted.pop()
    emitted = dict(zip(names, emitted))
    print(f'1. The bytes. {len(names)} locks of {note}, each described to Pins.lean by its commitments, its pins,')
    print('   its lengths and its key.')
    print(f"   {'lock':32} {'gates':>5} {'pins':>4} {'coms':>5} {'bytes':>6} {'ops':>4} {'seps':>4}  {'same bytes':>10} {'same places':>11} {'parser':>6}")
    bad = []
    for name in names:
        lock, lean = locks[name], emitted[name]
        same = lean['script'] == lock.script
        places = [0] + lean['seps'] == lock.codes
        parsed = lean.get('parsed') == 'same'
        if not (same and places and parsed and lean['ops'] == lock.ops() == 201): bad.append(name)
        print(f"   {name:32} {lock.h:5} {lock.k:4} {lock.n:5} {len(lock.script):6,} {lock.ops():4} {len(lean['seps']):4}  "
              f"{'yes' if same else 'NO':>10} {'yes' if places else 'NO':>11} {'same' if parsed else 'NOT':>6}")
    print(f"   {len(names) - len(bad)} of {len(names)}: the model's script is the builder's byte for byte, every separator sets the place that the")
    print("   builder records, and the parser of PinsBytes.lean reads the bytes back as the model's script.")
    if '--bytes' in sys.argv:
        print('FAILED' if bad else 'all checks passed')
        sys.exit(1 if bad else 0)

    quick = '--quick' in sys.argv
    from p2wsh_reveal import LABEL_SATS
    rng = random.Random(4421)
    print('\n2. The verdict. The script that Pins.lean writes out, run by the model and by Bitcoin Core. Every gate at 59 bytes.')
    judged = [f'level {b}, every gate at 59' for b in (80, 88, 77, 79, 91)]
    rows, wrong, ends_all, total, accepted, with_lib = {}, [], {}, 0, 0, True
    for i, name in enumerate(judged):
        tally, w, ends, has_lib = judge(name, locks[name], emitted[name]['words'], rng, quick, 18870 + i, LABEL_SATS)
        wrong += w; with_lib &= has_lib
        for kind, t in tally.items():
            r = rows.setdefault(kind, [0, 0, 0, 0])
            for j in range(4): r[j] += t[j]
        for kind, e in ends.items():
            d = ends_all.setdefault(kind, {})
            for kk, v in e.items(): d[kk] = d.get(kk, 0) + v
    print('   Judges: an unmodified node asked for block validity' + (", and Bitcoin Core's consensus library." if with_lib else '; the consensus library was NOT built and not asked.'))
    print(f"\n   {'the witness':76} {'cases':>5} {'model':>6} {'node':>5} {'lib':>4}  where the model's run ended")
    for kind, r in rows.items():
        total += r[0]; accepted += r[2]
        e = ', '.join(f'{kk} {v}' for kk, v in sorted(ends_all.get(kind, {}).items()))
        print(f'   {kind:76} {r[0]:5} {r[1]:6} {r[2]:5} {r[3]:4}  {e}')
    print(f'\n   {total:,} cases, {accepted:,} accepted by the node and {total - accepted:,} refused; the model and Bitcoin Core disagree in {len(wrong)}')
    for w in wrong[:20]: print('   DISAGREE', w)
    planted_ends = ends_all.get('a pin: an item planted equal to RIPEMD160 of the tag, where the pin\'s index points', {})
    shifted = ends_all.get('a pin: the same, the witness shifted so that the later picks pass', {})
    ok_planted = bool(planted_ends) and bool(shifted) and 'accepted' not in planted_ends and 'accepted' not in shifted \
        and set(shifted) <= {'the first gate'}
    print(f"   Planted items: {sum(planted_ends.values())} witnesses, none accepted. With one item taken out so that the pin's pick takes the")
    print(f"   planted item and the later picks pass: {sum(shifted.values())} witnesses, each ending in the first gate, where the commitment")
    print(f"   left on top is no key (nfirst_gate_fails): {'yes' if ok_planted else 'NO'}.")
    walk_bad = walk_part(18880, quick)
    var_bad = variant_part(locks['level 80, every gate at 59'], near, emitted['level 80, every gate at 59'], 18885, LABEL_SATS)
    hash_bad = hash_part(18890)
    print(f'\n{time.time() - t0:.0f} s')
    fail = bad or wrong or not ok_planted or walk_bad or var_bad or hash_bad
    print('FAILED' if fail else 'all checks passed')
    sys.exit(1 if fail else 0)


if __name__ == '__main__':
    main()
