#!/usr/bin/env python3
"""
noclamp_lock_check.py: the Lean model of the P2WSH lock without a clamp (gate-proof/lean/GateProof/NoClamp.lean)
against the scripts that qsb2/p2wsh.py builds, against an unmodified Bitcoin Core and its consensus library, and
contract 5 on the node.

The builder is qsb2/p2wsh.py on the branch pqai-btc-main, read from a worktree named by QSB2_TREE (p2wsh_levels.py).
Its locks are built from a public label: test locks, never funded anywhere but on a throwaway regtest node.

1. The bytes. For each of the eight levels of p2wsh.LEVELS, at its lengths and with every gate at 59 bytes, the lock
   is described to Lean by its commitments, its lengths and its key (an `npoollock` line of XEmitCheck.lean). The
   model's script has to be the builder's script byte for byte, every separator has to set the place that the
   builder records (Lock.codes), and XParse.lean has to read the builder's bytes back as the model's script.
2. The verdict. The script that NoClamp.lean writes out is run by an interpreter for the words that Lean printed
   (xlock_model_check.py), and an unmodified Bitcoin Core is asked for block validity (generateblock) of the same
   spend; Bitcoin Core's consensus library too when ../../verifier is built. Two locks, at the shapes of the levels
   (ten gates and 90 commitments, nine gates and 121), every gate at 59 bytes so that a search in Python finds a
   spend in seconds. The witnesses:
     * the honest spend;
     * the last index at every value from 0 to past the depth of the stack;
     * an item planted under the witness, HASH160 of a witness item, with the last index on it;
     * the same at every earlier pick; and at every earlier pick with the rest of the witness shifted so that the
       later picks pass (the pool is one commitment longer than the script counts).
   For each refused witness the model's run says where it ended: in the picks, or in the first gate. NoClamp.lean
   proves that a pick below the pool can end the run nowhere but there, or in a later pick.
3. Contract 5. A P2WSH output `<key> OP_CHECKSIG` spent with a valid signature, the key given in 20, 32, 33, 34, 64,
   65 and 66 bytes (and the hybrid form of 65): accepted only for 33 and 65, by the node, the library and the model.

    QSB2_TREE=../qsb2-tree python3 noclamp_lock_check.py --bytes                                  # part 1, no node
    QSB2_TREE=../qsb2-tree BITCOIN_BIN=/path/to/bitcoin/bin python3 noclamp_lock_check.py --quick     # about 2 min
    QSB2_TREE=../qsb2-tree BITCOIN_BIN=/path/to/bitcoin/bin python3 noclamp_lock_check.py             # about 5 min
"""
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
sys.path.insert(0, HERE)
import p2wsh_levels  # noqa: E402
from pool_lock_check import lean_emit  # noqa: E402

PICK_WORDS, GATE_WORDS = 7, 14


def spec(lock):
    pool, caps, key = p2wsh_levels.describe(lock.script)
    w = ['npoollock', str(len(pool))] + [c.hex() for c in pool] + [str(len(caps))]
    for c in caps: w += ['0', str(c)]
    return ' '.join(w + [key.hex(), lock.script.hex()])


def bytes_part():
    p2wsh, note = p2wsh_levels.builder()
    locks = {}
    for bits in p2wsh_levels.LEVELS:
        locks[f'level {bits}'] = p2wsh_levels.level_lock(bits)
        locks[f'level {bits}, every gate at 59'] = p2wsh_levels.level_lock(bits, test=True)
    names = list(locks)
    emitted = dict(zip(names, lean_emit([spec(locks[k]) for k in names])))
    print(f'1. The bytes. {len(names)} locks of {note}, without a clamp, each described to NoClamp.lean by its')
    print('   commitments, its lengths and its key.')
    print(f"   {'lock':32} {'gates':>5} {'coms':>5} {'bytes':>6} {'ops':>4} {'seps':>4}  {'same bytes':>10} {'same places':>11} {'parser':>6}")
    bad = []
    for name in names:
        lock, lean = locks[name], emitted[name]
        same = lean['script'] == lock.script
        places = [0] + lean['seps'] == lock.codes
        parsed = lean['parsed'] == 'same'
        if not (same and places and parsed and lean['ops'] == lock.ops() == 201): bad.append(name)
        print(f"   {name:32} {lock.h:5} {lock.n:5} {len(lock.script):6,} {lock.ops():4} {len(lean['seps']):4}  {'yes' if same else 'NO':>10} "
              f"{'yes' if places else 'NO':>11} {'same' if parsed else 'NOT':>6}")
    print(f"   {len(names) - len(bad)} of {len(names)}: the model's script is the builder's byte for byte, every separator sets the place that the")
    print('   builder records, and the parser reads the bytes back as the model\'s script.')
    return bad, locks, emitted


# ------------------------------------------------------------------ the model's run, word by word

def trace(words, items, sig_ok):
    """The model's run on a stack, top last. Returns (accepted, index of the word where it failed or None)."""
    from banked_model_check import step
    from gate_rules_check import truthy
    st, sep = list(items), 0
    for i, w in enumerate(words):
        if w.startswith('sep:'): sep = int(w[4:]); continue
        if not step(w, st, sep, sig_ok): return False, i
    return len(st) == 1 and truthy(st[0]), None


def where(lock, i):
    """The part of the script that word i is in."""
    if i is None: return 'the end'
    k = i - lock.n
    if k < 0: return 'the pushes'
    if k < PICK_WORDS * lock.h: return f'pick {k // PICK_WORDS}'
    k -= PICK_WORDS * lock.h
    drops = (lock.n - lock.h) // 2 + (lock.n - lock.h) % 2
    if k < drops: return 'the drops'
    k -= drops
    if k < GATE_WORDS * lock.h: return 'the first gate' if k < GATE_WORDS else f'gate {k // GATE_WORDS}'
    return 'the end'


def search(lock, tx, rng):
    """A spend at the lock's lengths by Python: vary the locktime until every gate has an opening that passes, each
    opening once. Returns the solution of p2wsh.Lock (entry, sign) for each gate."""
    from p2wsh_reveal import LABEL_SATS
    a = p2wsh_levels.adapter(tx, 0, LABEL_SATS)
    while True:
        tx.locktime = rng.randrange(500_000_000)
        sol = lock.try_tx(a, LABEL_SATS)
        if sol and lock.items_ok(a, LABEL_SATS, sol): return sol


def witnesses(lock, tx, sol, rng, quick):
    """(kind, items bottom first) for the witnesses of part 2."""
    from gate_rules_check import hash160
    from p2wsh_reveal import LABEL_SATS
    from qsb2.script import encode_num
    a = p2wsh_levels.adapter(tx, 0, LABEL_SATS)
    honest = lock.witness(a, LABEL_SATS, sol)[:-1]                   # bottom first: last, then the groups, gate 0's on top
    n, h = lock.n, lock.h
    at = lambda k, part: 5 * (h - k) - part                          # idx 0, B 1, H 2, A 3, T 4 of gate k, bottom first
    yield 'honest', list(honest), None
    # the last index at every value from 0 past the depth of the stack at that pick
    depth = (n - h + 1) + 4 * (h - 1) + 5                            # the pool left, the gates' items above, B H A T and last
    hv = int.from_bytes(honest[at(h - 1, 0)], 'little')
    for v in range(depth + 3):
        items = list(honest); items[at(h - 1, 0)] = encode_num(v)
        yield ('the last index, the honest value' if v == hv else
               'the last index at another entry of the pool' if v < n - h + 1 else
               'the last index below the pool, at an item of the witness' if v < depth else
               'the last index past the stack'), items, v
    # an item planted under the witness, the last index on it: the pick takes it, and the item it tests is then B of
    # the last gate (the pool is whole), so HASH160(B) passes the pick's test. Also every other witness item's hash.
    # the place of an item at the bottom of `items`, for the roll of pick j, honest so far: below the pool's n - j
    # entries, the 4 j items of the gates before and the rest of the witness without index j
    bottom = lambda items, j: n + len(items) - 2 * j - 2
    for j in (range(h - 1, -1, -1) if not quick else (h - 1, 0)):
        for x in range(len(honest)):
            if quick and x not in (at(j, 1), 0): continue
            items = [hash160(honest[x])] + list(honest)
            items[1 + at(j, 0)] = encode_num(bottom(items, j))
            kind = ('at the last pick' if j == h - 1 else 'at an earlier pick')
            yield (f'an item planted under the witness, {kind}, ' + ('its hash that of B, so the pick passes' if x == at(j, 1)
                    else "another item's hash")), items, j
        if j == h - 1: continue
        # the same at an earlier pick, with the witness shifted so that the later picks pass: gate j brings three items
        # instead of four, and the later indexes count the pool that still holds the entry pick j did not take
        entries = [e for e, _ in sol]
        left = list(range(n))
        idx = []
        for k, e in enumerate(entries):
            if k == j: idx.append(None); continue
            idx.append(left.index(e)); left.remove(e)
        groups = []
        for k in range(h):
            T, A, Sg, B = honest[at(k, 4)], honest[at(k, 3)], honest[at(k, 2)], honest[at(k, 1)]
            if k == j: groups.append([A, Sg, B, None])                # T of gate j left out
            else: groups.append([T, A, Sg, B, encode_num(idx[k])])
        flat = [honest[0]]
        for k in range(h - 1, -1, -1): flat += groups[k]
        planted = hash160(honest[at(j, 1)])
        items = [planted] + flat
        items[items.index(None)] = encode_num(bottom(items, j))
        yield 'an earlier pick below the pool, the witness shifted so that the later picks pass', items, j


def judge(name, lock, words, rng, quick, port):
    import p2wsh_reveal
    from gate_rules_check import Library, check_sig
    from p2wsh_reveal import Node, Tx
    p2wsh_reveal.RPC_PORT = port
    lib, node = Library(), Node()
    tally, wrong, ends = {}, [], {}
    try:
        (coin,), _ = node.fund([lock.script])
        tx = Tx(); tx.vin.append(coin); tx.wit.append([])
        tx.vout.append((1_000, b'\x00\x14' + b'\x11' * 20))
        t0 = time.time()
        sol = search(lock, tx, rng)
        print(f'   {name}: a spend found in {time.time() - t0:.1f} s')
        for kind, items, _ in witnesses(lock, tx, sol, rng, quick):
            tx.wit[0] = list(items) + [lock.script]
            sig_ok = lambda sep, sig, key: check_sig(tx, 0, lock.script[sep:], sig, key)
            if len(items) > 1000 or any(len(i) > 520 for i in items): model, at = False, None
            else: model, at = trace(words, items, sig_ok)
            libv = lib.accepts(lock.script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            t = tally.setdefault(kind, [0, 0, 0, 0])
            t[0] += 1; t[1] += model; t[2] += core; t[3] += bool(libv)
            if not model:
                e = ends.setdefault(kind, {}); w = where(lock, at); e[w] = e.get(w, 0) + 1
            if model != core or (libv is not None and libv != core): wrong.append((name, kind, model, core, libv))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    return tally, wrong, ends, lib.proc is not None


# ------------------------------------------------------------------ contract 5

def keys_part(port):
    import p2wsh_reveal
    from gate_pool import ecdsa_sign
    from gate_rules_check import Library, check_sig, der_sig, digest, hash160, key_bytes, mul_g
    from p2wsh_reveal import LABEL_SATS, Node, Tx, push
    p2wsh_reveal.RPC_PORT = port
    priv = int.from_bytes(hash160(b'contract five, a public test key'), 'big')
    pt = mul_g(priv)
    comp, unc, hyb = key_bytes(pt, 0), key_bytes(pt, 1), key_bytes(pt, 2)
    forms = [('20 bytes: HASH160 of the key, as a commitment is', hash160(comp)), ('32 bytes: x alone', comp[1:]),
             ('33 bytes: compressed', comp), ('34 bytes: compressed and a zero byte', comp + b'\x00'),
             ('64 bytes: x and y, no first byte', unc[1:]), ('65 bytes: uncompressed', unc),
             ('65 bytes: hybrid', hyb), ('66 bytes: uncompressed and a zero byte', unc + b'\x00')]
    lib, node = Library(), Node()
    rows, wrong = [], []
    try:
        scripts = [push(k) + b'\xac' for _, k in forms]
        coins, _ = node.fund(scripts)
        for (name, key), script, coin in zip(forms, scripts, coins):
            tx = Tx(); tx.vin.append(coin); tx.wit.append([])
            tx.vout.append((1_000, b'\x00\x14' + b'\x22' * 20))
            r, s = ecdsa_sign(priv, digest(tx, 0, script, LABEL_SATS, 1))
            sig = der_sig(r, s, 1)
            tx.wit[0] = [sig, script]
            model = check_sig(tx, 0, script, sig, key)
            libv = lib.accepts(script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            rows.append((name, len(key), model, core, libv))
            if model != core or (libv is not None and libv != core) or core != (len(key) in (33, 65)): wrong.append(name)
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    print('\n3. Contract 5: OP_CHECKSIG with a valid signature and the key in each form. Block validity on the node.')
    print(f"   {'key':48} {'bytes':>5} {'model':>6} {'node':>6} {'library':>8}")
    for name, ln, model, core, libv in rows:
        print(f"   {name:48} {ln:5} {'yes' if model else 'no':>6} {'yes' if core else 'no':>6} {'-' if libv is None else 'yes' if libv else 'no':>8}")
    print(f"   Accepted for 33 and 65 bytes only, by the node{', the library' if rows and rows[0][4] is not None else ''} and the model: {'yes' if not wrong else 'NO'}.")
    return wrong


def main():
    t0 = time.time()
    bad, locks, emitted = bytes_part()
    if '--bytes' in sys.argv:
        print('FAILED' if bad else 'all checks passed')
        sys.exit(1 if bad else 0)
    quick = '--quick' in sys.argv
    rng = random.Random(4417)
    print('\n2. The verdict. The script that NoClamp.lean writes out, run by the model and by Bitcoin Core. Every gate at 59 bytes.')
    judged = ['level 80, every gate at 59', 'level 92, every gate at 59']
    rows, wrong, ends_all, total, accepted, with_lib = {}, [], {}, 0, 0, True
    for i, name in enumerate(judged):
        tally, w, ends, has_lib = judge(name, locks[name], emitted[name]['words'], rng, quick, 18850 + i)
        wrong += w; with_lib &= has_lib
        for kind, t in tally.items():
            r = rows.setdefault(kind, [0, 0, 0, 0])
            for j in range(4): r[j] += t[j]
        for kind, e in ends.items():
            d = ends_all.setdefault(kind, {})
            for k, v in e.items(): d[k] = d.get(k, 0) + v
    print('   Judges: an unmodified node asked for block validity' + (", and Bitcoin Core's consensus library." if with_lib else '; the consensus library was NOT built and not asked.'))
    print(f"\n   {'the witness':86} {'cases':>5} {'model':>6} {'node':>5} {'lib':>4}  where the model's run ended")
    for kind, r in rows.items():
        total += r[0]; accepted += r[2]
        e = ', '.join(f'{k} {v}' for k, v in sorted(ends_all.get(kind, {}).items()))
        print(f'   {kind:86} {r[0]:5} {r[1]:6} {r[2]:5} {r[3]:4}  {e}')
    print(f'\n   {total:,} cases, {accepted:,} accepted by the node and {total - accepted:,} refused; the model and Bitcoin Core disagree in {len(wrong)}')
    for w in wrong[:20]: print('   DISAGREE', w)
    # what NoClamp.lean says, against where the runs ended
    planted_last = ends_all.get('an item planted under the witness, at the last pick, its hash that of B, so the pick passes', {})
    shifted = ends_all.get('an earlier pick below the pool, the witness shifted so that the later picks pass', {})
    ok_last = set(planted_last) == {'the first gate'}
    ok_shift = set(shifted) == {'the first gate'}
    print(f"   A last pick below the pool whose own test passes ends in the first gate (nlast_below_fails): {'yes' if ok_last else 'NO'}.")
    print(f"   An earlier pick below the pool, the later picks passing, ends in the first gate (npoollock_sound): {'yes' if ok_shift else 'NO'}.")
    kwrong = keys_part(18860)
    print(f'\n{time.time() - t0:.0f} s')
    fail = bad or wrong or kwrong or not ok_last or not ok_shift
    print('FAILED' if fail else 'all checks passed')
    sys.exit(1 if fail else 0)


if __name__ == '__main__':
    main()
