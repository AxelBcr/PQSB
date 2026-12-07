#!/usr/bin/env python3
"""
banked_model_check.py: the Lean model of the gate lock as emitted, against gate_lock.py and Bitcoin Core.

gate-proof/lean/GateProof/Emit.lean writes the gate lock out as bytes (scriptBytes), gives it a meaning on any witness
stack (LockAccepts: the gates with their nested OP_IF, each separator setting where the script code starts, then the
padding, the fresh key and OP_CHECKSIG), and proves lock_sound from that. This script checks the two places where
that model meets the world.

1. The bytes. For gate locks of many shapes built by gate_lock.py, GateLock(first=False, spaced=True, slots=False,
   tight=True): the script that the Lean definitions emit is the script that GateLock built, byte for byte, and the
   positions that the model gives each separator are GateLock's slot_at and mid_at. The Lean side is EmitCheck.lean,
   run with `lake env lean --run`. It prints the script, the positions and the opcodes that the model runs.

2. The verdict. For some of those locks, spends that pass and spends changed in one place are judged by the model
   and by Bitcoin Core, by consensus rules alone:

       the model says the lock accepts the witness    <=>    Bitcoin Core accepts

   The model here is an interpreter for the opcodes that Lean printed, with stepOp of Script.lean and Bank.select and
   runGates of Emit.lean written again in Python, and the parameters of the model (how bytes parse, the hash, the
   digest of BIP 143 for the script code from a position on) filled in as consensus has them, with the code of
   multisig/research/scripts/gate_rules_check.py. The witnesses and their changes are that script's too. Bitcoin Core
   is asked as there: an unmodified node for block validity, and its consensus library when ../../verifier is built.

   Two of Core's limits are outside the Lean model and are applied here before it: at most 1,000 items in a witness
   and at most 520 bytes an item. The model's numbers are natural numbers: an item that is a negative number has no
   value in it, and the script fails where it is used. In a gate lock that is the index, which OP_ROLL refuses when
   negative, so the verdict is the same.

    BITCOIN_BIN=/path/to/bitcoin/bin python3 banked_model_check.py           # about 4 min: 1,500 cases
    BITCOIN_BIN=/path/to/bitcoin/bin python3 banked_model_check.py --quick   # a third of the cases
    python3 banked_model_check.py --bytes                                    # part 1 alone, no node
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
import gate_rules_check as rules  # noqa: E402
from gate_rules_check import Library, Owner, TestLock, change, check_sig, fresh_sig, hash160, num_bytes, script_num, truthy, witness  # noqa: E402
from p2wsh_reveal import Node, Tx  # noqa: E402

# name, gates, banks, openings a bank, byte limit(s), padding, type; then transactions to find and changes on each
JUDGED = [
    ('one gate, one bank of one opening',            1, 1, 1,   68,           False, 1, 8, 30),
    ('two gates, two banks of two, limits 68 67',    2, 2, 2,   (68, 67),     True,  1, 6, 30),
    ('three gates, four banks of 31, 68 67 68',      3, 4, 31,  (68, 67, 68), True,  1, 6, 30),
    ('two gates, four banks of 31, limits 66 68',    2, 4, 31,  (66, 68),     False, 3, 6, 30),
    ('one gate, eight banks of 17, limit 66',        1, 8, 17,  66,           True,  1, 6, 30),
    ('one gate, three banks of 127, limit 67',       1, 3, 127, 67,           False, 1, 6, 30),
    ('one gate, two banks of 200, limit 67',         1, 2, 200, 67,           True,  1, 6, 30),
    ('one gate, one bank of 300, limit 66',          1, 1, 300, 66,           False, 1, 6, 30),
]


def build(name, gates, banks, n, cap, fit, ty=1):
    """One label for every lock, so that the search for a gate's first number is done once for each place of a gate."""
    return TestLock('banked model check', gates, banks, n, cap=cap, first=False, hashtype=ty, single=(ty == 3), spaced=True, slots=False, tight=True, fit=fit)


def more_shapes():
    """Shapes for the comparison of bytes alone: every way a number is pushed and a tree is split."""
    out = []
    for banks in (1, 2, 3, 4, 5, 6, 7, 8, 16):
        for n in (1, 2, 3, 4, 15, 16, 17, 31, 126, 127, 128, 129, 255, 256):
            if banks * n * 21 > 9000: continue
            for cap, fit in ((67, False), (66, True)):
                out.append((f'{banks} x {n}, {cap}{", padded" if fit else ""}', 1, banks, n, cap, fit))
    for caps in ((68, 68), (68, 67, 66, 65), (65, 66), (68, 67, 68, 66, 68)):
        out.append((f'limits {caps}', len(caps), 4, 20, caps, True))
        out.append((f'limits {caps}, no padding', len(caps), 2, 3, caps, False))
    return out


# ------------------------------------------------------------------ what Lean says

def bank_words(lock, g, lo, hi):
    """The table of gate g as Emit.lean's Bank: the tree of GateLock.tree, its hashes taken from the lock's openings."""
    if hi - lo == 1:
        return ['L', str(lock.n)] + [hash160(lock.opening(g, lo, lock.n - 1 - i)).hex() for i in range(lock.n)]
    mid = (lo + hi) // 2
    return ['N'] + bank_words(lock, g, mid, hi) + bank_words(lock, g, lo, mid)


def spec(lock):
    words = []
    for g in range(lock.gates):
        words += ['gate', str(lock.n), str(lock.caps[g])] + bank_words(lock, g, 0, lock.banks)
    pad = lock.pad
    if not pad: words += ['pad', 'none']
    elif pad == b'\x61': words += ['pad', 'nop']
    else:
        assert pad[0] == len(pad) - 2 < 76 and pad[-1] == 0x75, 'a padding of another form'
        words += ['pad', 'push', pad[1:-1].hex()]
    return ' '.join(words + ['fresh', lock.fresh_pub.hex()])


def lean_emit(locks):
    """Run EmitCheck.lean on the locks. Returns, for each, the model's script, positions and opcodes."""
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
        f.write('\n'.join(spec(lock) for lock in locks))
    try:
        env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ['PATH'])
        out = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join('..', 'check', 'EmitCheck.lean'), f.name],
                             cwd=LEAN, env=env, capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if out.returncode: sys.exit('EmitCheck.lean failed:\n' + out.stdout[-2000:] + out.stderr[-2000:])
    res, cur = [], None
    for line in out.stdout.splitlines():
        kind, _, rest = line.partition(' ')
        if kind == 'script': cur = dict(script=bytes.fromhex(rest), gates=[])
        elif kind == 'gate':
            pos_x, pos_mid, *ops = rest.split()
            cur['gates'].append((int(pos_x), int(pos_mid), ops))
        elif kind == 'second': cur['second'] = rest.split()
        elif kind == 'last':
            pos, *ops = rest.split()
            cur['last'], cur['tail'] = int(pos), ops
        elif kind == 'end': res.append(cur)
    if len(res) != len(locks): sys.exit('EmitCheck.lean printed another number of locks')
    return res


def same_bytes(lock, lean):
    """The model's script and positions against GateLock's. Returns a list of what differs."""
    bad = []
    if lean['script'] != lock.script: bad.append('script')
    if [g[0] for g in lean['gates']] != [s[0] for s in lock.slot_at]: bad.append('first separators')
    if [g[1] for g in lean['gates']] != lock.mid_at: bad.append('second separators')
    if lean['last'] != lock.mid_at[-1]: bad.append('last position')
    return bad


# ------------------------------------------------------------------ the model's verdict: Emit.lean and Script.lean, in Python

def of_num(k): return num_bytes(k)


def num_of(b):
    """Env.numOf: the item as a natural number. None for more than four bytes and for a negative number. With of_num
    it meets the one thing the model asks of the two: a number below 2^31 comes back as it was."""
    v = script_num(b)
    return v if v is not None and v >= 0 else None


def step(op, st, sep, sig_ok):
    """stepOp of Script.lean. st: the stack, its top last. Returns False when the opcode fails."""
    name, _, arg = op.partition(':')
    if name == 'push': st.append(bytes.fromhex(arg)); return True
    if name == 'num': st.append(of_num(int(arg))); return True
    if name == 'nop': return True
    need = {'dup': 1, 'drop': 1, '2drop': 2, 'over': 2, 'pick': 1, 'roll': 1, 'min': 2, 'size': 1, 'lessthanorequal': 2,
            'verify': 1, 'hash160': 1, 'equalverify': 2, 'checksigverify': 2, 'checksig': 2}[name]
    if len(st) < need: return False
    if name == 'dup': st.append(st[-1])
    elif name == 'drop': st.pop()
    elif name == '2drop': st.pop(); st.pop()
    elif name == 'over': st.append(st[-2])
    elif name in ('pick', 'roll'):
        k = num_of(st.pop())
        if k is None or k >= len(st): return False
        st.append(st[-1 - k] if name == 'pick' else st.pop(-1 - k))
    elif name in ('min', 'lessthanorequal'):
        kb, ka = num_of(st.pop()), num_of(st.pop())
        if ka is None or kb is None: return False
        st.append(of_num(min(ka, kb) if name == 'min' else int(ka <= kb)))
    elif name == 'size':
        if len(st[-1]) >= 1 << 31: return False
        st.append(of_num(len(st[-1])))
    elif name == 'verify':
        if not truthy(st.pop()): return False
    elif name == 'hash160': st.append(hash160(st.pop()))
    elif name == 'equalverify':
        if st.pop() != st.pop(): return False
    else:
        key, sig = st.pop(), st.pop()
        ok = sig_ok(sep, sig, key)
        if name == 'checksigverify':
            if not ok: return False
        else: st.append(of_num(int(ok)))
    return True


def select(bank, st):
    """Bank.select of Emit.lean: one item for each branch point, a true item to the first branch."""
    while bank[0] == 'N':
        if not st: return None
        bank = bank[1] if truthy(st.pop()) else bank[2]
    return bank[1]


def bank_tree(lock, g, lo, hi):
    if hi - lo == 1: return ('L', [hash160(lock.opening(g, lo, lock.n - 1 - i)) for i in range(lock.n)])
    mid = (lo + hi) // 2
    return ('N', bank_tree(lock, g, mid, hi), bank_tree(lock, g, lo, mid))


def model_accepts(lock, lean, trees, tx, nin, items):
    """LockAccepts of Emit.lean: runGates, then the end of the script, leave exactly one true item."""
    if len(items) > 1000 or any(len(i) > 520 for i in items): return False          # Core's two limits on a witness
    script = lean['script']
    sig_ok = lambda sep, sig, key: check_sig(tx, nin, script[sep:], sig, key)       # CheckSig, the digest that of the suffix
    st = list(items)
    for g, (pos_x, pos_mid, ops1) in enumerate(lean['gates']):
        hs = select(trees[g], st)
        if hs is None: return False
        st.extend(hs)                                                                # the last hash on top
        if not all(step(op, st, pos_x, sig_ok) for op in ops1): return False
        if not all(step(op, st, pos_mid, sig_ok) for op in lean['second']): return False
    if not all(step(op, st, lean['last'], sig_ok) for op in lean['tail']): return False
    return len(st) == 1 and truthy(st[0])


# ------------------------------------------------------------------ the run

def judge_lock(shape, lean, scale, seed, port):
    name, gates, banks, n, cap, fit, ty, bases, changes = shape
    lock = build(name, gates, banks, n, cap, fit, ty)
    trees = [bank_tree(lock, g, 0, banks) for g in range(gates)]
    rng = random.Random(seed)
    rules.p2wsh_reveal.RPC_PORT = port
    owner, lib, node = Owner(lock), Library(), Node()
    tally, wrong = {}, []
    try:
        (coin,), _ = node.fund([lock.script])
        def judge(kind, tx, items):
            tx.wit[0] = list(items) + [lock.script]
            model = model_accepts(lock, lean, trees, tx, 0, items)
            other = rules.model_accepts(lock, tx, 0, items)                         # the predicate of gate_rules_check.py
            library = lib.accepts(lock.script, tx, 0)
            core = 'hash' in node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            t = tally.setdefault(kind, [0, 0, 0])
            t[0] += 1; t[1] += model; t[2] += core
            if model != core or (library is not None and library != core) or other != model:
                wrong.append((name, kind, model, core, library, other))
        def new_tx():
            tx = Tx()
            tx.vin.append(coin); tx.wit.append([])
            tx.vout.append((1_000, b'\x00\x14' + b'\x11' * 20))
            return tx
        for _ in range(max(2, int(bases * scale))):
            tx = new_tx()
            (sols,) = owner.search(tx, [0], rng)
            items = [owner.gate_items(g, sol, (rng.randrange(3), rng.randrange(3))) for g, sol in enumerate(sols)]
            last = fresh_sig(lock, tx, 0, 1, rng)
            judge('unchanged', tx, witness(items, last))
            done = 0
            while done < changes:
                try: kind, tx2, changed = change(lock, owner, tx, items, last, rng)
                except ValueError: continue                                          # a change this shape has no room for
                judge(kind, tx2, changed); done += 1
        for _ in range(2):                                                           # the limit itself
            tx = new_tx()
            long_gate = rng.randrange(gates)
            (sols,) = owner.search(tx, [0], rng, over=long_gate)
            items = [owner.gate_items(g, sol) for g, sol in enumerate(sols)]
            judge('T one byte over the limit, all checks valid', tx, witness(items, fresh_sig(lock, tx, 0, 1, rng)))
    finally:
        node.stop()
        if lib.proc: lib.proc.kill()
    return tally, wrong, lib.proc is not None, len(lock.script)


def main():
    t0 = time.time()
    scale = 0.34 if '--quick' in sys.argv else 1.0
    judged = [build(*s[:7]) for s in JUDGED]
    extra = [build(*s) for s in more_shapes()]
    lean = lean_emit(judged + extra)
    differ = [(lock, same_bytes(lock, lean_lock)) for lock, lean_lock in zip(judged + extra, lean)]
    differ = [(lock, bad) for lock, bad in differ if bad]
    sizes = [len(lock.script) for lock in judged + extra]
    print(f'1. The bytes. {len(judged + extra)} gate locks built by gate_lock.py, scripts of {min(sizes):,} to {max(sizes):,} bytes, '
          f'1 to {max(lock.gates for lock in extra)} gates, 1 to {max(lock.banks for lock in extra)} banks, '
          f'1 to {max(lock.n for lock in judged + extra)} openings a bank, limits 65 to 68, with and without padding.')
    print(f'   The script of Emit.lean and the positions of its separators differ from GateLock\'s in {len(differ)} of them.')
    for lock, bad in differ[:10]: print('   DIFFER', lock.gates, lock.banks, lock.n, lock.caps, bad)
    wrong = []
    if '--bytes' not in sys.argv:
        print('\n2. The verdict. An unmodified node asked for block validity', end='')
        rows, total, accepted, with_lib = {}, 0, 0, True
        for i, shape in enumerate(JUDGED):
            tally, bad, has_lib, size = judge_lock(shape, lean[i], scale, 2026 + i, 18750 + i)
            wrong += bad; with_lib &= has_lib
            cases, acc = sum(t[0] for t in tally.values()), sum(t[2] for t in tally.values())
            total += cases; accepted += acc
            if i == 0: print(", and Bitcoin Core's consensus library." if has_lib else '; the consensus library was NOT built and not asked.')
            print(f'   {shape[0]:44} script of {size:5,} bytes, type {"ALL" if shape[6] == 1 else "SINGLE"}: {cases:4} cases, {acc:3} accepted')
            for kind, t in tally.items():
                r = rows.setdefault(kind, [0, 0, 0])
                for j in range(3): r[j] += t[j]
        print(f"\n   {'the change':50} {'cases':>6} {'model':>6} {'node':>6}")
        for kind in sorted(rows): print(f'   {kind:50} {rows[kind][0]:6} {rows[kind][1]:6} {rows[kind][2]:6}')
        print(f'\n   {total:,} cases, {accepted:,} accepted by the node and {total - accepted:,} refused; the model, the node'
              f"{', the library' if with_lib else ''} and the predicate of gate_rules_check.py disagree in {len(wrong)}")
        for w in wrong[:20]: print('   DISAGREE', w)
    print(f'\n{time.time() - t0:.0f} s')
    print('FAILED' if differ or wrong else 'all checks passed')
    sys.exit(1 if differ or wrong else 0)


if __name__ == '__main__':
    main()
