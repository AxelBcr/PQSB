#!/usr/bin/env python3
"""
script_model_check.py: the Lean model of the gate script against Bitcoin Core, on random witnesses.

gate-proof/lean/GateProof/Script.lean proves that the gate of crossed_gate.py accepts a witness T, A, B, H, slot exactly
when H hashes to the stored value, T is within the byte limit, and the four signature checks succeed. The model takes
as parameters how bytes parse into a signature or a key, the hash and the digest. This script fills them in the way
Bitcoin's consensus rules do, with code of its own, and asks an unmodified node the same question:

    the model says accept   <=>   the node puts the spend in a valid block

for owner's spends and for witnesses changed at random: keys in the three encodings, the other form of T, a T one or
more bytes too long with all four checks valid, keys exchanged, the type byte changed, the slot flipped, a padded
encoding, another opening, a wrong key, an item more or less, an output changed. The node is asked for block validity
only (generateblock with submit=false), so relay policy plays no part and one funded output serves every case.

The predicate below is the right-hand side of `gateScript_accepts_iff`. The elliptic-curve arithmetic, the digest of
BIP 143 and the node helpers are the repository's (config_a/pipeline/secp256k1.py, multisig/research/scripts).

    BITCOIN_BIN=/path/to/bitcoin/bin python3 script_model_check.py [cases]      # 600 cases by default, under a minute
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
import crossed_gate  # noqa: E402
from full_lock import digest  # noqa: E402
from p2wsh_reveal import LABEL_SATS, Node, hash160, spend  # noqa: E402
from secp256k1 import G, N, modinv, point_add, point_mul  # noqa: E402

P = 2**256 - 2**32 - 977
CAP = 68


# ---- the parameters of the model, as consensus has them

def parse_sig(b):
    """Env.parseSig: (r, s, type) for a strictly DER-encoded signature with its type byte (BIP 66), both numbers from
    1 to n - 1. None otherwise."""
    if not 9 <= len(b) <= 73 or b[0] != 0x30 or b[1] != len(b) - 3: return None
    lr = b[3]
    if 5 + lr >= len(b): return None
    ls = b[5 + lr]
    if lr + ls + 7 != len(b): return None
    if b[2] != 0x02 or lr == 0 or b[4] & 0x80: return None
    if lr > 1 and b[4] == 0 and not b[5] & 0x80: return None
    if b[4 + lr] != 0x02 or ls == 0 or b[6 + lr] & 0x80: return None
    if ls > 1 and b[6 + lr] == 0 and not b[7 + lr] & 0x80: return None
    r, s = int.from_bytes(b[4:4 + lr], 'big'), int.from_bytes(b[6 + lr:6 + lr + ls], 'big')
    if not (0 < r < N and 0 < s < N): return None
    return r, s, b[-1]


def parse_key(b):
    """Env.parseKey: the point of a compressed, uncompressed or hybrid key. None otherwise."""
    if len(b) == 33 and b[0] in (2, 3):
        x = int.from_bytes(b[1:], 'big')
        if x >= P: return None
        y = pow((x * x * x + 7) % P, (P + 1) // 4, P)
        if (y * y - x * x * x - 7) % P: return None
        return x, y if y % 2 == b[0] % 2 else P - y
    if len(b) == 65 and b[0] in (4, 6, 7):
        x, y = int.from_bytes(b[1:33], 'big'), int.from_bytes(b[33:], 'big')
        if x >= P or y >= P or (y * y - x * x * x - 7) % P: return None
        if b[0] != 4 and y % 2 != b[0] % 2: return None
        return x, y
    return None


def truthy(b):
    """Env.truthy: any byte not zero, but for a negative zero."""
    return any(b[:-1]) or (len(b) > 0 and b[-1] not in (0, 0x80))


def verify(q, z, r, s):
    """Verify of Basic.lean, on points: the nonce point is not the identity and its first number is r."""
    w = modinv(s, N)
    u1, u2 = z * w % N, r * w % N
    pt = point_add(point_mul(u1, G) if u1 else None, point_mul(u2, q))
    return pt is not None and pt[0] % N == r


def model_accepts(gate, tx, items):
    """The right-hand side of gateScript_accepts_iff, and five items in the witness."""
    if len(items) != 5: return False
    T, A, B, H, slot = items
    if hash160(H) != hash160(gate.opening) or len(T) > CAP: return False
    pos = gate.after[0] if truthy(slot) else gate.after[1]
    def check_sig(start, sig, key):
        ps, pk = parse_sig(sig), parse_key(key)
        if ps is None or pk is None: return False
        r, s, ty = ps
        return verify(pk, digest(tx, gate.script[start:], LABEL_SATS, ty) % N, r, s)
    return (check_sig(pos, H, A) and check_sig(pos, T, B)
            and check_sig(gate.second, H, B) and check_sig(gate.second, T, A))


# ---- witnesses

def der_int(v):
    b = v.to_bytes((v.bit_length() + 7) // 8 or 1, 'big')
    return (b'\x00' if b[0] & 0x80 else b'') + b


def der_sig(r, s, ty):
    rb, sb = der_int(r), der_int(s)
    return bytes([0x30, 4 + len(rb) + len(sb), 2, len(rb)]) + rb + bytes([2, len(sb)]) + sb + bytes([ty])


def key_bytes(pt, form):
    x, y = pt[0].to_bytes(32, 'big'), pt[1].to_bytes(32, 'big')
    if form == 0: return bytes([2 + pt[1] % 2]) + x
    if form == 1: return b'\x04' + x + y
    return bytes([6 + pt[1] % 2]) + x + y


def owner_scalars(gate, tx, slot, e):
    """The scalars a, b of the keys and the second number t of the construction, for a slot and a sign."""
    x, y = gate.digests(tx, slot)
    c, rinv = e * gate.s0 * gate.k, modinv(gate.r, N)
    return (c - x) * rinv % N, (-c - y) * rinv % N, (e * gate.s0 + (y - x) * modinv(gate.k, N)) % N


def find(gate, tx, rng, want):
    """Vary the locktime until some slot, sign and form of T gives a T whose length `want` accepts. Returns the
    witness of the construction: T, the two keys in encodings drawn at random, the opening and the slot item."""
    while True:
        tx.locktime = rng.randrange(1 << 31)
        for slot in (0, 1):
            for e in (1, -1):
                a, b, t = owner_scalars(gate, tx, slot, e)
                if a == 0 or b == 0 or t == 0: continue
                for s in (t, N - t):
                    T = der_sig(gate.r, s, gate.hashtype)
                    if want(len(T)):
                        return [T, key_bytes(point_mul(a, G), rng.randrange(3)), key_bytes(point_mul(b, G), rng.randrange(3)),
                                gate.opening, b'\x01' if slot == 0 else b'']


def mutate(gate, tx, items, rng):
    """One change to a witness. Returns (name, items)."""
    T, A, B, H, slot = items
    kind = rng.randrange(13)
    if kind == 0: return 'unchanged', items
    if kind == 1: return 'keys exchanged', [T, B, A, H, slot]
    if kind == 2: return 'type byte of T changed', [T[:-1] + bytes([rng.choice([0, 2, 3, 0x81, 0x82, 0x83, rng.randrange(256)])]), A, B, H, slot]
    if kind == 3: return 'slot flipped', [T, A, B, H, b'' if truthy(slot) else b'\x01']
    if kind == 4:
        same = rng.choice([b'\x02', b'\x00\x01', b'\x80\x00', b'\xff' * 5]) if truthy(slot) else rng.choice([b'\x00', b'\x80', b'\x00\x00', b'\x00\x80'])
        return 'slot item of another form, same truth value', [T, A, B, H, same]
    if kind == 5:
        lr = T[3]
        padded = bytes([0x30, T[1] + 1, 2, lr + 1, 0]) + T[4:]
        return 'T with a padded first number', [padded, A, B, H, slot]
    if kind == 6:
        other = der_sig(gate.r, rng.choice([N - gate.s0, gate.s0 + 1]), gate.hashtype)
        return 'another opening', [T, A, B, other, slot]
    if kind == 7:
        q = key_bytes(point_mul(rng.randrange(1, N), G), rng.randrange(3))
        return 'a key replaced', ([T, q, B, H, slot] if rng.randrange(2) else [T, A, q, H, slot])
    if kind == 8:
        r, s, ty = parse_sig(T)
        return 'second number of T replaced', [der_sig(r, rng.randrange(1, 1 << 246), ty), A, B, H, slot]
    if kind == 9:
        return ('an item more', [b'\x01'] + items) if rng.randrange(2) else ('an item less', items[1:])
    if kind == 10:
        bad = bytearray(A); bad[-1] ^= 1
        return 'a key that is no point or another point', [T, bytes(bad), B, H, slot]
    if kind == 11:
        r, s, ty = parse_sig(T)
        return 'the other form of T', [der_sig(r, N - s, ty), A, B, H, slot]
    return 'first number of T replaced', [der_sig(point_mul(rng.randrange(1, N), G)[0] % N, parse_sig(T)[1], T[-1]), A, B, H, slot]


def main():
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    rng = random.Random(2026)
    crossed_gate.CAP = CAP                                   # the gate is built with this limit
    gate = crossed_gate.Gate('script model check')
    node = Node()
    print(f"{node.call('getnetworkinfo')['subversion']}, unmodified, block validity only; a gate with a limit of {CAP} bytes")
    tally, wrong = {}, []
    try:
        (coin,), _ = node.fund([gate.script])
        def core_accepts(tx, items):
            tx.wit[0] = list(items) + [gate.script]
            r = node.call('generateblock', node.addr, [tx.full().hex()], False, ok_error=True)
            return 'hash' in r
        for i in range(cases):
            tx = spend([coin], [gate.script], [[]])
            shape = rng.randrange(4)
            if shape < 2: base, items = 'a spend within the limit', find(gate, tx, rng, lambda n: n <= CAP)
            elif shape == 2: base, items = 'a T one byte too long, checks valid', find(gate, tx, rng, lambda n: n == CAP + 1)
            else: base, items = 'a T of any length, checks valid', find(gate, tx, rng, lambda n: True)
            name, items = mutate(gate, tx, items, rng) if rng.randrange(3) else ('unchanged', items)
            if rng.randrange(12) == 0:
                name, tx.vout[0] = name + ', an output changed', (tx.vout[0][0] - 1, tx.vout[0][1])
            model, core = model_accepts(gate, tx, items), core_accepts(tx, items)
            key = (base, name)
            t = tally.setdefault(key, [0, 0, 0])
            t[0] += 1; t[1] += model; t[2] += core
            if model != core: wrong.append((key, model, core, tx.locktime))
    finally:
        node.stop()
    print(f'\n{"the witness":40} {"then":48} cases  model accepts  node accepts')
    for (base, name), (c, m, k) in sorted(tally.items()):
        print(f'{base:40} {name:48} {c:5}  {m:13}  {k:12}')
    total = sum(t[0] for t in tally.values())
    acc = sum(t[2] for t in tally.values())
    print(f'\n{total} cases, {acc} accepted by the node and {total - acc} refused; the model disagrees in {len(wrong)}')
    for w in wrong[:10]: print('  DISAGREE', w)
    print('\nFAILED' if wrong else '\nall checks passed')
    sys.exit(1 if wrong else 0)


if __name__ == '__main__':
    main()
