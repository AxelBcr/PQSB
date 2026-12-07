#!/usr/bin/env python3
"""
pool_reader_check.py: the Lean model of the pool lock with two banks, against a reader's four spends.

multisig/research/readers/2026-11-29-banked-shared-pool/files/results.json holds four spends that a reader built
on its own and reports mined by Bitcoin Core 28.1: one through each arm of each of the two layouts of
multisig/research/gate-private-choices.md, section 4k. The file is read as data. Nothing of the reader's code is
run or imported.

For each spend:

1. The script is taken from the witness of the transaction, and checked against the output it spends.
2. The script's bytes are read as a list of pushes and opcodes, and from them alone a description is made for
   PoolBanked.lean: the hashes of the two banks and the common ones, whether only the last pick has its clamp, the
   length each gate asks, and the key. XEmitCheck.lean writes the model's script out from that description. It
   has to be the reader's script byte for byte: then every depth of an OP_ROLL and an OP_PICK and every
   instruction of the reader's script is the model's. The parser of XParse.lean has to read the reader's bytes
   back as the model's script.
3. The model's verdict on the reader's witness, from an interpreter for the script that Lean printed, with the
   digests of BIP 143 for the reader's transaction and amount. And on the same witness with one satoshi less
   paid. Bitcoin Core's consensus library is asked the same two questions when ../../verifier is built.

    python3 pool_reader_check.py            # seconds, no node
"""
import hashlib
import json
import os
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
READER = os.path.join(HERE, '..', '..', 'multisig', 'research', 'readers', '2026-11-29-banked-shared-pool', 'files', 'results.json')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
sys.path.insert(0, HERE)
import gate_rules_check as rules  # noqa: E402
from gate_rules_check import BATCH, N, lincomb, parse_key, parse_sig, truthy  # noqa: E402
from p2wsh_reveal import Tx  # noqa: E402
from pool_lock_check import lean_emit  # noqa: E402
from xlock_model_check import parse, xrun  # noqa: E402

OP_IF, OP_ELSE, OP_ENDIF, OP_MIN, OP_SIZE = 0x63, 0x67, 0x68, 0xa3, 0x82


def read_tx(raw):
    """A SegWit transaction of version 2 from its bytes, as a Tx of p2wsh_reveal."""
    at = [0]
    def take(k):
        out = raw[at[0]:at[0] + k]; at[0] += k
        return out
    def varint():
        v = take(1)[0]
        return v if v < 0xfd else int.from_bytes(take({0xfd: 2, 0xfe: 4, 0xff: 8}[v]), 'little')
    tx = Tx()
    assert struct.unpack('<i', take(4))[0] == 2 and take(2) == b'\x00\x01'
    for _ in range(varint()):
        txid, n = take(32)[::-1].hex(), struct.unpack('<I', take(4))[0]
        assert varint() == 0                                       # no scriptSig
        tx.vin.append((txid, n, struct.unpack('<I', take(4))[0]))
    for _ in range(varint()):
        sats = struct.unpack('<q', take(8))[0]
        tx.vout.append((sats, take(varint())))
    for _ in tx.vin: tx.wit.append([take(varint()) for _ in range(varint())])
    tx.locktime = struct.unpack('<I', take(4))[0]
    assert at[0] == len(raw) and tx.full() == raw                  # the bytes come back from what was read
    return tx


def tokens(script):
    """The script as (opcode, data of a push or None), by the push rules of Script alone."""
    out, i = [], 0
    while i < len(script):
        o = script[i]; i += 1
        if 1 <= o <= 0x4b: out.append((o, script[i:i + o])); i += o
        elif o == 0x4c: k = script[i]; out.append((o, script[i + 1:i + 1 + k])); i += 1 + k
        elif o == 0x4d: k = script[i] | script[i + 1] << 8; out.append((o, script[i + 2:i + 2 + k])); i += 2 + k
        else: out.append((o, None))
    return out


def describe(script):
    """The description of a pool lock with two banks, read from the bytes of a script: nothing but its pushes of 20
    bytes in their three groups, the number of OP_MIN, the lengths behind OP_SIZE and the last push."""
    t = tokens(script)
    assert t[0][0] == OP_IF
    i, hi, lo, common = 1, [], [], []
    while t[i][0] == 20: hi.append(t[i][1]); i += 1
    assert t[i][0] == OP_ELSE
    i += 1
    while t[i][0] == 20: lo.append(t[i][1]); i += 1
    assert t[i][0] == OP_ENDIF and len(hi) == len(lo)
    i += 1
    while t[i][0] == 20: common.append(t[i][1]); i += 1
    caps = [t[j + 1][1][0] for j in range(len(t)) if t[j][0] == OP_SIZE]         # the push behind each OP_SIZE: one byte
    mins = sum(1 for o, _ in t if o == OP_MIN)
    assert mins in (1, len(caps))
    fresh = [d for o, d in t if d is not None][-1]
    w = ['bpoollock', str(len(hi))] + [h.hex() for h in hi + lo] + [str(len(common))] + [h.hex() for h in common]
    w += ['1' if mins == 1 else '0', str(len(caps))]
    for k, cap in enumerate(caps): w += ['1' if k else '0', str(cap)]
    shape = dict(bank=len(hi), common=len(common), caps=caps, mins=mins)
    return ' '.join(w + [fresh.hex(), script.hex()]), shape


def model_accepts(script, prog, tx, items, amount):
    """The model's verdict: XScript.lean's run of the printed script, the signature checks with the digests of
    BIP 143 for this transaction and amount."""
    if len(items) > 1000 or any(len(i) > 520 for i in items): return False
    def sig_ok(sep, sig, key):
        ps, pk = parse_sig(sig), parse_key(key)
        if ps is None or pk is None: return False
        r, s, ht = ps
        w = pow(s, -1, N)
        pt = lincomb(rules.digest(tx, 0, script[sep:], amount, ht) * w % N, r * w % N, pk)
        return pt is not None and pt[0] % N == r
    st = [list(items), [], 0]
    return xrun(prog, st, sig_ok) and len(st[0]) == 1 and truthy(st[0][0])


def main():
    spends = json.load(open(READER))
    lib = subprocess.Popen([BATCH], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) if os.path.exists(BATCH) else None
    def library(spk, amount, tx):
        if lib is None: return None
        lib.stdin.write(f'{spk.hex()} {amount} {tx.full().hex()} 0\n'); lib.stdin.flush()
        return lib.stdout.readline().strip() == '1'
    txs = [read_tx(bytes.fromhex(e['hex'])) for e in spends]
    scripts = [tx.wit[0][-1] for tx in txs]
    specs = [describe(s) for s in scripts]
    emitted = lean_emit([sp for sp, _ in specs])
    print(f"A reader's {len(spends)} spends of the pool lock with two banks, read from results.json as data.")
    print(f"   {'common':>6} {'a bank':>6} {'active':>6} {'clamps':>6} {'flag':>4} {'bytes':>6} {'ops':>4}  {'spends its output':>17} {'the model, byte for byte':>24} {'parser':>6} "
          f"{'model':>8} {'library':>8} {'a satoshi less: model':>21} {'library':>8}")
    bad, flags = 0, []
    for e, tx, script, (_, shape), lean in zip(spends, txs, scripts, specs, emitted):
        spk, amount = bytes.fromhex(e['prev_spk']), e['prev_amount']
        owns = spk == b'\x00\x20' + hashlib.sha256(script).digest()
        same, parsed = lean['script'] == script, lean['parsed'] == 'same'
        prog, end = parse(lean['words'], 0)
        assert end == len(lean['words'])
        items = tx.wit[0][:-1]
        arm = 1 if truthy(items[-1]) else 0
        m1, l1 = model_accepts(script, prog, tx, items, amount), library(spk, amount, tx)
        import copy
        tx2 = copy.deepcopy(tx); tx2.vout[0] = (tx2.vout[0][0] - 1, tx2.vout[0][1])
        m2, l2 = model_accepts(script, prog, tx2, items, amount), library(spk, amount, tx2)
        word = lambda v: 'not asked' if v is None else 'accepts' if v else 'refuses'
        ok = (owns and same and parsed and m1 and not m2 and l1 in (None, True) and l2 in (None, False)
              and lean['ops'] == e['count'] and len(script) == e['bytes']
              and shape['common'] + shape['bank'] == e['active'] and shape['bank'] == e['alternate'])
        flags.append(arm)
        g = len(shape['caps'])
        firsts = sorted({(parse_sig(items[1 + 4 * (g - 1 - k) + 2])[0].bit_length() + 8) // 8 for k in range(g)})
        bad += not ok
        print(f"   {shape['common']:6} {shape['bank']:6} {shape['common'] + shape['bank']:6} {shape['mins']:6} {arm:4} {len(script):6,} {lean['ops']:4}  {'yes' if owns else 'NO':>17} "
              f"{'yes' if same else 'NO':>24} {'same' if parsed else 'NOT':>6} {word(m1):>8} {word(l1):>8} {word(m2):>21} {word(l2):>8}" + ('' if ok else '   NOT AS EXPECTED'))
        print(f"          the lengths its gates ask, read from the script: {shape['caps']}; the first numbers of its eight openings have {firsts} bytes; "
              f"the reader calls this arm {e['arm']}, and the flag on top of the witness is {'true' if arm else 'false'}")
    pairs = [(0, 1), (2, 3)]
    same_script = all(scripts[a] == scripts[b] for a, b in pairs)
    print(f"   The two spends of a layout have one script: {'yes' if same_script else 'NO'}. So both arms sign the same script codes.")
    print('   Judges: the model' + (", and Bitcoin Core's consensus library." if lib else '; the consensus library was NOT built and not asked.'))
    if lib: lib.kill()
    both_arms = all(flags[a] != flags[b] for a, b in pairs)
    print(f"   The two spends of a layout go through different arms: {'yes' if both_arms else 'NO'}.")
    bad += not same_script or not both_arms
    print('FAILED' if bad else 'all checks passed')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
