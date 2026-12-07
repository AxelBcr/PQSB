#!/usr/bin/env python3
"""
pins_mainnet_check.py: the two locks with pins spent on Bitcoin's main network, read as data, against the Lean model of
gate-proof/lean/GateProof/Pins.lean.

The transactions are mainnet/pins-88-1-funding.hex, pins-88-1-spend.hex, pins-91-1-funding.hex and pins-91-1-spend.hex
of the branch pqai-btc-pins, read from the worktree named by QSB2_PINS_TREE (p2wsh_pins_levels.py). They are data: no
secret of either lock is read or needed, and nothing is sent anywhere. For each spend:

1. The witness script is what the funded output commits to (SHA256 of it is the P2WSH program), and its layout is the
   level's: level 88 of p2wsh_pins.LEVELS, and PinLock.generate((54,) + (59,) * 7, 110, 4), the paper's third profile.
2. The model's script is these bytes: the script is described to Lean by its commitments, its pins, its lengths and its
   key (a `pinlock` line of XEmitCheck.lean); the model writes the same bytes back and the parser of PinsBytes.lean
   reads them as the model's script; 201 operations.
3. The model accepts the mined witness: the words that Lean prints for the script are run on the witness by the
   interpreter of pins_lock_check.py, with each OP_CHECKSIG checked against the BIP143 digest of the mined spend with
   the funded amount. Exactly one true item is left.
4. Each position opens the commitment its index picks: the witness is read as pflat lays it out (for each position an
   index, B, the opening, A, T and at a pinned position a tag; then the last item), the indexes are run through pinRun
   (Pins.lean's definition, transcribed) on the pool in the order of the stack, and HASH160 of each opening is the entry
   its position takes, RIPEMD160 of each tag the entry its pin takes, and T has the length of its gate.
5. The count of arrangements: Lean's `arrangements` (PinsCount.lean, run by XEmitCheck.lean) on the gate entries of the
   spend, the RIPEMD160 of its tags and the pool. Expected 120 and 24, the cutoffs of the two locks.

    QSB2_PINS_TREE=../qsb2-pins-tree python3 pins_mainnet_check.py        # about a minute, no node; needs gate-proof/lean built
"""
import hashlib
import os
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pins_lock_check as plc  # noqa: E402  (puts multisig/research/scripts on the path)
import p2wsh_pins_levels  # noqa: E402
from gate_rules_check import N, digest, lincomb, parse_key, parse_sig, script_num  # noqa: E402
from p2wsh_reveal import Tx, p2wsh  # noqa: E402

SPENDS = (   # file prefix, level (p2wsh_pins_levels), expected arrangements, txid of the spend in docs/pins.md
    ('pins-88-1', 88, 120, 'fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4'),
    ('pins-91-1', 91, 24, 'd3bbe6673309c8ab83bd88efaa1fb1752227e9c2c39e7dfbff68839a0a295840'),
)


def varint(b, pos):
    v = b[pos]
    if v < 0xfd: return v, pos + 1
    size = {0xfd: 2, 0xfe: 4, 0xff: 8}[v]
    return int.from_bytes(b[pos + 1:pos + 1 + size], 'little'), pos + 1 + size


def read_tx(raw):
    """A transaction from its bytes, as the Tx of p2wsh_reveal.py; checked by writing it back."""
    ver = struct.unpack('<i', raw[:4])[0]
    pos, seg = 4, raw[4] == 0 and raw[5] == 1
    if seg: pos += 2
    tx = Tx()
    n, pos = varint(raw, pos)
    for _ in range(n):
        txid = raw[pos:pos + 32][::-1].hex(); vout = struct.unpack('<I', raw[pos + 32:pos + 36])[0]; pos += 36
        sl, pos = varint(raw, pos)
        if sl: raise ValueError('a script sig: not a SegWit spend of these locks')
        seq = struct.unpack('<I', raw[pos:pos + 4])[0]; pos += 4
        tx.vin.append((txid, vout, seq))
    n, pos = varint(raw, pos)
    for _ in range(n):
        sats = struct.unpack('<q', raw[pos:pos + 8])[0]; pos += 8
        sl, pos = varint(raw, pos)
        tx.vout.append((sats, raw[pos:pos + sl])); pos += sl
    for _ in range(len(tx.vin) if seg else 0):
        m, pos = varint(raw, pos)
        items = []
        for _ in range(m):
            il, pos = varint(raw, pos)
            items.append(raw[pos:pos + il]); pos += il
        tx.wit.append(items)
    if not seg: tx.wit = [[] for _ in tx.vin]
    tx.locktime = struct.unpack('<I', raw[pos:pos + 4])[0]; pos += 4
    if pos != len(raw) or ver != 2 or tx.full() != raw:
        raise ValueError('the transaction does not read back as itself (version 2 expected)')
    return tx


def pin_run(k, i, left, ds):
    """pinRun of Pins.lean: (gate entries, pin entries, left) or None."""
    if not ds: return [], [], left
    d = ds[0]
    if d is None or not 0 <= d < len(left): return None
    e, rest = left[d], left[:d] + left[d + 1:]
    if i < k:
        if not d + i < len(rest): return None
        c, rest2 = rest[d + i], rest[:d + i] + rest[d + i + 1:]
        r = pin_run(k, i + 1, rest2, ds[1:])
        return None if r is None else ([e] + r[0], [c] + r[1], r[2])
    r = pin_run(k, i + 1, rest, ds[1:])
    return None if r is None else ([e] + r[0], r[1], r[2])


def main():
    t = p2wsh_pins_levels.tree()
    pins, note = p2wsh_pins_levels.builder()
    bad = []
    def check(name, ok):
        print(f"   {name}: {'yes' if ok else 'NO'}")
        if not ok: bad.append(name)

    print(f'The two locks with pins spent on mainnet, read as data from {os.path.join(os.path.basename(t), "mainnet")};')
    print(f'layouts from {note}.')
    for prefix, level, want, spend_txid in SPENDS:
        fund = read_tx(bytes.fromhex(open(os.path.join(t, 'mainnet', prefix + '-funding.hex')).read().strip()))
        spend = read_tx(bytes.fromhex(open(os.path.join(t, 'mainnet', prefix + '-spend.hex')).read().strip()))
        print(f'\n{prefix}: spend {spend.txid()}, of the funding {fund.txid()}')
        check('the spend is the one that docs/pins.md names', spend.txid() == spend_txid)
        nin = next(j for j, v in enumerate(spend.vin) if v[0] == fund.txid())
        amount, spk = fund.vout[spend.vin[nin][1]]
        wit = spend.wit[nin]
        script, items = wit[-1], wit[:-1]
        # 1
        check(f'1. the witness script ({len(script):,} bytes) is the one the funded output of {amount:,} sats commits to',
              spk == p2wsh(script))
        pool, k, caps, key = p2wsh_pins_levels.describe(script)
        limits, n, kk = p2wsh_pins_levels.EXTRA[level] if level in p2wsh_pins_levels.EXTRA else pins.LEVELS[level]
        check(f'   its layout: {len(caps)} positions at {caps[0]}, then {len(caps) - 1} of 59 bytes, {len(pool)} commitments, '
              f'{k} pins, as {"the paper" + chr(39) + "s third profile" if level in p2wsh_pins_levels.EXTRA else f"level {level}"}',
              tuple(caps) == tuple(limits) and len(pool) == n and k == kk)
        # 2
        lean =plc.lean_run([p2wsh_pins_levels.spec(script)])[0]
        check("2. the model writes these bytes, the parser reads them as the model's script, 201 operations",
              lean['script'] == script and lean.get('parsed') == 'same' and lean['ops'] == 201)
        # 3
        def sig_ok(sep, sig, k_):
            ps, pk = parse_sig(sig), parse_key(k_)
            if ps is None or pk is None: return False
            r, s, ht = ps
            w = pow(s, -1, N)
            pt = lincomb(digest(spend, nin, script[sep:], amount, ht) * w % N, r * w % N, pk)
            return pt is not None and pt[0] % N == r
        ok, at = plc.trace(lean['words'], items, sig_ok)
        check(f'3. the model accepts the mined witness ({len(items)} items before the script)', ok and at is None)
        # 4
        top = items[::-1]
        idx, groups, tags, pos = [], [], [], 0
        for i in range(len(caps)):
            g = top[pos:pos + (6 if i < k else 5)]
            idx.append(script_num(g[0])); groups.append(g[1:5])
            if i < k: tags.append(g[5])
            pos += 6 if i < k else 5
        check('4. the witness is pflat: an index, B, the opening, A, T at each position, a tag at each pinned one, one last item',
              pos == len(top) - 1)
        run = pin_run(k, 0, pool[::-1], idx)
        gE, pE, left = run if run else (None, None, None)
        opens = run is not None and gE == [plc.h160(gr[1]) for gr in groups]
        pinned = run is not None and pE == [plc.ripemd(x) for x in tags]
        lengths = all(len(gr[3]) == c for gr, c in zip(groups, caps))
        check(f'   indexes {idx}: each position opens the commitment its index picks', opens)
        check('   each pin takes the commitment that RIPEMD160 of its tag is', pinned)
        check(f'   T of each position has its gate\'s length', lengths)
        # 5
        line = ['pwalk', str(k), str(len(tags))] + [plc.ripemd(x).hex() for x in tags] + [str(len(pool))]
        line += [c.hex() for c in pool[::-1]] + [str(len(caps))] + [e.hex() for e in gE] + ['0']
        got = plc.lean_run([' '.join(line)])[0]['arrangements']
        check(f"5. Lean's arrangements for the spend: {got}, the cutoff {want}", got == want)

    print('\nFAILED' if bad else '\nall checks passed')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
