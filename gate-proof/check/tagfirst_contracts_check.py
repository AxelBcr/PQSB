#!/usr/bin/env python3
"""
tagfirst_contracts_check.py: contracts 7 and 8 of TagFirst.lean, and the stack effect of OP_2DUP, OP_3DUP, OP_SUB,
OP_ABS and OP_ADD as IOp gives it, on an unmodified Bitcoin Core (block validity, regtest, a throwaway node), and on
its consensus library when the verifier is built.

In this repository (veilgets/test-pqsb-stuff) the helpers of multisig/research/scripts are not here. The scripts are
written with qsb2.script.push, spent with qsb2.tx, judged by the consensus library through qsb2.check.consensus_output
(pqai-btc-everything/implementation-app/verifier, built with cargo build --release), and the node is qsb2.check.Node,
a throwaway regtest node, when bitcoind is found (BITCOIN_BIN or the PATH). Without a node the library alone is asked,
and the output says so.

Each case is a P2WSH script spent with no other witness item; it is accepted when it leaves one true item.

* Contract 8: OP_HASH160 and OP_RIPEMD160 push 20 bytes, for items of 0, 1, 20, 33 and 75 bytes.
* Contract 7: a negative number is no depth for OP_ROLL; an item of five bytes is no number for OP_ADD; OP_SUB may push
  2^31, which the next OP_ADD refuses, and 2^31 - 2 it accepts; a signed result reads back as itself (OP_NUMEQUAL);
  OP_ABS of a negative number.
* The opcodes: OP_2DUP leaves `b a b a`, OP_3DUP `c b a c b a`, top first; OP_SUB is second minus top.

    BITCOIN_BIN=/path/to/bitcoin/bin python3 tagfirst_contracts_check.py      # seconds
    python3 tagfirst_contracts_check.py                                       # the consensus library alone
"""
import hashlib
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
APP = os.path.join(HERE, '..', '..', 'pqai-btc-everything', 'implementation-app')
sys.path.insert(0, APP)
from qsb2.script import push  # noqa: E402
from qsb2.tx import Tx, Input, p2wsh_address  # noqa: E402
from qsb2 import check  # noqa: E402

OP = dict(OP_0=0x00, OP_1NEGATE=0x4f, OP_1=0x51, OP_2=0x52, OP_3=0x53, OP_DROP=0x75, OP_ROLL=0x7a, OP_SIZE=0x82,
          OP_EQUAL=0x87, OP_EQUALVERIFY=0x88, OP_HASH160=0xa9, OP_RIPEMD160=0xa6, OP_ADD=0x93, OP_SUB=0x94,
          OP_ABS=0x90, OP_2DUP=0x6e, OP_3DUP=0x6f, OP_NUMEQUAL=0x9c, OP_NUMEQUALVERIFY=0x9d)


def enc(v):
    """CScriptNum, minimal."""
    if v == 0: return b''
    neg, a, out = v < 0, abs(v), bytearray()
    while a: out.append(a & 0xff); a >>= 8
    if out[-1] & 0x80: out.append(0x80 if neg else 0)
    elif neg: out[-1] |= 0x80
    return bytes(out)


def cases():
    o = lambda *names: bytes(OP[x] for x in names)
    num = lambda v: push(enc(v)) if v else o('OP_0')
    out = []
    for x in (b'', b'\x01', bytes(range(20)), bytes(33), bytes(range(75))):
        for h in ('OP_HASH160', 'OP_RIPEMD160'):
            out.append((f'contract 8: {h} of {len(x)} bytes has 20', push(x) + o(h, 'OP_SIZE') + num(20) +
                        o('OP_EQUALVERIFY', 'OP_DROP', 'OP_1'), True))
            out.append((f'contract 8: {h} of {len(x)} bytes has 21 (refused)', push(x) + o(h, 'OP_SIZE') + num(21) +
                        o('OP_EQUALVERIFY', 'OP_DROP', 'OP_1'), False))
    out.append(('contract 7: a negative depth for OP_ROLL (refused)', o('OP_1', 'OP_1NEGATE', 'OP_ROLL'), False))
    out.append(('contract 7: five bytes are no number for OP_ADD (refused)',
                push(b'\x00\x00\x00\x80\x00') + o('OP_1', 'OP_ADD', 'OP_DROP', 'OP_1'), False))
    out.append(('contract 7: OP_SUB gives 2^31, the next OP_ADD refuses it',
                num(2 ** 31 - 1) + o('OP_1NEGATE', 'OP_SUB', 'OP_1', 'OP_ADD', 'OP_DROP', 'OP_1'), False))
    out.append(('contract 7: OP_SUB gives 2^31 - 2, the next OP_ADD takes it',
                num(2 ** 31 - 1) + o('OP_1', 'OP_SUB', 'OP_1', 'OP_ADD', 'OP_DROP', 'OP_1'), True))
    for a, b in ((3, 10), (10, 3), (-(2 ** 31 - 1), 0), (2 ** 30, -(2 ** 30 - 1)), (-5, -5)):
        out.append((f'contract 7: {a} - {b} reads back as {a - b}', num(a) + num(b) + o('OP_SUB') + num(a - b) +
                    o('OP_NUMEQUAL'), True))
    out.append(('contract 7: OP_ABS of -7 is 7', num(-7) + o('OP_ABS') + num(7) + o('OP_NUMEQUAL'), True))
    out.append(('OP_2DUP leaves b a b a, top first', o('OP_1', 'OP_2', 'OP_2DUP') + o('OP_2', 'OP_EQUALVERIFY', 'OP_1',
                'OP_EQUALVERIFY', 'OP_2', 'OP_EQUALVERIFY', 'OP_1', 'OP_EQUAL'), True))
    out.append(('OP_3DUP leaves c b a c b a, top first', o('OP_1', 'OP_2', 'OP_3', 'OP_3DUP') +
                o('OP_3', 'OP_EQUALVERIFY', 'OP_2', 'OP_EQUALVERIFY', 'OP_1', 'OP_EQUALVERIFY', 'OP_3', 'OP_EQUALVERIFY',
                  'OP_2', 'OP_EQUALVERIFY', 'OP_1', 'OP_EQUAL'), True))
    out.append(('OP_SUB is the second item less the top', num(9) + num(4) + o('OP_SUB') + num(5) + o('OP_NUMEQUAL'), True))
    out.append(('OP_ADD of a negative and a positive', num(-9) + num(4) + o('OP_ADD') + num(-5) + o('OP_NUMEQUAL'), True))
    return out


VALUE, PAID = 10_000, 1_000


def spend(txid, vout, script):
    tx = Tx(2, 0); tx.inputs.append(Input(txid, vout, witness=[script]))
    tx.outputs.append((PAID, b'\x00\x14' + b'\x55' * 20))
    return tx


def library(script, tx):
    if not os.path.exists(check.VERIFIER): return None
    return check.consensus_output(tx.serialize().hex(), b'\x00\x20' + hashlib.sha256(script).digest(), VALUE)


def have_node():
    try: check.bitcoind(); return True
    except SystemExit: return False


def main():
    cs = cases()
    node = check.Node(port=18895) if have_node() else None
    rows, bad = [], []
    try:
        coins = []
        if node:
            for _, script, _ in cs:
                txid = node.call('sendtoaddress', p2wsh_address('regtest', script), VALUE / 1e8)
                out = node.call('getrawtransaction', txid, True)['vout']
                want = '0020' + hashlib.sha256(script).hexdigest()
                coins.append((txid, next(o['n'] for o in out if o['scriptPubKey']['hex'] == want)))
            node.call('generatetoaddress', 1, node.addr)
        else:
            coins = [(hashlib.sha256(script).hexdigest(), 0) for _, script, _ in cs]
        for (name, script, want), (txid, vout) in zip(cs, coins):
            tx = spend(txid, vout, script)
            libv = library(script, tx)
            core = None
            if node:
                try: core = 'hash' in node.call('generateblock', node.addr, [tx.serialize().hex()], False)
                except RuntimeError: core = False           # an invalid block is refused with an error
            rows.append((name, want, core, libv))
            if (core is not None and core != want) or (libv is not None and libv != want): bad.append(name)
    finally:
        if node: node.stop()
    asked = []
    if rows and rows[0][2] is not None: asked.append('an unmodified node (block validity)')
    if rows and rows[0][3] is not None: asked.append('the consensus library')
    print('Contracts 7 and 8 and the opcodes of IOp, asked of ' + (' and '.join(asked) or 'NOTHING: no node and no library') + '.')
    if not node: print('   No bitcoind was found: the node was NOT asked.')
    for name, want, core, libv in rows:
        print(f"   {name:62} expected {'accept' if want else 'refuse':6}; node "
              f"{'-' if core is None else 'accept' if core else 'refuse':6}; library "
              f"{'-' if libv is None else 'accept' if libv else 'refuse'}")
    print(f'{len(rows)} cases, {len(rows) - len(bad)} as expected')
    print('FAILED' if bad or not asked else 'all checks passed')
    sys.exit(1 if bad or not asked else 0)


if __name__ == '__main__':
    main()
