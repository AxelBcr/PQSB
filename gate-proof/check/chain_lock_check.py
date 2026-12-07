#!/usr/bin/env python3
"""
chain_lock_check.py: the Lean model of the chain, against the scripts that gate_pool_lock.py builds for it.

The chain is a reader's form of the pool lock (multisig/research/gate-private-choices.md, section 4k): a first number
of 21 bytes for every opening, limits of 58 and 59 bytes, and no OP_CODESEPARATOR between gates, so that gate i takes
its first digest where gate i - 1 took its second. gate_pool_lock.py builds five layouts of it: "half reference" and
"half candidate" (the short first number alone, a separator between gates), "chain eight" (two banks, every clamp),
"chain ten" (no banks, the clamp at the last pick only) and "chain ten, every clamp".

gate-proof/lean/GateProof/ChainScript.lean has the model: gates of which none has a separator in front, and
CPoolLock, the lock without banks with every clamp or with the last only.

1. The bytes. Each lock is described to Lean by its commitments, its banks if it has them, whether only the last pick
   has its clamp, and for each gate its length and whether a separator stands in front. XEmitCheck.lean writes the
   model's script out. It has to be the builder's script byte for byte, every separator has to set the place that the
   builder records, and for a chain gate k has to take the places k and k + 1 of the g + 1 places, as
   PGatesRun.chain_at proves of the model. XParse.lean has to read the builder's bytes back as the model's script.
2. The verdict. The model's script is run by an interpreter for the words that Lean printed, on the owner's spend and
   on changed witnesses, and an unmodified Bitcoin Core is asked for block validity of the same. Bitcoin Core's
   consensus library is asked too when ../../verifier is built. Locks are spent with every gate at 59 bytes, which the
   Python search finds in seconds. The real limits need the solver.
3. The reader's script. multisig/research/readers/2026-11-29-half-generator-chain/files/results.json is read as data.
   Nothing of the reader's code is run or imported. Its script has SHA-256 commitments in three pairs of banks, which
   the model does not have. From its first gate to its end it is compared with the model's gates and end, byte for
   byte.

    python3 chain_lock_check.py --bytes                                       # parts 1 and 3: about 20 s, no node
    BITCOIN_BIN=/path/to/bitcoin/bin python3 chain_lock_check.py --quick      # about 40 s
    BITCOIN_BIN=/path/to/bitcoin/bin python3 chain_lock_check.py              # about 1 min
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
READER = os.path.join(HERE, '..', '..', 'multisig', 'research', 'readers', '2026-11-29-half-generator-chain', 'files', 'results.json')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
sys.path.insert(0, HERE)
import gate_pool  # noqa: E402
import gate_pool_lock  # noqa: E402
from gate_pool_lock import GatePool  # noqa: E402
from pool_lock_check import judge_lock2, lean_emit  # noqa: E402
from pool_reader_check import read_tx, tokens  # noqa: E402

OP_SIZE, OP_CODESEPARATOR = 0x82, 0xab
GATE_START = bytes([0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82])      # OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY 3 OP_PICK OP_SIZE
SMALL = {
    'three gates, a pool of 12, the chain, every clamp': dict(pool=12, clamp='all'),
    'three gates, a pool of 12, the chain, the clamp at the last pick': dict(pool=12, clamp='last'),
    'three gates, banks of 4 and 8 common, the chain, every clamp': dict(pool=0, banks=(8, 4), clamp='all'),
    'three gates, banks of 4 and 8 common, the chain, the clamp at the last pick': dict(pool=0, banks=(8, 4), clamp='last'),
}
JUDGED = list(SMALL) + ['chain eight, every gate at 59', 'chain ten, every gate at 59', 'chain ten, every clamp, every gate at 59',
                        'half candidate, every gate at 59']


def spec(lock):
    """The lock as one line for XEmitCheck.lean: the commitments in the order of the script, whether only the last
    pick has its clamp, for each gate whether a separator stands in front and its length, the key, and the builder's
    bytes for the parser."""
    hashes = [item[1:].hex() for o, item in gate_pool.parse(lock.script) if o == 20]
    few = '1' if lock.clamp == 'last' else '0'
    if lock.banks:
        C, B = lock.banks
        assert len(hashes) == C + 2 * B
        w = ['bpoollock', str(B)] + hashes[:2 * B] + [str(C)] + hashes[2 * B:] + [few, str(lock.g)]
    else:
        w = ['cpoollock', str(len(hashes))] + hashes + [few, str(lock.g)]
    for k, cap in enumerate(lock.caps): w += ['1' if (k and not lock.chain) else '0', str(cap)]
    return ' '.join(w + [lock.fresh_pub.hex(), lock.script.hex()])


def built():
    out = {}
    for name in gate_pool_lock.NEW_POOLS:
        out[name + ', its target'] = gate_pool_lock.build_pool(name, gate_pool_lock.caps_for(name, 'target'), label='chain lock check')
        out[name + ', every gate at 59'] = gate_pool_lock.build_pool(name, gate_pool_lock.caps_for(name, 'loose'), label='chain lock check')
    for name, kw in SMALL.items():
        kw = dict(kw)
        out[name] = GatePool('chain lock check small', [59, 59, 59], kw.pop('pool'), shared=True, half=True, chain=True, **kw)
    return out


def reader_part():
    """The reader's script from its first gate on, against the model's gates and end. Returns the number of failures."""
    if not os.path.exists(READER):
        print("\n3. The reader's script is not here: no comparison.")
        return 0
    rec = json.load(open(READER))[0]
    scripts = [read_tx(bytes.fromhex(c['raw'])).wit[0][-1] for c in rec['cases']]
    theirs = scripts[0]
    at = theirs.index(GATE_START)
    tail = theirs[at:]
    t = tokens(tail)
    caps = [t[j + 1][1][0] for j in range(len(t)) if t[j][0] == OP_SIZE]
    key = [d for o, d in t if d is not None][-1]
    w = ['gatesonly', str(len(caps))]
    for cap in caps: w += ['0', str(cap)]
    lean = lean_emit([' '.join(w + [key.hex(), tail.hex()])])[0]
    same, parsed = lean['script'] == tail, lean['parsed'] == 'same'
    one = all(s == theirs for s in scripts)
    print(f"\n3. The reader's script, read as data from the {len(scripts)} spends of results.json: {len(theirs):,} bytes. Its commitments are")
    print(f'   SHA-256 values in three pairs of banks, which the model does not have. From its first gate, at byte {at:,}, to its end:')
    print(f'   {len(tail)} bytes, {len(caps)} gates that ask {caps}, {tail.count(bytes([OP_CODESEPARATOR]))} separators.')
    print(f"   The model's gates and end for these lengths and this key are these bytes: {'yes' if same else 'NO'}. The parser reads them as the model's: "
          f"{'yes' if parsed else 'NO'}.")
    print(f"   The separators of the model set the places {[at + s for s in lean['seps']]} of the reader's script, one in each gate and none between gates.")
    print(f"   All {len(scripts)} spends have this one script: {'yes' if one else 'NO'}.")
    print("   The model's verdict on the reader's spends is not given: the part of the script in front of the gates is not in the model.")
    return (not same) + (not parsed) + (not one) + (len(lean['seps']) != len(caps))


def main():
    t0 = time.time()
    locks = built()
    names = list(locks)
    emitted = dict(zip(names, lean_emit([spec(locks[name]) for name in names])))
    print(f'1. The bytes. {len(names)} locks of gate_pool_lock.py with a first number of 21 bytes, each described to ChainScript.lean by its commitments,')
    print('   its clamps, its lengths and where a separator stands.')
    print(f"   {'lock':78} {'gates':>5} {'pool':>5} {'bytes':>6} {'ops':>4} {'seps':>4}  {'same bytes':>10} {'same places':>11} {'gate k at places k, k+1':>23} {'parser':>6}")
    bad = []
    for name in names:
        lock, lean = locks[name], emitted[name]
        same = lean['script'] == lock.script
        places = [0] + lean['seps']
        same_places = places == lock.sep
        if lock.chain: chained = lock.code == [(places[k], places[k + 1]) for k in range(lock.g)] and len(places) == lock.g + 1
        else: chained = None
        parsed = lean['parsed'] == 'same'
        if not (same and same_places and parsed and chained is not False and lean['ops'] == lock.ops()): bad.append(name)
        print(f"   {name:78} {lock.g:5} {lock.M:5} {len(lock.script):6,} {lock.ops():4} {len(lean['seps']):4}  {'yes' if same else 'NO':>10} {'yes' if same_places else 'NO':>11} "
              f"{'no chain' if chained is None else 'yes' if chained else 'NO':>23} {'same' if parsed else 'NOT':>6}"
              + ('' if lean['ops'] == lock.ops() else f"   the model counts {lean['ops']} operations"))
    print(f"   {len(names) - len(bad)} of {len(names)}: the model's script is the builder's script byte for byte, every separator sets the place that it records,")
    print('   and its bytes, parsed by XParse.lean, are the script of the model. A chain of g gates has g separators and g + 1 places.')
    reader_bad = reader_part() if '--bytes' in sys.argv else 0
    if '--bytes' in sys.argv:
        print('FAILED' if bad or reader_bad else 'all checks passed')
        sys.exit(1 if bad or reader_bad else 0)

    bases = 3 if '--quick' in sys.argv else 12
    print('\n2. The verdict. The script that ChainScript.lean writes out, run by the model and by Bitcoin Core. Every gate at 59 bytes.')
    rows, total, accepted, wrong, with_lib = {}, 0, 0, [], True
    for i, name in enumerate(JUDGED):
        tally, w, has_lib, lock = judge_lock2(name, locks[name], emitted[name]['words'], bases, 2140 + i, 18830 + i)
        wrong += w; with_lib &= has_lib
        cases, acc = sum(t[0] for t in tally.values()), sum(t[2] for t in tally.values())
        total += cases; accepted += acc
        print(f'   {name:78} {lock.g:2} gates, {lock.M:3} commitments on the stack, {len(lock.script):5,} bytes: {cases:4} cases, {acc:3} accepted')
        for kind, t in tally.items():
            r = rows.setdefault(kind, [0, 0, 0])
            for j in range(3): r[j] += t[j]
    print('   Judges: an unmodified node asked for block validity' + (", and Bitcoin Core's consensus library." if with_lib else '; the consensus library was NOT built and not asked.'))
    print(f"\n   {'the change':80} {'cases':>6} {'model':>6} {'node':>6}")
    for kind in sorted(rows): print(f'   {kind:80} {rows[kind][0]:6} {rows[kind][1]:6} {rows[kind][2]:6}')
    print(f'\n   {total:,} cases, {accepted:,} accepted by the node and {total - accepted:,} refused; the model and Bitcoin Core disagree in {len(wrong)}')
    for w in wrong[:20]: print('   DISAGREE', w)
    reader_bad = reader_part()
    print(f'\n{time.time() - t0:.0f} s')
    print('FAILED' if wrong or bad or reader_bad else 'all checks passed')
    sys.exit(1 if wrong or bad or reader_bad else 0)


if __name__ == '__main__':
    main()
