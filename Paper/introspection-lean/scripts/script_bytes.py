"""Compare the lock scripts of Introspection/PQSB/ScriptLock.lean and TagsBasic.lean with the
Python builders.

Bytes. For every level of p2wsh_pins.LEVELS, the deployed 91-bit layout of the paper (DEPLOYED),
the old layout of p2wsh.py without pins and every level of p2wsh_tags.LEVELS (three layouts,
TAG_LAYOUTS), the script of p2wsh_pins.script_of, p2wsh.script_of or p2wsh_tags.script_of on
random commitments and key, and for every level of legacy_four.LEVELS the script of a lock that
legacy_four.Lock.level generates, are written next to the bytes that Lean computes from the same
public data (segwitLock, tagsLock, legacyLock).

Mainnet. The lock scripts of the mainnet spends (script_bytes_mainnet.json, fetched once from
mempool.space, so the check runs offline): the witness scripts of the PQSB-segwit spends and the
bare scriptPubKey of the PQSB-legacy spend. The public data (commitments, keys, dummy signatures)
is read from the script, the Python builder must give the script back, and Lean must give the
same bytes. The first spend (no pins, c = 0) is a byte check only: the theorems need c >= 1. For
the legacy spend both the prefix (legacyPrefix, through repetition 0's selection) and the whole
lock (legacyLock) are compared.

Honest runs. For the same levels, Lean's interpreter (Script.run) runs the Lean script on an
honest stack laid out as the Python signer lays it out (p2wsh.Lock.witness with the picks and
pins of p2wsh_pins.picks; legacy_four.Lock.script_sig with the indices of _layout;
p2wsh_tags.TagLock.witness with the numbers and tags of p2wsh_tags.solve_tags on random
distinct entries, redrawn until the tags fit), under a toy computable oracle and signature
checks that always pass. Every run must accept: the model does not reject what the builders
spend, so the theorems about it are not vacuous.

Negative runs. Each level of p2wsh_tags.LEVELS also runs two tampered witnesses that must be
rejected: two tags exchanged, and one number moved by one. The oracle Hc keeps 8 bits of each
hash (93 distinct commitments among 113 openings), so a tampered run could pass by chance; the
runs of the lock with tags use Ht, whose 64 bits make that impossible.

Lean runs in WSL on the build tree of check.sh, which must hold a built
Introspection.PQSB.TagsBasic (check.sh Introspection/PQSB/TagsBasic.lean --build).

    python Paper/introspection-lean/scripts/script_bytes.py
"""
import json
import os
import pathlib
import random
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'pqai-btc-everything' / 'implementation-app'))
from qsb2 import p2wsh, p2wsh_pins, p2wsh_tags, legacy_four  # noqa: E402

GEN = '.script_bytes/Gen.lean'      # in the WSL build tree, not in the sources
DATA = pathlib.Path(__file__).with_name('script_bytes_mainnet.json')

# The deployed 91-bit layout of the paper, not a level of p2wsh_pins.LEVELS: limits, n, pins.
DEPLOYED = {91: ((54,) + (59,) * 7, 110, 4)}

# The layouts of p2wsh_tags.LEVELS (schedule, joins) and their definitions in TagsBasic.lean.
TAG_LAYOUTS = {('AllBlCllllf', '422'): 'L422', ('AlBllCllllf', '224'): 'L224',
               ('AllBlClllllf', '424'): 'L424'}

# The toy oracle, the signature checks that always pass, and the honest items, in Lean.
PRELUDE = r'''
import Introspection.PQSB.TagsBasic
open Introspection.PQSB Introspection.PQSB.Script

def Hc : Point → Answer := fun x i =>
  byte ((x.2.val.foldl (fun a b => (a * 131 + b.val) % 1000003)
    (match x.1 with | .sha256 => 1 | .ripemd160 => 2 | .sha1 => 3)) + 7 * i.val)
def env : Env := ⟨Hc, fun _ _ _ => true, fun _ _ _ => true⟩
def sig (i j : Nat) : Bytes := Bytes.ofList [byte 0x30, byte i, byte j, byte (j / 256)]
def xs (e : Nat) : Bytes := Bytes.ofList [byte 0x78, byte e, byte (e / 256)]
def filler (n : Nat) : Bytes := Bytes.ofList (List.replicate n (byte 0x55))
def accW (ops : List Op) (w : Stack) : Bool :=
  match run env 0 ops w with | some [x] => castToBool x | _ => false
def accB (ops : List Op) (w : Stack) : Bool :=
  match run env 0 ops w with | some (x :: _) => castToBool x | _ => false
def Ht : Point → Answer := fun x i =>
  byte ((x.2.val.foldl (fun a b => (a * 1000003 + b.val + 1) % 18446744073709551557)
    (match x.1 with | .sha256 => 1 | .ripemd160 => 2 | .sha1 => 3)) / 256 ^ (i.val % 8) + 7 * i.val)
def envT : Env := ⟨Ht, fun _ _ _ => true, fun _ _ _ => true⟩
def accT (ops : List Op) (w : Stack) : Bool :=
  match run envT 0 ops w with | some [x] => castToBool x | _ => false
def at! (l : List Bytes) (e : Nat) : Bytes := l.getD e empty

def main : IO Unit := do
'''


def lean_list(xs):
    return '[' + ', '.join(xs) + ']'


def hexes(bs):
    return lean_list('"%s"' % b.hex() for b in bs)


def segwit_lean(coms, pub, limits, k):
    return ('toHex (serialize (segwitLock (n := %d) '
            '(fun j => ofHex ((%s : List String).getD j "")) (ofHex "%s") %s %d))'
            % (len(coms), hexes(coms), pub.hex(), lean_list(map(str, limits)), k))


def segwit_bytes(limits, n, k, build):
    coms = [os.urandom(20) for _ in range(n)]
    pub = b'\x02' + os.urandom(32)
    return build(coms, pub).hex(), segwit_lean(coms, pub, limits, k)


def segwit_honest(limits, n, k):
    """An honest witness, top first: for each position idx, B, opening, A, T, [tag], then the
    ordinary signature (p2wsh.Lock.witness)."""
    h = len(limits)
    while True:
        entries = random.sample(range(n), h)
        got = p2wsh_pins.picks(n, k, entries)
        if got: break
    idx, tags = got
    w = []
    for i in range(h):
        w += ['encode %d' % idx[i], 'filler 33', 'sig 0 %d' % entries[i], 'filler 33',
              'filler %d' % limits[i]]
        w += ['sha256 Hc (sig 0 %d)' % tags[i]] if i < k else []
    w += ['filler 72']
    coms = lean_list('hash160 Hc (sig 0 %d)' % j for j in range(n))
    lean = ('toString (accW (segwitLock (n := %d) (fun j => at! %s j) (filler 33) %s %d) %s)'
            % (n, coms, lean_list(map(str, limits)), k, lean_list(w)))
    return 'true', lean


def tags_bytes(limits, n, sched, joins, layout):
    coms = [os.urandom(20) for _ in range(n)]
    pub = b'\x02' + os.urandom(32)
    lean = ('toHex (serialize (tagsLock (n := %d) (fun j => ofHex ((%s : List String).getD j "")) '
            '(ofHex "%s") %s %s))'
            % (n, hexes(coms), pub.hex(), lean_list(map(str, limits)), layout))
    return p2wsh_tags.script_of(coms, pub, limits, sched, joins).hex(), lean


def tags_runs(limits, n, sched, joins, layout):
    """The honest run of a level of p2wsh_tags.LEVELS, and two tampered ones that must fail: two
    tags exchanged, one number moved by one. The stack, top first, is TagLock.witness upside
    down: per position its number, B, opening, A, T; then the tags, the last group's on top;
    then the ordinary signature. Commitments hash160 Ht (xs e), tags sha256 Ht (xs e)."""
    h = len(limits)
    while True:                                       # redrawn until the tags fit
        entries = random.sample(range(n), h)
        got = p2wsh_tags.solve_tags(n, sched, joins, entries)
        if got: break
    tags, nums = got
    tops = ['sha256 Ht (xs %d)' % tags[g] for g in sorted(tags, reverse=True)]

    def run(nums, tops):
        w = []
        for i in range(h):
            w += ['encode %d' % nums[i], 'filler 33', 'xs %d' % entries[i], 'filler 33',
                  'filler %d' % limits[i]]
        return ('toString (accT (tagsLock (n := %d) (fun j => hash160 Ht (xs j.val)) (filler 33) '
                '%s %s) %s)' % (n, lean_list(map(str, limits)), layout,
                                lean_list(w + tops + ['filler 72'])))
    moved = list(nums)
    moved[random.randrange(h)] += 1
    return [('honest run', 'true', run(nums, tops)),
            ('tags swapped rejected', 'false', run(nums, tops[1:2] + tops[:1] + tops[2:])),
            ('number +1 rejected', 'false', run(moved, tops))]


def legacy_lean(bits):
    D, t, K, Ns = legacy_four.LEVELS[bits]
    nat4 = lambda xs: '(fun i => (%s : List Nat).getD i 0)' % lean_list(map(str, xs))
    return '({ D := %s, t := %s, N := %s, K := %d } : Legacy)' % (nat4(D), nat4(t), nat4(Ns), K)


def legacy_lean_lock(bits, pub, J, allcoms, prefix=False):
    """legacyLock, or with prefix=True its legacyPrefix, of the level and the public data."""
    L = legacy_lean(bits)
    p = '(fun e => ofHex ((%s : List String).getD e ""))' % hexes(allcoms)
    if prefix:
        return ('toHex (serialize (legacyPrefix %s.items (%s.D 0) (ofHex "%s") (%s.P0 %s)))'
                % (L, L, pub.hex(), L, p))
    return ('toHex (serialize (legacyLock %s (ofHex "%s") '
            '(fun e => ofHex ((%s : List String).getD e "")) %s))'
            % (L, pub.hex(), hexes(J), p))


def legacy_bytes(bits, lock):
    allcoms = [c for v in lock.scoms for c in v] + lock.coms
    return lock.script.hex(), legacy_lean_lock(bits, lock.pub, lock.J, allcoms)


def legacy_honest(bits, lock):
    """An honest stack, top first, for the choice `other` of Lock.build: the last scalar of each
    vector and the last list entries (Lock.script_sig)."""
    K, t, Ns = lock.K, lock.t, lock.Ns
    picks = [n - 1 for n in Ns]
    subs = [list(range(K, K - t[0], -1)), list(range(K - t[0], K - t[0] - t[1], -1)),
            list(range(K - t[0] - t[1], K - t[0] - t[1] - t[2], -1))]
    honest = lock._layout((picks, subs))[3]
    opened = {1: 'xs %d', 2: 'sha256 Hc (xs %d)', 3: 'sha256 Hc (sha256 Hc (xs %d))'}
    items = []
    for lab in lock.witness_labels():
        kind = lab[0]
        if kind in ('mi', 'idx'): items.append('encode %d' % honest[lab])
        elif kind == 'S': items.append('sig %d %d' % (lab[1], picks[lab[1]]))
        elif kind == 'T': items.append('filler %d' % lock.D[lab[1]])
        elif kind == 'open': items.append(opened[lab[1]] % subs[lab[1] - 1][lab[2]])
        elif kind == 'cosig': items.append('filler 72')
        else: items.append('filler 33')
    coms = ['sha1 Hc (sig %d %d)' % (i, j) for i in range(4) for j in range(Ns[i])]
    coms += ['hash160 Hc (sha256 Hc (xs %d))' % e for e in range(1, K + 1)]
    lean = ('toString (accB (legacyLock %s (filler 33) (fun e => ofHex ((%s : List String).getD e '
            '"")) (fun e => at! %s e)) %s)'
            % (legacy_lean(bits), hexes(lock.J), lean_list(coms), lean_list(items[::-1])))
    return 'true', lean


def parse(b):
    """The operations of a script: (start, data, None) for a push, (start, None, opcode)
    otherwise."""
    ops, i = [], 0
    while i < len(b):
        o, start = b[i], i
        i += 1
        if o in (0x4c, 0x4d):
            n = b[i] if o == 0x4c else b[i] | b[i + 1] << 8
            i += 1 if o == 0x4c else 2
        else:
            n = o if 1 <= o <= 75 else None
        if n is None: ops.append((start, None, o))
        else: ops.append((start, b[i:i + n], None)); i += n
    return ops


def segwit_mainnet(spend):
    """The witness script of a PQSB-segwit spend: C_n first, C_1 on top, the ordinary key last."""
    ws = bytes.fromhex(spend['script'])
    n, limits, k = spend['n'], tuple(spend['limits']), spend['pins']
    pushes = [d for _, d, _ in parse(ws) if d is not None]
    coms, pub = pushes[:n][::-1], pushes[-1]
    py = p2wsh_pins.script_of(coms, pub, limits, k) if k else p2wsh.script_of(coms, pub, limits)
    if py != ws: sys.exit('the Python builder does not give the script of ' + spend['txid'])
    return ws.hex(), segwit_lean(coms, pub, limits, k)


def legacy_mainnet(spend):
    """The bare scriptPubKey of a PQSB-legacy spend: legacyPrefix (20 operations, the N0
    commitments of vector 0, the 9 of the selection), then vectors 3, 2, 1, the floor 0x42, and
    the dummy signature and commitment of each list entry, the last first."""
    spk = bytes.fromhex(spend['script'])
    bits = spend['level']
    D, t, K, Ns = legacy_four.LEVELS[bits]
    ops = parse(spk)
    pre = 20 + Ns[0] + 9
    pub = ops[3][1]
    v0 = [d for _, d, _ in ops[20:20 + Ns[0]]][::-1]
    rest = [d for _, d, _ in ops[pre:] if d is not None]
    m = Ns[1] + Ns[2] + Ns[3]
    sc, pairs = rest[:m], rest[m + 1:m + 1 + 2 * K]
    v3, v2, v1 = sc[:Ns[3]][::-1], sc[Ns[3]:Ns[3] + Ns[2]][::-1], sc[Ns[3] + Ns[2]:][::-1]
    J, coms = pairs[0::2][::-1], pairs[1::2][::-1]
    lock = legacy_four.Lock.__new__(legacy_four.Lock)
    lock.D, lock.t, lock.Ns, lock.K = tuple(D), tuple(t), tuple(Ns), K
    lock.scoms, lock.coms, lock.J, lock.pub = [v0, v1, v2, v3], coms, J, pub
    t1, t2 = t[0], t[1]
    first = ([0, 0, 0, 0], [list(range(1, t1 + 1)), list(range(t1 + 1, t1 + t2 + 1)),
                            list(range(t1 + t2 + 1, sum(t) + 1))])
    if lock._layout(first)[0] != spk:
        sys.exit('the Python builder does not give the script of ' + spend['txid'])
    allcoms = v0 + v1 + v2 + v3 + coms
    return [(spk[:ops[pre][0]].hex(), legacy_lean_lock(bits, pub, J, allcoms, prefix=True)),
            (spk.hex(), legacy_lean_lock(bits, pub, J, allcoms))]


def main():
    cases = []
    for bits, (limits, n, k) in sorted(p2wsh_pins.LEVELS.items()) + sorted(DEPLOYED.items()):
        build = lambda coms, pub: p2wsh_pins.script_of(coms, pub, limits, k)
        kind = 'p2wsh_pins level' if bits in p2wsh_pins.LEVELS else 'deployed layout'
        name = '%s %d (n=%d, h=%d, pins=%d)' % (kind, bits, n, len(limits), k)
        cases.append((name + ' bytes',) + segwit_bytes(limits, n, k, build))
        cases.append((name + ' honest run',) + segwit_honest(limits, n, k))
    build = lambda coms, pub: p2wsh.script_of(coms, pub, p2wsh.LIMITS)
    name = 'p2wsh.script_of, no pins (n=90, h=10)'
    cases.append((name + ' bytes',) + segwit_bytes(p2wsh.LIMITS, p2wsh.ENTRIES, 0, build))
    cases.append((name + ' honest run',) + segwit_honest(p2wsh.LIMITS, p2wsh.ENTRIES, 0))
    for bits, (limits, n, sched, joins, _) in sorted(p2wsh_tags.LEVELS.items()):
        layout = TAG_LAYOUTS[sched, joins]
        name = 'p2wsh_tags level %d (n=%d, h=%d, %s %s)' % (bits, n, len(limits), sched, joins)
        cases.append((name + ' bytes',) + tags_bytes(limits, n, sched, joins, layout))
        for label, want, lean in tags_runs(limits, n, sched, joins, layout):
            cases.append((name + ' ' + label, want, lean))
    for bits in sorted(legacy_four.LEVELS):
        lock = legacy_four.Lock.level(bits)
        cases.append(('legacy_four level %d bytes' % bits,) + legacy_bytes(bits, lock))
        cases.append(('legacy_four level %d honest run' % bits,) + legacy_honest(bits, lock))
    for spend in json.loads(DATA.read_text())['spends']:
        name = 'mainnet %s %s' % (spend['txid'][:8], spend['layout'])
        if spend['kind'] == 'segwit':
            cases.append((name + ' bytes',) + segwit_mainnet(spend))
        else:
            prefix, whole = legacy_mainnet(spend)
            cases.append((name + ' prefix',) + prefix)
            cases.append((name + ' bytes',) + whole)
    src = PRELUDE + ''.join('  IO.println (%s)\n' % lean for _, _, lean in cases)
    cmd = ('export PATH=$HOME/.elan/bin:$PATH && cd ~/pqsb-build/introspection-lean && '
           'mkdir -p .script_bytes && cat > %s && '
           'flock /tmp/pqsb-lean.2.lock lake env lean --run %s' % (GEN, GEN))
    out = subprocess.run(['wsl', '-d', 'Ubuntu-24.04', '-e', 'bash', '-lc', cmd],
                         input=src, capture_output=True, text=True, encoding='utf-8')
    lines = out.stdout.split()
    if out.returncode or len(lines) != len(cases):
        sys.exit('Lean failed:\n' + out.stdout[-3000:] + out.stderr[-3000:])
    bad = 0
    for (name, want, _), got in zip(cases, lines):
        ok = got == want
        bad += not ok
        print('%-72s %s' % (name, 'ok' if ok else 'FAILED: ' + got[:60]))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
