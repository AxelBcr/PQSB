"""Compare the lock scripts of Introspection/PQSB/ScriptLock.lean with the Python builders.

Bytes. For every level of p2wsh_pins.LEVELS (and the old layout of p2wsh.py without pins) the
script of p2wsh_pins.script_of on random commitments and key, and for every level of
legacy_four.LEVELS the script of a lock that legacy_four.Lock.level generates, are written next
to the bytes that Lean computes from the same public data (segwitLock, legacyLock).

Honest runs. For the same levels, Lean's interpreter (Script.run) runs the Lean script on an
honest stack laid out as the Python signer lays it out (p2wsh.Lock.witness with the picks and
pins of p2wsh_pins.picks; legacy_four.Lock.script_sig with the indices of _layout), under a toy
computable oracle and signature checks that always pass. Every run must accept: the model does
not reject what the builders spend, so the theorems about it are not vacuous.

Lean runs in WSL on the build tree of check.sh, which must hold a built
Introspection.PQSB.ScriptLock (check.sh Introspection/PQSB/ScriptLock.lean --build).

    python Paper/introspection-lean/scripts/script_bytes.py
"""
import os
import pathlib
import random
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'pqai-btc-everything' / 'implementation-app'))
from qsb2 import p2wsh, p2wsh_pins, legacy_four  # noqa: E402

GEN = '.script_bytes/Gen.lean'      # in the WSL build tree, not in the sources

# The toy oracle, the signature checks that always pass, and the honest items, in Lean.
PRELUDE = r'''
import Introspection.PQSB.ScriptLock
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
def at! (l : List Bytes) (e : Nat) : Bytes := l.getD e empty

def main : IO Unit := do
'''


def lean_list(xs):
    return '[' + ', '.join(xs) + ']'


def hexes(bs):
    return lean_list('"%s"' % b.hex() for b in bs)


def segwit_bytes(limits, n, k, build):
    coms = [os.urandom(20) for _ in range(n)]
    pub = b'\x02' + os.urandom(32)
    lean = ('toHex (serialize (segwitLock (n := %d) '
            '(fun j => ofHex ((%s : List String).getD j "")) (ofHex "%s") %s %d))'
            % (n, hexes(coms), pub.hex(), lean_list(map(str, limits)), k))
    return build(coms, pub).hex(), lean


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


def legacy_lean(bits, lock):
    D, t, K, Ns = legacy_four.LEVELS[bits]
    nat4 = lambda xs: '(fun i => (%s : List Nat).getD i 0)' % lean_list(map(str, xs))
    return '({ D := %s, t := %s, N := %s, K := %d } : Legacy)' % (nat4(D), nat4(t), nat4(Ns), K)


def legacy_bytes(bits, lock):
    allcoms = [c for v in lock.scoms for c in v] + lock.coms
    lean = ('toHex (serialize (legacyLock %s (ofHex "%s") '
            '(fun e => ofHex ((%s : List String).getD e "")) '
            '(fun e => ofHex ((%s : List String).getD e ""))))'
            % (legacy_lean(bits, lock), lock.pub.hex(), hexes(lock.J), hexes(allcoms)))
    return lock.script.hex(), lean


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
            % (legacy_lean(bits, lock), hexes(lock.J), lean_list(coms), lean_list(items[::-1])))
    return 'true', lean


def main():
    cases = []
    for bits, (limits, n, k) in sorted(p2wsh_pins.LEVELS.items()):
        build = lambda coms, pub: p2wsh_pins.script_of(coms, pub, limits, k)
        name = 'p2wsh_pins level %d (n=%d, h=%d, pins=%d)' % (bits, n, len(limits), k)
        cases.append((name + ' bytes',) + segwit_bytes(limits, n, k, build))
        cases.append((name + ' honest run',) + segwit_honest(limits, n, k))
    build = lambda coms, pub: p2wsh.script_of(coms, pub, p2wsh.LIMITS)
    name = 'p2wsh.script_of, no pins (n=90, h=10)'
    cases.append((name + ' bytes',) + segwit_bytes(p2wsh.LIMITS, p2wsh.ENTRIES, 0, build))
    cases.append((name + ' honest run',) + segwit_honest(p2wsh.LIMITS, p2wsh.ENTRIES, 0))
    for bits in sorted(legacy_four.LEVELS):
        lock = legacy_four.Lock.level(bits)
        cases.append(('legacy_four level %d bytes' % bits,) + legacy_bytes(bits, lock))
        cases.append(('legacy_four level %d honest run' % bits,) + legacy_honest(bits, lock))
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
        print('%-56s %s' % (name, 'ok' if ok else 'FAILED: ' + got[:60]))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
