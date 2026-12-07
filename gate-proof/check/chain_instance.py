#!/usr/bin/env python3
"""
chain_instance.py: a gate lock without banks, from its bytes, as a Lean file that the kernel checks.

gate-proof/lean/GateProof/ChainScript.lean proves, for every lock without banks (CPoolLock) and every byte string that
the parser of XParse.lean reads as its script, that every witness the bytes accept is as cpoollock_sound says
(cpool_bytes_sound, cpool_bytes_chain). This script reads a lock's description from its bytes alone (the pushes of 20
bytes in front, the number of OP_MIN, the length behind each OP_SIZE, where the separators stand, the last push) and
writes a Lean file with:

  lock       the CPoolLock of that description
  script     the bytes
  bytes_eq   lock.bytes = script                          by decide +kernel
  parse_eq   parse script = some lock.prog.norm           by decide +kernel
  valid, long, chain, shape                               by decide +kernel
  sound      cpool_bytes_chain for these bytes            for every witness, under the contracts named there

The kernel evaluates the model's script and the parser on the bytes. No axiom is added: decide +kernel checks the
proof in Lean's kernel, not by compiled code.

By default the lock is "chain ten" of gate_pool_lock.py at its target (10 gates, 4 at 58 and 6 at 59 bytes, 88
openings, the clamp at the last pick), built from the public test label 'chain lock check'. Its secrets follow from
that label: it is a test lock, never to be funded. For a lock of your own, pass its script:

    python3 chain_instance.py                                   # writes ../lean/GateProof/ChainTen.lean
    python3 chain_instance.py --check                           # the committed file is what the builder gives now
    python3 chain_instance.py --script HEX --name MyLock --out FILE.lean

The lock without a clamp of qsb2/p2wsh.py (branch pqai-btc-main, read from a worktree named by QSB2_TREE; see
p2wsh_levels.py) has its indexes next to its gates' items and no OP_MIN. Its bytes are read the same way into an
NPoolLock of NoClamp.lean, whose `sound` is npool_bytes_chain, under contracts 4 and 5. --script takes such bytes too.
--noclamp writes, or with --check compares, ChainNoClamp64.lean to ChainNoClamp92.lean: the eight levels of
p2wsh.LEVELS at their lengths, built from the public test label of p2wsh_levels.py.

    QSB2_TREE=../qsb2-tree python3 chain_instance.py --noclamp           # writes the eight files
    QSB2_TREE=../qsb2-tree python3 chain_instance.py --noclamp --check   # they are what the builder gives now

The lock with pins of qsb2/p2wsh_pins.py (branch pqai-btc-pins, read from a worktree named by QSB2_PINS_TREE; see
p2wsh_pins_levels.py) has OP_ADD and OP_RIPEMD160 in its picks. Its bytes are read into a PinLock of Pins.lean, whose
`sound` is pin_bytes_chain, under contracts 4 and 5. --pins writes, or with --check compares, PinLevel<level>.lean for
the levels of p2wsh_pins_levels.LEVELS: the eight of p2wsh_pins.LEVELS and the paper's third SegWit profile (91).

    QSB2_PINS_TREE=../qsb2-pins-tree python3 chain_instance.py --pins [--check]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(HERE, '..', '..', 'multisig', 'research', 'scripts')
OUT = os.path.join(HERE, '..', 'lean', 'GateProof', 'ChainTen.lean')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.join(SCRIPTS, '..', '..'))
sys.path.insert(0, HERE)

OP_MIN, OP_SIZE, OP_CODESEPARATOR = 0xa3, 0x82, 0xab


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
    """(pool, few clamps, gates as (separator in front, length), key), read from the bytes alone."""
    t = tokens(script)
    pool = []
    for o, d in t:
        if o != 20: break
        pool.append(d)
    caps = [t[j + 1][1][0] for j in range(len(t)) if t[j][0] == OP_SIZE]
    mins = sum(1 for o, _ in t if o == OP_MIN)
    seps = sum(1 for o, _ in t if o == OP_CODESEPARATOR)
    g = len(caps)
    if mins not in (1, g): raise ValueError(f'{mins} clamps for {g} gates: not a lock of this form')
    if seps == g: firsts = [False] * g                          # the chain: one separator in each gate
    elif seps == 2 * g - 1: firsts = [False] + [True] * (g - 1)  # a separator between gates too
    else: raise ValueError(f'{seps} separators for {g} gates: not a lock of this form')
    key = [d for o, d in t if d is not None][-1]
    return pool, mins == 1 and g > 1, list(zip(firsts, caps)), key


def lean_file(name, script, origin):
    if any(o == 0xa6 for o, _ in tokens(script)): return lean_file_pins(name, script, origin)
    if not any(o == OP_MIN for o, _ in tokens(script)): return lean_file_noclamp(name, script, origin)
    pool, few, gates, key = describe(script)
    chain = not any(f for f, _ in gates)
    pool_src = ',\n    '.join(f'h "{c.hex()}"' for c in pool)
    gates_src = ', '.join(f'⟨{"true" if f else "false"}, {cap}⟩' for f, cap in gates)
    sound = f'''
/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contract 4, and the first three contracts as every statement about a script: an index for each
gate, the gates' items and a last item; the openings' hashes with some rest are a rearrangement of
the {len(pool)} commitments, so no index named an item under the pool; every gate's four checks hold
and `T` has exactly the gate's length; the last item verifies under the key; the {len(gates) + 1} script
codes are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {{n : ℕ}} [Fact n.Prime] {{Ty : Type}} (E : Env n Ty) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (w : List Bytes) (hacc : BytesAccept E script w) :
    ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧
      idx.length = lock.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  cpool_bytes_chain E hnumb hlong lock script parse_eq valid long chain w hacc
''' if chain else f'''
/-- **Every witness that these bytes accept,** as `cpool_bytes_sound` says. -/
theorem sound {{n : ℕ}} [Fact n.Prime] {{Ty : Type}} (E : Env n Ty) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (w : List Bytes) (hacc : BytesAccept E script w) :
    ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧
      idx.length = lock.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh :=
  (cpool_bytes_sound E hnumb hlong lock script parse_eq valid long w hacc).2
'''
    chain_thm = 'theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel\n' if chain else ''
    return f'''/-
{name}: a gate lock without banks, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

{origin}

{len(script):,} bytes, {len(gates)} gates that ask {[c for _, c in gates]} bytes, {len(pool)} commitments,
{"the clamp at the last pick only" if few else "every clamp"}{", no separator between gates (the chain)" if chain else ""}.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `cpool_bytes_chain` or
`cpool_bytes_sound` of `ChainScript.lean` for them.
-/
import GateProof.ChainScript

namespace Gate

namespace {name}

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : CPoolLock where
  pool := [
    {pool_src}]
  fewClamps := {"true" if few else "false"}
  gates := [{gates_src}]
  fresh := h "{key.hex()}"

/-- The bytes of the script. -/
def script : Bytes := h "{script.hex()}"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : parse script = some lock.prog.norm := by decide +kernel

theorem valid : lock.Valid := by unfold CPoolLock.Valid; decide +kernel

/-- Every commitment has more than four bytes, so contract 4 makes it no number. -/
theorem long : ∀ c ∈ lock.pool, 4 < c.length := by decide +kernel

{chain_thm}
theorem shape : lock.fewClamps = {"true" if few else "false"} ∧ lock.gates.length = {len(gates)} ∧ lock.pool.length = {len(pool)} := by
  decide +kernel
{sound}
end {name}

end Gate
'''


def lean_file_pins(name, script, origin):
    """The file for a lock of p2wsh_pins.py: a PinLock of Pins.lean."""
    from p2wsh_pins_levels import describe as describe_p
    pool, k, caps, key = describe_p(script)
    pool_src = ',\n    '.join(f'h "{c.hex()}"' for c in pool)
    gates_src = ', '.join(f'⟨false, {cap}⟩' for cap in caps)
    return f'''/-
{name}: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

{origin}

{len(script):,} bytes, {len(caps)} gates that ask {caps} bytes, {len(pool)} commitments, pins at the first {k}
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace {name}

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : PinLock where
  pool := [
    {pool_src}]
  k := {k}
  gates := [{gates_src}]
  fresh := h "{key.hex()}"

/-- The bytes of the script. -/
def script : Bytes := h "{script.hex()}"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : pparse script = some (lock.prefixOps.map POp.norm, lock.rest.norm) := by
  decide +kernel

theorem valid : lock.Valid := by unfold PinLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.k = {k} ∧ lock.gates.length = {len(caps)} ∧ lock.pool.length = {len(pool)} := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, every function `rip` for `OP_RIPEMD160`, and the first three contracts as
every statement about a script: for each position an index, the gate's items and, at the first {k},
a tag, and a last item; the indexes run `pinRun` on the {len(pool)} commitments in the order of the
stack, each position taking the hash of its opening and each pinned one the `rip` of its tag; these
{len(caps) + k} entries with some rest are a rearrangement of the pool; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the {len(caps) + 1} script codes
are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {{n : ℕ}} [Fact n.Prime] {{Ty : Type}} (E : Env n Ty) (rip : Bytes → Bytes)
    (hnumb : NumberBytes E) (hlong : LongNumberContract E) (hkey : KeyLengthContract E)
    (w : List Bytes) (hacc : PinBytesAccept E rip script w) :
    ∃ idx tags ds rs last left sepEnd, w = pflat lock.k 0 idx tags rs ++ [last] ∧
      idx.length = lock.gates.length ∧ tags.length = lock.k ∧
      List.Forall₂ (fun x d => E.numOf x = some d) idx ds ∧
      pinRun lock.k 0 lock.pool.reverse ds =
        some (rs.map fun r => E.hash160 r.H, tags.map rip, left) ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  pin_bytes_chain E rip hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end {name}

end Gate
'''


def pins_files():
    """(path, source) of PinLevel<level>.lean for the levels of p2wsh_pins.py, and for the paper's third SegWit profile."""
    import p2wsh_pins_levels as P
    P.builder()
    out = []
    for bits in P.LEVELS:
        lock = P.level_lock(bits)
        name = f'PinLevel{bits}'
        commit = P.LEVEL_COMMIT.get(bits, P.BUILDER_COMMIT)[:7]
        if bits in P.EXTRA:
            limits, n, k = P.EXTRA[bits]
            what = (f"{P.EXTRA_WHAT[bits]}, `PinLock.generate({limits}, {n}, {k})` of\n"
                    f'`qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit {commit}; it is not in `LEVELS`. Built by\n')
        else:
            what = f'Level {bits} of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit {commit}, built by\n'
        origin = (what + f'`script_of(coms, pub, limits, k)` from the public test label {P.LABEL!r}. Its\n'
                  'secrets follow from that label: a test lock, never to be funded.')
        out.append((os.path.join(HERE, '..', 'lean', 'GateProof', name + '.lean'), lean_file_pins(name, lock.script, origin)))
    return out


def lean_file_noclamp(name, script, origin):
    """The file for a lock of p2wsh.py without a clamp: an NPoolLock of NoClamp.lean."""
    from p2wsh_levels import describe as describe_n
    pool, caps, key = describe_n(script)
    pool_src = ',\n    '.join(f'h "{c.hex()}"' for c in pool)
    gates_src = ', '.join(f'⟨false, {cap}⟩' for cap in caps)
    return f'''/-
{name}: the P2WSH lock without a clamp, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

{origin}

{len(script):,} bytes, {len(caps)} gates that ask {caps} bytes, {len(pool)} commitments, no clamp, each index next to
its gate's items, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `npool_bytes_chain` of
`NoClamp.lean` for them.
-/
import GateProof.NoClamp

namespace Gate

namespace {name}

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : NPoolLock where
  pool := [
    {pool_src}]
  gates := [{gates_src}]
  fresh := h "{key.hex()}"

/-- The bytes of the script. -/
def script : Bytes := h "{script.hex()}"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : parse script = some lock.prog.norm := by decide +kernel

theorem valid : lock.Valid := by unfold NPoolLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = {len(caps)} ∧ lock.pool.length = {len(pool)} := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, and the first three contracts as every statement about a script: the gates'
items with an index in front of each, and a last item; the openings' hashes with some rest are a
rearrangement of the {len(pool)} commitments, so no pick took an item from under the pool; every gate's
four checks hold and `T` has exactly the gate's length; the last item verifies under the key; the
{len(caps) + 1} script codes are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {{n : ℕ}} [Fact n.Prime] {{Ty : Type}} (E : Env n Ty) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (hkey : KeyLengthContract E) (w : List Bytes)
    (hacc : BytesAccept E script w) :
    ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧
      idx.length = lock.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  npool_bytes_chain E hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end {name}

end Gate
'''


def noclamp_files():
    """(path, source) of ChainNoClamp<level>.lean for the eight levels of p2wsh.py."""
    import p2wsh_levels
    p2wsh_levels.builder()
    out = []
    for bits in p2wsh_levels.LEVELS:
        lock = p2wsh_levels.level_lock(bits)
        name = f'ChainNoClamp{bits}'
        origin = (f'Level {bits} of `qsb2/p2wsh.py`, branch `pqai-btc-main` at commit {p2wsh_levels.BUILDER_COMMIT[:7]}, built by\n'
                  f'`script_of(coms, pub, limits, clamp=False)` from the public test label {p2wsh_levels.LABEL!r}. Its\n'
                  'secrets follow from that label: a test lock, never to be funded.')
        out.append((os.path.join(HERE, '..', 'lean', 'GateProof', name + '.lean'), lean_file(name, lock.script, origin)))
    return out


def default_script():
    import gate_pool_lock
    lock = gate_pool_lock.build_pool('chain ten', gate_pool_lock.caps_for('chain ten', 'target'), label='chain lock check')
    return lock.script, ('"chain ten" of `multisig/research/scripts/gate_pool_lock.py` at its target, built from the public\n'
                         "test label 'chain lock check'. Its secrets follow from that label: a test lock, never to be funded.")


def main():
    args = sys.argv[1:]
    def opt(k, default=None):
        return args[args.index(k) + 1] if k in args else default
    if '--script' in args:
        script, origin = bytes.fromhex(opt('--script')), 'A script given to the generator as hex.'
        name, out = opt('--name', 'GivenLock'), opt('--out')
        if not out: sys.exit('--out FILE.lean is needed with --script')
    elif '--noclamp' in args or '--pins' in args:
        files = noclamp_files() if '--noclamp' in args else pins_files()
        if '--check' in args:
            bad = [p for p, src in files if not (os.path.exists(p) and open(p).read() == src)]
            for p, _ in files: print(f"{os.path.relpath(p)} is what the builder gives now: {'NO' if p in bad else 'yes'}")
            if bad: print('   to write them again: python3 gate-proof/check/chain_instance.py --noclamp or --pins, then lake build')
            print('FAILED' if bad else 'all checks passed')
            sys.exit(1 if bad else 0)
        for p, src in files:
            open(p, 'w').write(src)
            print(f'wrote {os.path.relpath(p)}')
        return
    else:
        (script, origin), name, out = default_script(), 'ChainTen', OUT
    src = lean_file(name, script, origin)
    if '--check' in args:
        same = os.path.exists(out) and open(out).read() == src
        print(f"{os.path.relpath(out)} is what the builder gives now: {'yes' if same else 'NO'}")
        if not same: print('   to write it again: python3 gate-proof/check/chain_instance.py, then lake build')
        print('all checks passed' if same else 'FAILED')
        sys.exit(0 if same else 1)
    open(out, 'w').write(src)
    print(f'wrote {os.path.relpath(out)}: {len(script):,} bytes')


if __name__ == '__main__':
    main()
