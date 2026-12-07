#!/usr/bin/env python3
"""
tagfirst_instance.py: writes, or with --check compares, TagLevel8.lean and TagLevel9.lean, the two layouts of the
candidate with tags over groups (research/tagfirst/ on the branch pqai-btc-tagfirst, read from a worktree named by
QSB2_TAGFIRST_TREE; see tagfirst_levels.py) as bytes that Lean's kernel checks.

Each file gives the lock as a TLock of TagFirst.lean, read from the builder: its pool in the order of the pushes, its
groups, its events as ilock.events resolves the schedule, its lengths and its key; and the bytes that
ilock.script_of builds. bytes_eq and parse_eq are checked by the kernel (decide +kernel), so the bytes are the model's
script. `sound` is tag_bytes_chain for them.

    QSB2_TAGFIRST_TREE=../qsb2-tagfirst-tree python3 tagfirst_instance.py [--check]
    python3 tagfirst_instance.py --levels [--check]     # TagFirstLevel*.lean, one for each lock of levels.json
    python3 tagfirst_instance.py --near [--check]       # TagFirstNear*.lean, one for each new lock of near.json
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tagfirst_levels as T  # noqa: E402


def lean_file(name, lock, origin):
    evs, ng, h = T.resolve(lock.sched, lock.sizes)
    pool = list(reversed(lock.coms))
    pool_src = ',\n    '.join(f'h "{c.hex()}"' for c in pool)
    gates_src = ', '.join(f'⟨false, {c}⟩' for c in lock.D)
    script = lock.script
    return f'''/-
{name}: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

{origin}

{len(script):,} bytes, schedule `{lock.sched}` with joins `{lock.sizes}`, {h} positions that ask {list(lock.D)} bytes,
{len(pool)} commitments, {ng} groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace {name}

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the builder. -/
def lock : TLock where
  pool := [
    {pool_src}]
  ngroups := {ng}
  evs := {T.lean_evs(evs)}
  gates := [{gates_src}]
  fresh := h "{lock.pub.hex()}"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "{script.hex()}"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : tparse script = some (lock.prefixOps.map IOp.norm, lock.rest.norm) := by
  decide +kernel

/-- What `tlock_sound` asks of the schedule. -/
theorem ok : lock.ok = true := by decide +kernel

/-- Every position is looked up once and every group checked once, as `tag_party` asks. -/
theorem cover : lock.cover = true := by decide +kernel

theorem nodup : lock.pool.Nodup := by decide +kernel

theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = {h} ∧ lock.pool.length = {len(pool)} ∧ lock.ngroups = {ng} ∧
    lock.evs.length = {len(evs)} := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion and
contracts 5, 7 and 8, and every function `rip` for `OP_RIPEMD160`: the witness by name and one last
item; the walk of `ilock.run` takes every event, each position's opening and each group's tag giving
a different entry of the {len(pool)} commitments; every join holds; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the {h + 1} script codes are
pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {{n : ℕ}} [Fact n.Prime] {{Ty : Type}} (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes)
    (hnumb : NumberBytes E) (hA : IntContract E A) (hD : DigestLengthContract E rip)
    (hkey : KeyLengthContract E) (w : List Bytes) (hacc : TagBytesAccept E A rip script w) :
    ∃ (v : TLabel → Bytes) (last : Bytes) (S : TW) (rs : List PRead) (sepEnd : ℕ),
      w = (below0 lock.ngroups lock.gates.length).reverse.map v ++ [last] ∧
      twalkRun (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) lock.G0
        ⟨lock.pool.reverse, fun _ => 0, [], []⟩ lock.evs = some S ∧
      twalkJoins S = true ∧
      flat rs = (belowEnd lock.gates.length).reverse.map v ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  tag_bytes_chain E A rip hnumb hA hD hkey lock script parse_eq ok len20 nodup chain w hacc

end {name}

end Gate
'''


def files():
    _, note = T.modules()
    out = []
    if '--levels' in sys.argv:
        for names, row in T.level_rows():
            lock = T.level_lock(row)
            name = 'TagFirstLevel' + names[0]
            also = f" It is also the row of target{'s' if len(names) > 2 else ''} {', '.join(names[1:])}." if names[1:] else ''
            origin = (f"The row of target {names[0]} of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of\n"
                      f"veilgets/test-pqsb-stuff, with the published spend leaving at most {row['cap']} arrangement"
                      f"{'s' if row['cap'] > 1 else ''}.{also}\nBuilt by `ilock.script_of` through `irun.ILock` "
                      f"({note}) from the public test label {T.LABEL!r}.\nIts secrets follow from that label: a test lock, never to be funded.")
            path = os.path.join(HERE, '..', 'lean', 'GateProof', f'{name}.lean')
            out.append((path, lean_file(name, lock, origin)))
        return out
    if '--near' in sys.argv:
        for tname, row in T.near_rows():
            lock = T.level_lock(row)
            name = f"TagFirstNear{row['shipped']}"
            origin = (f"The row {tname} of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of\n"
                      f"veilgets/test-pqsb-stuff (the lock nearest the shipped level {row['shipped']}), with the published "
                      f"spend leaving at most {row['cap']} arrangement{'s' if row['cap'] > 1 else ''}.\nBuilt by "
                      f"`ilock.script_of` through `irun.ILock` ({note}) from the public test label {T.LABEL!r}.\n"
                      f"Its secrets follow from that label: a test lock, never to be funded.")
            path = os.path.join(HERE, '..', 'lean', 'GateProof', f'{name}.lean')
            out.append((path, lean_file(name, lock, origin)))
        return out
    for name, (sched, sizes, n, limits, cutoff) in T.LAYOUTS.items():
        lock = T.layout_lock(name)
        origin = (f'The layout of {len(limits)} positions of `research/tagfirst/README.md`, branch `pqai-btc-tagfirst` at commit\n'
                  f'{T.BUILDER_COMMIT[:7]}, built by `ilock.script_of` through `irun.ILock` from the public test label '
                  f'{T.LABEL!r}.\nIts secrets follow from that label: a test lock, never to be funded.')
        path = os.path.join(HERE, '..', 'lean', 'GateProof', f'TagLevel{name}.lean')
        out.append((path, lean_file(f'TagLevel{name}', lock, origin)))
    return out


def main():
    fs = files()
    if '--check' in sys.argv:
        bad = [p for p, src in fs if not (os.path.exists(p) and open(p, encoding='utf-8').read() == src)]
        for p, _ in fs: print(f"{os.path.relpath(p)} is what the builder gives now: {'NO' if p in bad else 'yes'}")
        print('FAILED' if bad else 'all checks passed')
        sys.exit(1 if bad else 0)
    for p, src in fs:
        open(p, 'w', encoding='utf-8', newline='\n').write(src)
        print(f'wrote {os.path.relpath(p)}')


if __name__ == '__main__':
    main()
