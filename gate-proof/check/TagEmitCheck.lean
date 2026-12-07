/-
TagEmitCheck.lean: prints, for lines read from a file, what the Lean definitions of
`GateProof/TagFirst.lean` give for the candidate with tags over groups. `tagfirst_check.py` writes
the file, runs this, and compares. Run from `gate-proof/lean`:

    lake env lean --run ../check/TagEmitCheck.lean <file>

Two kinds of line. Events are written `g <g> <kind> <m> <q> ...` for a group's tag check with its
`m` copies' positions, `l <g> <j> <p>` for a lookup with a copy, `f <p>` for a lookup with an index
of its own.

    tlock <N> <N commitments, in the order of the pushes> <groups> <E> <events> <h> <lengths> <key> <bytes>
        prints `script <hex>` (TLock.bytes), `ok 1` or `ok 0` (TLock.ok and TLock.cover), and
        `parsed same` when tparse reads the given bytes as the model's script
    tarr <N> <N entries, top first> <groups> <h> <E> <events> <h entries of openings> <G entries of tags>
        prints `arrangements <count>` (tarrangements)
-/
import GateProof.TagFirstCases

open Gate

def hexDigit (c : Char) : Nat := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

def ofHex (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: rest => UInt8.ofNat (hexDigit a * 16 + hexDigit b) :: go rest
    | _ => []
  go s.toList

def hexChar (k : Nat) : Char := Char.ofNat (if k < 10 then 48 + k else 87 + k)

def toHex (b : Bytes) : String :=
  String.mk (b.flatMap fun x => [hexChar (x.toNat / 16), hexChar (x.toNat % 16)])

/-- `e` events from the words. -/
def readEvs : Nat → List String → Option (List REv × List String)
  | 0, ws => some ([], ws)
  | e + 1, "g" :: g :: k :: m :: rest => do
    let qs := (rest.take m.toNat!).map String.toNat!
    let (es, r) ← readEvs e (rest.drop m.toNat!)
    some (.grp g.toNat! k.toNat! qs :: es, r)
  | e + 1, "l" :: g :: j :: p :: rest => do
    let (es, r) ← readEvs e rest
    some (.look g.toNat! j.toNat! p.toNat! :: es, r)
  | e + 1, "f" :: p :: rest => do
    let (es, r) ← readEvs e rest
    some (.free p.toNat! :: es, r)
  | _, _ => none

def tlockLine (ws : List String) : IO Unit :=
  match ws with
  | np :: rest =>
    let pool := (rest.take np.toNat!).map ofHex
    match rest.drop np.toNat! with
    | ng :: ne :: rest2 =>
      match readEvs ne.toNat! rest2 with
      | some (evs, h :: rest3) =>
        let caps := (rest3.take h.toNat!).map String.toNat!
        match rest3.drop h.toNat! with
        | fresh :: tl => do
          let L : TLock := ⟨pool, ng.toNat!, evs, caps.map fun c => ⟨false, c⟩, ofHex fresh⟩
          IO.println s!"script {toHex L.bytes}"
          IO.println s!"ok {if L.ok && L.cover then 1 else 0}"
          match tl.head? with
          | some b =>
            match tparse (ofHex b) with
            | some (pre', P) =>
              IO.println (if pre' = L.prefixOps.map IOp.norm ∧ P = L.rest.norm then "parsed same"
                else "parsed other")
            | none => IO.println "parsed none"
          | none => pure ()
          IO.println "end"
        | [] => throw (IO.userError "no key")
      | _ => throw (IO.userError "bad events")
    | _ => throw (IO.userError "no groups")
  | [] => throw (IO.userError "no pool")

def tarrLine (ws : List String) : IO Unit :=
  match ws with
  | np :: rest =>
    let pool := (rest.take np.toNat!).map ofHex
    match rest.drop np.toNat! with
    | ng :: h :: ne :: rest2 =>
      match readEvs ne.toNat! rest2 with
      | some (evs, rest3) => do
        let GE := (rest3.take h.toNat!).map ofHex
        let TE := ((rest3.drop h.toNat!).take ng.toNat!).map ofHex
        let G0 : TGen := ⟨0, pool.length, below0 ng.toNat! h.toNat!⟩
        IO.println s!"arrangements {tarrangements G0 pool evs GE TE}"
        IO.println "end"
      | none => throw (IO.userError "bad events")
    | _ => throw (IO.userError "no groups")
  | [] => throw (IO.userError "no pool")

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile args.head!
  for line in text.splitOn "\n" do
    let ws := (line.split Char.isWhitespace).filter (· ≠ "")
    match ws with
    | "tlock" :: rest => tlockLine rest
    | "tarr" :: rest => tarrLine rest
    | _ => pure ()
