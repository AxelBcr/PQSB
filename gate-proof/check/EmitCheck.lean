/-
EmitCheck.lean: prints, for locks read from a file, what the Lean definitions of
`GateProof/Emit.lean` give: the bytes of the script (`scriptBytes`), where the script code starts
after each separator (the positions that `runGates` uses, and `lastPos`), and the opcodes that the
model runs for each gate and for the end of the script.

`banked_model_check.py` writes the file from locks that `gate_lock.py` built, runs this, and
compares. Run from `gate-proof/lean`:

    lake env lean --run ../check/EmitCheck.lean <file>

The file is a list of words. `gate <m> <cap> <bank>` adds a gate, where a bank is `L <count>`
followed by that many hashes in hex, or `N <bank> <bank>`, the first for a true item. `pad none`,
`pad nop` or `pad push <hex>` sets the padding. `fresh <hex>` gives the last key and ends a lock.
-/
import GateProof.Emit

open Gate

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else 0

def ofHex (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: rest => UInt8.ofNat (hexDigit a * 16 + hexDigit b) :: go rest
    | _ => []
  go s.toList

def hexChar (k : Nat) : Char := Char.ofNat (if k < 10 then 48 + k else 87 + k)

def toHex (b : Bytes) : String :=
  String.mk (b.flatMap fun x => [hexChar (x.toNat / 16), hexChar (x.toNat % 16)])

partial def parseBank : List String → Option (Bank × List String)
  | "L" :: c :: rest =>
    let k := c.toNat!
    some (Bank.leaf ((rest.take k).map ofHex), rest.drop k)
  | "N" :: rest => do
    let (hi, r1) ← parseBank rest
    let (lo, r2) ← parseBank r1
    some (Bank.node hi lo, r2)
  | _ => none

def opWord : Op → String
  | .push b => "push:" ++ toHex b
  | .num k => "num:" ++ toString k
  | .dup => "dup" | .drop => "drop" | .twoDrop => "2drop" | .over => "over" | .nop => "nop"
  | .pick => "pick" | .roll => "roll" | .min => "min"
  | .size => "size" | .lessThanOrEqual => "lessthanorequal" | .verify => "verify"
  | .hash160 => "hash160" | .equalVerify => "equalverify"
  | .checkSigVerify => "checksigverify" | .checkSig => "checksig"
  | .codeSeparator p => "codeseparator:" ++ toString p

def opsLine (l : List Op) : String := " ".intercalate (l.map opWord)

/-- The positions that `runGates` gives a gate that starts at byte `off`, for every gate. -/
def positions : Nat → List BGate → List (Nat × Nat)
  | _, [] => []
  | off, g :: gs => (off + 1, g.posMid off) :: positions (off + g.bytes.length) gs

def report (gs : List BGate) (pad : Pad) (fresh : Bytes) : IO Unit := do
  IO.println s!"script {toHex (scriptBytes gs pad fresh)}"
  for (p, g) in (positions 0 gs).zip gs do
    IO.println s!"gate {p.1} {p.2} {opsLine g.ops1}"
  IO.println s!"second {opsLine checksTightY}"
  IO.println s!"last {lastPos 0 gs 0} {opsLine (tailOps pad fresh)}"
  IO.println "end"

partial def go (gs : List BGate) (pad : Pad) : List String → IO Unit
  | "gate" :: m :: cap :: rest =>
    match parseBank rest with
    | some (b, rest') => go (gs ++ [⟨b, m.toNat!, cap.toNat!⟩]) pad rest'
    | none => throw (IO.userError "a bank does not parse")
  | "pad" :: "none" :: rest => go gs Pad.none rest
  | "pad" :: "nop" :: rest => go gs Pad.nop rest
  | "pad" :: "push" :: h :: rest => go gs (Pad.pushDrop (ofHex h)) rest
  | "fresh" :: h :: rest => do
    report gs pad (ofHex h)
    go [] Pad.none rest
  | [] => pure ()
  | w :: _ => throw (IO.userError s!"unexpected word {w}")

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile args.head!
  go [] Pad.none ((text.split Char.isWhitespace).filter (· ≠ ""))
