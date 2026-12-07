/-
XEmitCheck.lean: prints, for locks read from a file, what the Lean definitions of
`GateProof/XLock.lean` give: the bytes of the script, and the script as the model runs it, with
the place that every separator sets.

`xlock_model_check.py` writes the file, runs this, and compares the model's verdict with an
unmodified Bitcoin Core. Run from `gate-proof/lean`:

    lake env lean --run ../check/XEmitCheck.lean <file>

The file is a list of words. A tree is `N <tree> <tree>`, the first for a true item, or a leaf.

    sched <k> <tree>        leaf: L <hash> <limit> ... (k limits)
    schedroll <k> <tree>    the same, in the order of gate_lock.py: limits, hash, <k+1> OP_ROLL
    gate
    lead none | lead sep | lead choice <tree>        leaf: L <0 or 1> <hash>
    bank <m> <tree>                                  leaf: L <hash> ... (m hashes)
    cap fixed <c> | cap alt | cap fixedeq <c> | cap alteq      the last two: an exact length
    cap plain <c>           the length test in front of the two checks, not inside the second
    mid sep | mid choice <0 or 1> <hash> <0 or 1> <hash>
    mid three <f> <hash> <f> <hash> <f> <hash>       the last branch is the one with OP_DROP
    mid four <f> <hash> <f> <hash> <f> <hash> <f> <hash>
    bytes <hex>             a script from elsewhere, for the parser of XParse.lean
    pad none | pad nop | pad push <hex>
    fresh <hex>             ends a lock

A lock is one line. A line that starts with `poollock` is a lock with one pool of commitments:
see `poolLine`. One that starts with `bpoollock` has its pool in two banks: see `bpoolLine`.
One that starts with `cpoollock` has no banks and says whether only the last pick has its clamp:
see `cpoolLine`. One that starts with `npoollock` is the lock of `qsb2/p2wsh.py` without a clamp
(`NoClamp.lean`): see `npoolLine`. One that starts with `pinlock` is the lock with pins
(`Pins.lean`), and `pinnear` the same with each tag fetched from next to the pool, a variant that
exists only for the test of `check/pins_lock_check.py`: see `pinLine`. One that starts with
`pwalk` asks the walk of claim 3 (`PinsCount.lean`) about orders of a spend's openings: see
`walkLine`. One that starts with `gatesonly` is the gates and the end of a pool lock alone:
see `gatesLine`.
-/
import GateProof.XLock
import GateProof.XParse
import GateProof.PoolLock
import GateProof.PoolBanked
import GateProof.ChainScript
import GateProof.NoClamp
import GateProof.PinsBytes
import GateProof.PinsCount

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

/-- A tree, with a reader for its leaves. -/
partial def parseTree {α : Type} (leaf : List String → Option (α × List String)) :
    List String → Option (Gate.Tree α × List String)
  | "N" :: rest => do
    let (hi, r1) ← parseTree leaf rest
    let (lo, r2) ← parseTree leaf r1
    some (Gate.Tree.node hi lo, r2)
  | "L" :: rest => do
    let (a, r) ← leaf rest
    some (Gate.Tree.leaf a, r)
  | _ => none

def choiceLeaf : List String → Option ((Bool × Bytes) × List String)
  | s :: h :: rest => some ((s == "1", ofHex h), rest)
  | _ => none

def bankLeaf (m : Nat) (l : List String) : Option (List Bytes × List String) :=
  some ((l.take m).map ofHex, l.drop m)

def schedLeaf (k : Nat) : List String → Option ((Bytes × List Nat) × List String)
  | h :: rest => some ((ofHex h, (rest.take k).map String.toNat!), rest.drop k)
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

def xopWord : XOp → String
  | .base o => opWord o
  | .swap => "swap" | .twoRot => "2rot" | .toAlt => "toaltstack" | .fromAlt => "fromaltstack"
  | .depth => "depth"

/-- The script as words, with the offsets that `xrun` uses: a separator carries the place it
sets. -/
def words : Prog → Nat → List String
  | .done, _ => []
  | .op o r, off => xopWord o :: words r (off + o.bytes.length)
  | .sep r, off => s!"sep:{off + 1}" :: words r (off + 1)
  | .ite t e r, off =>
    "if" :: (words t (off + 1) ++ "else" :: (words e (off + 1 + t.bytes.length + 1) ++
      "endif" :: words r (off + 1 + t.bytes.length + 1 + e.bytes.length + 1)))
  | .when t r, off =>
    "if" :: (words t (off + 1) ++ "endif" :: words r (off + 1 + t.bytes.length + 1))

/-- `given`: the bytes of a script from elsewhere. They are parsed, and the script that the
parser returns is compared with the model's. -/
def reportProg (prog : Prog) (given : Option Bytes) : IO Unit := do
  IO.println s!"script {toHex prog.bytes}"
  IO.println s!"words {" ".intercalate (words prog 0)}"
  match given with
  | some b =>
    match parse b with
    | some P => IO.println (if P = prog.norm then "parsed same" else "parsed other")
    | none => IO.println "parsed none"
  | none => pure ()
  IO.println "end"

def report (L : XLock) (given : Option Bytes) : IO Unit := reportProg L.prog given

/-- A lock with one pool of commitments (`PoolLock.lean`), from one line:
`poollock <P> <P hashes, in the order of the script> <g> <0 or 1, length> ... <fresh> [<bytes>]`. -/
def poolLine (ws : List String) : IO Unit :=
  match ws with
  | p :: rest =>
    let pool := (rest.take p.toNat!).map ofHex
    match rest.drop p.toNat! with
    | g :: rest2 =>
      let rec gates : Nat → List String → List PGate
        | 0, _ => []
        | k + 1, f :: c :: tl => ⟨f == "1", c.toNat!⟩ :: gates k tl
        | _, _ => []
      match rest2.drop (2 * g.toNat!) with
      | fresh :: tl =>
        let L : PoolLock := ⟨pool, gates g.toNat! rest2, ofHex fresh⟩
        reportProg L.prog (tl.head?.map ofHex)
      | [] => throw (IO.userError "a pool lock has no fresh key")
    | [] => throw (IO.userError "a pool lock has no gates")
  | [] => throw (IO.userError "a pool lock has no pool")

structure Draft where
  lead : Lead := .none
  bank : Gate.Tree (List Bytes) := .leaf []
  m : Nat := 0
  cap : CapSrc := .alt
  mid : Mid := .sep

def Draft.gate (d : Draft) : XGate := ⟨d.lead, d.bank, d.m, d.cap, d.mid⟩

partial def go (sched : Option (Gate.Tree (Bytes × List Nat) × Nat)) (roll : Bool)
    (given : Option Bytes) (gs : List XGate)
    (cur : Option Draft) (pad : Pad) : List String → IO Unit
  | "sched" :: k :: rest =>
    match parseTree (schedLeaf k.toNat!) rest with
    | some (t, rest') => go (some (t, k.toNat!)) false given gs cur pad rest'
    | none => throw (IO.userError "a schedule does not parse")
  | "schedroll" :: k :: rest =>
    match parseTree (schedLeaf k.toNat!) rest with
    | some (t, rest') => go (some (t, k.toNat!)) true given gs cur pad rest'
    | none => throw (IO.userError "a schedule does not parse")
  | "gate" :: rest =>
    go sched roll given (match cur with | some d => gs ++ [d.gate] | none => gs) (some {}) pad rest
  | "lead" :: "none" :: rest => go sched roll given gs (cur.map fun d => { d with lead := .none }) pad rest
  | "lead" :: "sep" :: rest => go sched roll given gs (cur.map fun d => { d with lead := .sep }) pad rest
  | "lead" :: "choice" :: rest =>
    match parseTree choiceLeaf rest with
    | some (t, rest') => go sched roll given gs (cur.map fun d => { d with lead := .choice t }) pad rest'
    | none => throw (IO.userError "a lead does not parse")
  | "bank" :: m :: rest =>
    match parseTree (bankLeaf m.toNat!) rest with
    | some (t, rest') => go sched roll given gs (cur.map fun d => { d with bank := t, m := m.toNat! }) pad rest'
    | none => throw (IO.userError "a bank does not parse")
  | "cap" :: "fixed" :: c :: rest =>
    go sched roll given gs (cur.map fun d => { d with cap := .fixed c.toNat! }) pad rest
  | "cap" :: "alt" :: rest => go sched roll given gs (cur.map fun d => { d with cap := .alt }) pad rest
  | "cap" :: "fixedeq" :: c :: rest =>
    go sched roll given gs (cur.map fun d => { d with cap := .fixedEq c.toNat! }) pad rest
  | "cap" :: "alteq" :: rest => go sched roll given gs (cur.map fun d => { d with cap := .altEq }) pad rest
  | "cap" :: "plain" :: c :: rest =>
    go sched roll given gs (cur.map fun d => { d with cap := .plain c.toNat! }) pad rest
  | "mid" :: "three" :: s2 :: h2 :: s1 :: h1 :: s0 :: h0 :: rest =>
    go sched roll given gs (cur.map fun d =>
      { d with mid := .three (s2 == "1", ofHex h2) (s1 == "1", ofHex h1) (s0 == "1", ofHex h0) })
      pad rest
  | "mid" :: "four" :: s3 :: h3 :: s2 :: h2 :: s1 :: h1 :: s0 :: h0 :: rest =>
    let m : Mid := Mid.four (s3 == "1", ofHex h3) (s2 == "1", ofHex h2) (s1 == "1", ofHex h1)
      (s0 == "1", ofHex h0)
    go sched roll given gs (cur.map fun d => { d with mid := m }) pad rest
  | "mid" :: "sep" :: rest => go sched roll given gs (cur.map fun d => { d with mid := .sep }) pad rest
  | "mid" :: "choice" :: s1 :: h1 :: s0 :: h0 :: rest =>
    go sched roll given gs (cur.map fun d =>
      { d with mid := .choice (s1 == "1", ofHex h1) (s0 == "1", ofHex h0) }) pad rest
  | "bytes" :: h :: rest => go sched roll (some (ofHex h)) gs cur pad rest
  | "pad" :: "none" :: rest => go sched roll given gs cur Pad.none rest
  | "pad" :: "nop" :: rest => go sched roll given gs cur Pad.nop rest
  | "pad" :: "push" :: h :: rest => go sched roll given gs cur (Pad.pushDrop (ofHex h)) rest
  | "fresh" :: h :: rest => do
    let L : XLock := { sched := sched, gates := (match cur with | some d => gs ++ [d.gate] | none => gs),
                       pad := pad, fresh := ofHex h, roll := roll }
    report L given
    go none false none [] none Pad.none rest
  | [] => pure ()
  | w :: _ => throw (IO.userError s!"unexpected word {w}")

/-- A lock with the pool in two banks (`PoolBanked.lean`), from one line:
`bpoollock <B> <bank for a true item> <the other bank> <C> <common> <0 or 1: only the last pick
has its clamp> <g> <0 or 1, length> ... <fresh> [<bytes>]`. -/
def bpoolLine (ws : List String) : IO Unit :=
  match ws with
  | b :: rest =>
    let B := b.toNat!
    let hi := (rest.take B).map ofHex
    let lo := ((rest.drop B).take B).map ofHex
    match rest.drop (2 * B) with
    | c :: rest1 =>
      let common := (rest1.take c.toNat!).map ofHex
      match rest1.drop c.toNat! with
      | few :: g :: rest2 =>
        let rec gates : Nat → List String → List PGate
          | 0, _ => []
          | k + 1, f :: cap :: tl => ⟨f == "1", cap.toNat!⟩ :: gates k tl
          | _, _ => []
        match rest2.drop (2 * g.toNat!) with
        | fresh :: tl =>
          let L : BPoolLock := ⟨hi, lo, common, few == "1", gates g.toNat! rest2, ofHex fresh⟩
          reportProg L.prog (tl.head?.map ofHex)
        | [] => throw (IO.userError "a pool lock in banks has no fresh key")
      | _ => throw (IO.userError "a pool lock in banks has no gates")
    | [] => throw (IO.userError "a pool lock in banks has no common commitments")
  | [] => throw (IO.userError "a pool lock in banks has no banks")

/-- The gates of a pool lock from words: `<0 or 1, length>` for each, a 1 for a separator in
front. -/
def gatesOf : Nat → List String → List PGate
  | 0, _ => []
  | k + 1, f :: cap :: tl => ⟨f == "1", cap.toNat!⟩ :: gatesOf k tl
  | _, _ => []

/-- A lock with one pool and no banks (`ChainScript.lean`), from one line:
`cpoollock <P> <P hashes, in the order of the script> <1 if only the last pick has its clamp>
<g> <0 or 1, length> ... <fresh> [<bytes>]`. -/
def cpoolLine (ws : List String) : IO Unit :=
  match ws with
  | p :: rest =>
    let pool := (rest.take p.toNat!).map ofHex
    match rest.drop p.toNat! with
    | few :: g :: rest2 =>
      match rest2.drop (2 * g.toNat!) with
      | fresh :: tl =>
        let L : CPoolLock := ⟨pool, few == "1", gatesOf g.toNat! rest2, ofHex fresh⟩
        reportProg L.prog (tl.head?.map ofHex)
      | [] => throw (IO.userError "a pool lock has no fresh key")
    | _ => throw (IO.userError "a pool lock has no gates")
  | [] => throw (IO.userError "a pool lock has no pool")

/-- The lock of `qsb2/p2wsh.py` without a clamp (`NoClamp.lean`), from one line:
`npoollock <P> <P hashes, in the order of the script> <g> <0 or 1, length> ... <fresh> [<bytes>]`. -/
def npoolLine (ws : List String) : IO Unit :=
  match ws with
  | p :: rest =>
    let pool := (rest.take p.toNat!).map ofHex
    match rest.drop p.toNat! with
    | g :: rest2 =>
      match rest2.drop (2 * g.toNat!) with
      | fresh :: tl =>
        let L : NPoolLock := ⟨pool, gatesOf g.toNat! rest2, ofHex fresh⟩
        reportProg L.prog (tl.head?.map ofHex)
      | [] => throw (IO.userError "a pool lock has no fresh key")
    | [] => throw (IO.userError "a pool lock has no gates")
  | [] => throw (IO.userError "a pool lock has no pool")

def popWord : POp → String
  | .base o => opWord o
  | .add => "add"
  | .ripemd160 => "ripemd160"

/-- The variant for the test: the tag stands on top of its position's group, next to what is
left of the pool, and is fetched from there. Group, top first: `tag idx B H A T`. Not the lock that
`p2wsh_pins.py` builds, and nothing is proved of it: `pins_lock_check.py` shows that it accepts a
witness whose pin is met with no tag, where the lock of `Pins.lean` refuses. -/
def pinPosNear (a i : Nat) : List POp :=
  ([Op.num (a + 1), .pick, .roll, .num (a + 3), .pick, .hash160, .equalVerify].map .base) ++
    ([.base (.num a), .base .roll] ++ (addOps i ++ ([.base .roll] ++ tagOps (a - 1))))

def ppicksNear (k : Nat) : Nat → Nat → Nat → List POp
  | _, _, 0 => []
  | i, m, r + 1 =>
    (if i < k then pinPosNear (m + 4 * i) i else plainPos (m + 4 * i)) ++
      ppicksNear k (i + 1) (if i < k then m - 2 else m - 1) r

def pinParsed (pre : List POp) (rest : Prog) : Option Bytes → IO Unit
  | none => pure ()
  | some b =>
    match pparse b with
    | some (pre', P) =>
      IO.println (if pre' = pre.map POp.norm ∧ P = rest.norm then "parsed same" else "parsed other")
    | none => IO.println "parsed none"

/-- The lock with pins (`Pins.lean`), from one line:
`pinlock <P> <P hashes, in the order of the script> <k> <g> <0 or 1, length> ... <fresh> [<bytes>]`.
With `near`, the variant `ppicksNear`. Prints the bytes, the words of the picks and of the rest
with the places of the separators, and whether `pparse` reads the given bytes as the model's. -/
def pinLine (near : Bool) (ws : List String) : IO Unit :=
  match ws with
  | p :: rest =>
    let pool := (rest.take p.toNat!).map ofHex
    match rest.drop p.toNat! with
    | k :: g :: rest2 =>
      match rest2.drop (2 * g.toNat!) with
      | fresh :: tl => do
        let L : PinLock := ⟨pool, k.toNat!, gatesOf g.toNat! rest2, ofHex fresh⟩
        let pre : List POp := if near then
            L.pool.map (fun c => POp.base (.push c)) ++ (ppicksNear L.k 0 L.pool.length L.gates.length ++
              (dropOps (L.pool.length - L.gates.length - L.k)).map POp.base)
          else L.prefixOps
        let off := (pre.flatMap POp.bytes).length
        IO.println s!"script {toHex (pre.flatMap POp.bytes ++ L.rest.bytes)}"
        IO.println s!"words {" ".intercalate (pre.map popWord ++ words L.rest off)}"
        pinParsed pre L.rest (tl.head?.map ofHex)
        IO.println "end"
      | [] => throw (IO.userError "a pin lock has no fresh key")
    | _ => throw (IO.userError "a pin lock has no gates")
  | [] => throw (IO.userError "a pin lock has no pool")

/-- The walk of claim 3 on orders, from one line:
`pwalk <k> <|T|> <T entries> <|pool|> <pool entries, top first> <h> <gate entries> <orders> <order 1> ...`
where each order is `h` entries. Prints `walk 1` or `walk 0` for each order, then
`arrangements <count>` for the gate entries. -/
def walkLine (ws : List String) : IO Unit := do
  match ws with
  | k :: nt :: rest =>
    let T := (rest.take nt.toNat!).map ofHex
    match rest.drop nt.toNat! with
    | np :: rest2 =>
      let pool := (rest2.take np.toNat!).map ofHex
      match rest2.drop np.toNat! with
      | h :: rest3 =>
        let gates := (rest3.take h.toNat!).map ofHex
        match rest3.drop h.toNat! with
        | no :: rest4 =>
          let mut r := rest4
          for _ in [0:no.toNat!] do
            let σ := (r.take h.toNat!).map ofHex
            r := r.drop h.toNat!
            IO.println (if pwalk k.toNat! T id 0 pool σ then "walk 1" else "walk 0")
          IO.println s!"arrangements {arrangements k.toNat! T id 0 pool gates}"
          IO.println "end"
        | [] => throw (IO.userError "no orders")
      | [] => throw (IO.userError "no gates")
    | [] => throw (IO.userError "no pool")
  | _ => throw (IO.userError "no k")

/-- The gates and the end of a pool lock alone, from one line:
`gatesonly <g> <0 or 1, length> ... <fresh> [<bytes>]`. -/
def gatesLine (ws : List String) : IO Unit :=
  match ws with
  | g :: rest =>
    match rest.drop (2 * g.toNat!) with
    | fresh :: tl =>
      reportProg (pgatesProg (gatesOf g.toNat! rest) ++
        opsProg ((tailOps Pad.none (ofHex fresh)).map XOp.base)) (tl.head?.map ofHex)
    | [] => throw (IO.userError "gates without a fresh key")
  | [] => throw (IO.userError "no gates")

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile args.head!
  for line in text.splitOn "\n" do
    let ws := (line.split Char.isWhitespace).filter (· ≠ "")
    match ws with
    | "poollock" :: rest => poolLine rest
    | "bpoollock" :: rest => bpoolLine rest
    | "cpoollock" :: rest => cpoolLine rest
    | "npoollock" :: rest => npoolLine rest
    | "pinlock" :: rest => pinLine false rest
    | "pinnear" :: rest => pinLine true rest
    | "pwalk" :: rest => walkLine rest
    | "gatesonly" :: rest => gatesLine rest
    | _ => go none false none [] none Pad.none ws
