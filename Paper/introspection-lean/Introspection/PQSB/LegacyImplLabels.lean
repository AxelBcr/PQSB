import Introspection.PQSB.LegacyImplBasic

/-! The label model of `Legacy.restB` (`ScriptLock.lean`), in pieces, for the closed form.

    `Legacy.restB` writes the lock after slot 0 with a model of the stack as labels (the honest
    choices). Its code is cut here where the label list is known: `pushB` (the pushes),
    `repHead`, `repList`, `repMs` (slot `i`: up to the copy of `Σ_i`, the selectors, the
    multisig), `crossB` (a crossed block), with the label lists between them: `labRep i` (start
    of slot `i`), `labSel i k` (after `k` selectors), `labCross i` (before crossed block `i`).
    `restB_split`: `Legacy.restB` is the pieces in order. The slices of `LegacyImplForm*.lean`
    run each piece from its label list. -/
namespace Introspection.PQSB.Script
open Impl

/-- A bind runs its first step, then the rest from the state that the step leaves. -/
theorem run_bind_of {α β : Type} {m : Build α} {f : α → Build β}
    {s s' : List Label × List Op} {a : α} (h : m.run s = (a, s')) :
    (m >>= f).run s = (f a).run s' := by
  rw [StateT.run_bind, h]; rfl

/-- A loop over `xs`, run from the label list `st 0`: iteration `k` takes `st k` to `st (k + 1)`
    and emits `opsOf xs[k]`; the loop ends on `st xs.length`. -/
theorem forIn_run {α : Type} (xs : List α) (body : α → PUnit → Build (ForInStep PUnit))
    (st : ℕ → List Label) (opsOf : α → List Op)
    (hf : ∀ k (hk : k < xs.length), ∀ ops, (body xs[k] PUnit.unit).run (st k, ops) =
      (ForInStep.yield PUnit.unit, (st (k + 1), ops ++ opsOf xs[k]))) :
    ∀ ops, (forIn xs PUnit.unit body).run (st 0, ops) =
      (PUnit.unit, (st xs.length, ops ++ xs.flatMap opsOf)) := by
  induction xs generalizing st with
  | nil =>
    intro ops
    simp only [List.length_nil, List.flatMap_nil, List.append_nil]
    rfl
  | cons x xs ih =>
    intro ops
    have h0 : (body x PUnit.unit).run (st 0, ops) =
        (ForInStep.yield PUnit.unit, (st 1, ops ++ opsOf x)) := hf 0 (Nat.succ_pos _) ops
    have h1 := ih (fun k => st (k + 1)) (fun k hk ops => hf (k + 1) (Nat.succ_lt_succ hk) ops)
      (ops ++ opsOf x)
    rw [List.forIn_cons, run_bind_of h0]
    dsimp only
    refine h1.trans ?_
    simp [List.append_assoc]

namespace Legacy
variable (L : Legacy)

/-! ## The label model of `Legacy.restB`, in pieces -/

/-- The list labels with the dummies of the first `g` entries taken. -/
def auxLab (K g : ℕ) : List Label :=
  (List.range K).flatMap fun e => if e < g then [.C (e + 1)] else [.C (e + 1), .J (e + 1)]

theorem length_auxLab (K g : ℕ) : (auxLab K g).length = K + (K - g) := by
  induction K with
  | zero => simp [auxLab]
  | succ K ih =>
    have e : auxLab (K + 1) g =
        auxLab K g ++
          (if K < g then [Label.C (K + 1)] else [Label.C (K + 1), Label.J (K + 1)]) := by
      simp [auxLab, List.range_succ]
    rw [e, List.length_append, ih]
    split_ifs <;> simp <;> omega

/-- The scalar labels of vectors 1 to 3, without `P a 0` for the vectors `a < i`. -/
def scLab (i : ℕ) : List Label :=
  [1, 2, 3].flatMap fun a => ((List.range (L.Ni a)).drop (if a < i then 1 else 0)).map (.P a)

/-- Vector 0 without `P 0 0`. -/
def p0Lab : List Label := (List.range (L.Ni 0 - 1)).map fun j => .P 0 (j + 1)

/-- The retained labels before slot `i`. -/
def retLab (i : ℕ) : List Label :=
  [.B 0, .S 0] ++ (List.range (i - 1)).flatMap fun a => [.B (a + 1), .A (a + 1), .T (a + 1),
    .S (a + 1)]

/-- The labels of the group of slot `a`. -/
def grpLab (a : ℕ) : List Label :=
  (List.range (L.ti a)).reverse.map (.idx a) ++ (List.range (L.ti a)).reverse.map (.opn a) ++
    (List.range (L.ti a)).reverse.map (.pub a) ++ [.B a, .A a, .T a, .S a, .mi a]

/-- The labels at the start of slot `i` (1 to 4). -/
def labRep (i : ℕ) : List Label :=
  auxLab L.K (L.G i) ++ [.floor] ++ L.scLab i ++ L.p0Lab ++ retLab i ++
    (List.range (4 - i)).flatMap fun a => L.grpLab (a + i)

/-- The labels after `k` selectors of slot `i`. -/
def labSel (i k : ℕ) : List Label :=
  List.replicate (k + 2) .copy ++ auxLab L.K (L.G i + k) ++ [.floor] ++ L.scLab (i + 1) ++
    L.p0Lab ++ retLab i ++ (List.range (L.ti i - k)).reverse.map (fun j => .idx i (j + k)) ++
    (List.range (L.ti i - k)).reverse.map (fun j => .opn i (j + k)) ++
    (List.range (L.ti i)).reverse.map (.pub i) ++ [.B i, .A i, .T i, .S i] ++
    (List.range (3 - i)).flatMap fun a => L.grpLab (a + i + 1)

/-- The labels before the crossed block of slot `i` (1 to 4). -/
def labCross (i : ℕ) : List Label :=
  auxLab L.K (L.G 4) ++ [.floor] ++ L.scLab 4 ++ L.p0Lab ++ [.B 0, .S 0] ++
    (List.range (4 - i)).flatMap fun a => [.B (a + i), .A (a + i), .T (a + i), .S (a + i)]

/-- `Legacy.restB`'s pushes: scalar vectors 3, 2, 1, the floor, the list. -/
def pushB (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) : Build Unit := do
  let pAt := fun m => if h : m < L.S + L.K then p ⟨m, h⟩ else empty
  let JAt := fun m => if h : m < L.K then J ⟨m, h⟩ else empty
  let N := fun i => if h : i < 4 then L.N ⟨i, h⟩ else 0
  let off := fun i => ((List.range i).map N).sum
  for i in [3, 2, 1] do
    for j in (List.range (N i)).reverse do
      emit [.push (pAt (off i + j))]
      lpush (.P i j)
  emit [.push (Bytes.ofList [byte 0x42])]
  lpush .floor
  for e in (List.range L.K).reverse do
    emit [.push (JAt e)]
    lpush (.J (e + 1))
    emit [.push (pAt (L.S + e))]
    lpush (.C (e + 1))

/-- `Legacy.restB`'s slot `i`, up to the copy of `Σ_i`. -/
def repHead (i : ℕ) : Build Unit := do
  selScalar i (L.Ni i)
  emit [.push empty]
  lpush .copy
  let d ← lpick (.S i)
  emit [numOp d, .pick]

/-- `Legacy.restB`'s slot `i`: the selectors. -/
def repList (i : ℕ) : Build Unit := do
  let g := L.G i
  for k in List.range (L.ti i) do
    let d ← lroll (.idx i k)
    emit [numOp d, .roll, .dup, .pick]
    lpush .copy
    let d ← lroll (.opn i k)
    emit ([numOp d, .roll] ++ openOps i ++ [.equalVerify, .roll])
    lpop 3
    let _ ← lroll (.J (g + k + 1))
    modify fun y => (.copy :: y.1.drop 1, y.2)

/-- `Legacy.restB`'s slot `i`: the length check, the keys, the multisig. -/
def repMs (i : ℕ) : Build Unit := do
  let d ← lpick (.T i)
  emit [numOp d, .pick, .size, numOp (L.Di i), .equalVerify, numOp (L.ti i + 2)]
  lpush .copy
  let d ← lpick (.A i)
  emit [numOp d, .pick]
  for k in List.range (L.ti i) do
    let d ← lroll (.pub i k)
    emit [numOp d, .roll]
  let d ← lpick (.B i)
  emit [numOp d, .pick, numOp (L.ti i + 2), .checkMultiSigVerify]
  lpush .copy
  lpop (2 * L.ti i + 7)

end Legacy

namespace Impl

/-- `Legacy.restB`'s crossed block of slot `i`. -/
def crossB (i : ℕ) : Build Unit := do
  emit [.codeSep]
  for x in [Label.T i, .A i, .S i, .B i] do
    let d ← lroll x
    emit [numOp d, .roll]
  emit [.checkSigVerify, if i = 3 then .checkSig else .checkSigVerify]
  lpop 4

end Impl

namespace Legacy
variable (L : Legacy)

/-- `Legacy.restB` is its pieces in order. -/
theorem restB_split (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) :
    L.restB J p = (do
      L.pushB J p
      L.repHead 1; L.repList 1; L.repMs 1
      L.repHead 2; L.repList 2; L.repMs 2
      L.repHead 3; L.repList 3; L.repMs 3
      crossB 1; crossB 2; crossB 3) := by
  unfold Legacy.restB Legacy.pushB Legacy.repHead Legacy.repList Legacy.repMs crossB
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  rfl

theorem labRep_four : L.labRep 4 = L.labCross 1 := by
  simp [labRep, labCross, retLab]

end Legacy

end Introspection.PQSB.Script
