/-
The length test inside the second check.

The gate of `Tight.lean` copies `T` for the length test, tests it and drops the copy, and then
makes the two checks. The gate of `gate-private-choices.md` §4a makes the first check, copies `T`
for the second, and tests the length on that copy before it checks it:

    OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY
    3 OP_PICK OP_SIZE <cap> OP_LESSTHANOREQUAL OP_VERIFY OP_OVER OP_CHECKSIGVERIFY

`OP_SIZE` leaves its item in place, so the copy serves both. This file shows that the two orders
do the same on every stack: `run_foldedX_eq`. So a gate, and a lock, accept exactly the same
witnesses in either order: `BGate.runF_eq`, `lockAcceptsF_iff`.
-/
import GateProof.Emit

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-- The first check: `H` under `A`. -/
def checkHA : List Op := [Op.over, Op.num 3, Op.pick, Op.checkSigVerify]

/-- A copy of `T`, and the test of its length. The copy stays. -/
def sizeKeep (cap : ℕ) : List Op :=
  [Op.num 3, Op.pick, Op.size, Op.num cap, Op.lessThanOrEqual, Op.verify]

/-- The second check on the copy: `T` under `B`. -/
def checkCopy : List Op := [Op.over, Op.checkSigVerify]

/-- The two checks in front of the second separator, with the length test inside the second. -/
def foldedX (cap : ℕ) : List Op := checkHA ++ (sizeKeep cap ++ checkCopy)

theorem foldedX_eq (cap : ℕ) : foldedX cap =
    [Op.over, Op.num 3, Op.pick, Op.checkSigVerify,
      Op.num 3, Op.pick, Op.size, Op.num cap, Op.lessThanOrEqual, Op.verify, Op.over,
      Op.checkSigVerify] := rfl

theorem run_checkHA (E : Env n Ty) (B H A : Bytes) (s : List Bytes) (sep : ℕ) :
    run E checkHA ⟨B :: H :: A :: s, sep⟩ =
      if CheckSig E sep H A then some ⟨B :: H :: A :: s, sep⟩ else none := by
  by_cases h1 : CheckSig E sep H A <;>
    simp [checkHA, run, stepOp, E.numOf_ofNum 3 (by norm_num), h1]

theorem run_checkHA_short (E : Env n Ty) (s : List Bytes) (hs : s.length ≤ 2) (sep : ℕ) :
    run E checkHA ⟨s, sep⟩ = none := by
  match s, hs with
  | [], _ => simp [checkHA, run, stepOp]
  | [_], _ => simp [checkHA, run, stepOp]
  | [_, _], _ => simp [checkHA, run, stepOp, E.numOf_ofNum 3 (by norm_num)]

theorem run_sizeKeep (E : Env n Ty) (cap : ℕ) (hcap : cap < 2 ^ 31) (B H A T : Bytes)
    (s : List Bytes) (sep : ℕ) :
    run E (sizeKeep cap) ⟨B :: H :: A :: T :: s, sep⟩ =
      if T.length ≤ cap then some ⟨T :: B :: H :: A :: T :: s, sep⟩ else none := by
  have h3 := E.numOf_ofNum 3 (by norm_num)
  have hc := E.numOf_ofNum cap hcap
  by_cases hT : T.length < 2147483648
  · have hl := E.numOf_ofNum T.length hT
    by_cases hle : T.length ≤ cap <;>
      simp [sizeKeep, run, stepOp, h3, hc, hl, hT, hle, E.truthy_one, E.truthy_zero]
  · have hle : ¬T.length ≤ cap := by omega
    simp [sizeKeep, run, stepOp, h3, hT, hle]

theorem run_sizeKeep_short (E : Env n Ty) (cap : ℕ) (s : List Bytes) (hs : s.length ≤ 3)
    (sep : ℕ) : run E (sizeKeep cap) ⟨s, sep⟩ = none := by
  have h3 := E.numOf_ofNum 3 (by norm_num)
  match s, hs with
  | [], _ => simp [sizeKeep, run, stepOp, h3]
  | [_], _ => simp [sizeKeep, run, stepOp, h3]
  | [_, _], _ => simp [sizeKeep, run, stepOp, h3]
  | [_, _, _], _ => simp [sizeKeep, run, stepOp, h3]

theorem run_checkCopy (E : Env n Ty) (T B : Bytes) (s : List Bytes) (sep : ℕ) :
    run E checkCopy ⟨T :: B :: s, sep⟩ = if CheckSig E sep T B then some ⟨B :: s, sep⟩ else none := by
  by_cases h : CheckSig E sep T B <;> simp [checkCopy, run, stepOp, h]

/-- On the gate's four items the folded order goes on exactly when `T` is within the limit and
the two checks hold, and it leaves the stack as it was. -/
theorem run_foldedX (E : Env n Ty) (cap : ℕ) (hcap : cap < 2 ^ 31) (B H A T : Bytes)
    (s : List Bytes) (sep : ℕ) :
    run E (foldedX cap) ⟨B :: H :: A :: T :: s, sep⟩ =
      if T.length ≤ cap ∧ CheckSig E sep H A ∧ CheckSig E sep T B
      then some ⟨B :: H :: A :: T :: s, sep⟩ else none := by
  unfold foldedX
  rw [run_append, run_checkHA]
  by_cases h1 : CheckSig E sep H A
  swap
  · rw [if_neg h1, if_neg (fun h => h1 h.2.1)]; rfl
  rw [if_pos h1, Option.bind_some, run_append, run_sizeKeep E cap hcap]
  by_cases hle : T.length ≤ cap
  swap
  · rw [if_neg hle, if_neg (fun h => hle h.1)]; rfl
  rw [if_pos hle, Option.bind_some, run_checkCopy]
  by_cases h2 : CheckSig E sep T B
  · rw [if_pos h2, if_pos ⟨hle, h1, h2⟩]
  · rw [if_neg h2, if_neg (fun h => h2 h.2.2)]

/-- With fewer than four items the folded order fails. -/
theorem run_foldedX_short (E : Env n Ty) (cap : ℕ) (s : List Bytes) (hs : s.length ≤ 3)
    (sep : ℕ) : run E (foldedX cap) ⟨s, sep⟩ = none := by
  unfold foldedX
  rw [run_append]
  match s, hs with
  | [], _ => rw [run_checkHA_short E [] (by simp)]; rfl
  | [a], _ => rw [run_checkHA_short E [a] (by simp)]; rfl
  | [a, b], _ => rw [run_checkHA_short E [a, b] (by simp)]; rfl
  | [x0, x1, x2], _ =>
    rw [run_checkHA]
    by_cases h : CheckSig E sep x1 x2
    · rw [if_pos h, Option.bind_some, run_append, run_sizeKeep_short E cap _ (by simp)]; rfl
    · rw [if_neg h]; rfl

/-- **The two orders do the same, on every stack.** Whatever the stack holds, the folded order
and the order of `Tight.lean` both fail or both go on, and then to the same state. -/
theorem run_foldedX_eq (E : Env n Ty) (cap : ℕ) (hcap : cap < 2 ^ 31) (st : State) :
    run E (foldedX cap) st = run E (sizeCheck cap ++ checksTightX) st := by
  obtain ⟨stack, sep⟩ := st
  by_cases hs : stack.length ≤ 3
  · rw [run_foldedX_short E cap stack hs, run_append]
    cases h : run E (sizeCheck cap) ⟨stack, sep⟩ with
    | none => rfl
    | some st1 =>
      obtain ⟨x0, x1, x2, T, rest, rfl, -, -⟩ := sizeCheck_from_any E cap hcap stack sep st1 h
      simp at hs
  · match stack, hs with
    | B :: H :: A :: T :: s, _ =>
      rw [run_foldedX E cap hcap, run_append, run_sizeCheck E cap hcap]
      by_cases hle : T.length ≤ cap
      · rw [if_pos hle, Option.bind_some, run_checksTightX]
        by_cases hc : CheckSig E sep H A ∧ CheckSig E sep T B
        · rw [if_pos hc, if_pos ⟨hle, hc⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.2)]
      · rw [if_neg hle, Option.bind_none, if_neg (fun h => hle h.1)]
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
    | [_, _, _], h => simp at h

/-- The opcodes of a gate between its table and its second separator, in the folded order. -/
def BGate.ops1F (g : BGate) : List Op :=
  pickCoreTight g.m ++ (dropOps (g.m - 1) ++ foldedX g.cap)

/-- A gate in the folded order. -/
noncomputable def BGate.runF (E : Env n Ty) (g : BGate) (posX posMid : ℕ) (st : State) :
    Option State :=
  (g.bank.select E st.stack).bind fun p =>
    (Gate.run E g.ops1F ⟨p.1.reverse ++ p.2, posX⟩).bind fun st' =>
      Gate.run E checksTightY ⟨st'.stack, posMid⟩

/-- **A gate accepts the same in either order.** For the same places of its two separators. -/
theorem BGate.runF_eq (E : Env n Ty) (g : BGate) (hcap : g.cap < 2 ^ 31) (posX posMid : ℕ)
    (st : State) : g.runF E posX posMid st = g.run E posX posMid st := by
  unfold BGate.runF BGate.run BGate.ops1F BGate.ops1
  cases g.bank.select E st.stack with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    rw [run_append, run_append (a := pickCoreTight g.m)]
    cases Gate.run E (pickCoreTight g.m) ⟨p.1.reverse ++ p.2, posX⟩ with
    | none => rfl
    | some st1 =>
      simp only [Option.bind_some]
      rw [run_append, run_append (a := dropOps (g.m - 1))]
      cases Gate.run E (dropOps (g.m - 1)) st1 with
      | none => rfl
      | some st2 =>
        simp only [Option.bind_some]
        rw [run_foldedX_eq E g.cap hcap]

/-- The gates of a lock in the folded order, for given places of their separators. The places are
those of the folded script, which differ from the places of the other order by the bytes that the
folded gate saves. -/
noncomputable def runGatesF (E : Env n Ty) : List (BGate × ℕ × ℕ) → State → Option State
  | [], st => some st
  | (g, posX, posMid) :: gs, st => (g.runF E posX posMid st).bind (runGatesF E gs)

/-- The same gates in the order of `Tight.lean`, for the same places. -/
noncomputable def runGatesAt (E : Env n Ty) : List (BGate × ℕ × ℕ) → State → Option State
  | [], st => some st
  | (g, posX, posMid) :: gs, st => (g.run E posX posMid st).bind (runGatesAt E gs)

/-- **A lock accepts the same in either order,** when the digests are taken at the same places:
the gates one after the other do the same on every stack. -/
theorem runGatesF_eq (E : Env n Ty) :
    ∀ (gs : List (BGate × ℕ × ℕ)) (st : State), (∀ g ∈ gs, g.1.cap < 2 ^ 31) →
      runGatesF E gs st = runGatesAt E gs st
  | [], _, _ => rfl
  | (g, posX, posMid) :: gs, st, h => by
    simp only [runGatesF, runGatesAt]
    rw [g.runF_eq E (h (g, posX, posMid) List.mem_cons_self)]
    cases g.run E posX posMid st with
    | none => rfl
    | some st1 =>
      simp only [Option.bind_some]
      exact runGatesF_eq E gs st1 (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

end Gate
