/-
The gate lock in its current form, as a script: `GateLock(first=False, slots=False, tight=True)` of
`multisig/research/scripts/gate_lock.py`, for tables of one bank.

A gate is

    OP_CODESEPARATOR
    <h_1> ... <h_m>  m OP_ROLL  m-1 OP_MIN  OP_ROLL  m+1 OP_PICK  OP_HASH160  OP_EQUALVERIFY  drops
    3 OP_PICK OP_SIZE <cap> OP_LESSTHANOREQUAL OP_VERIFY OP_DROP
    OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY   3 OP_PICK OP_OVER OP_CHECKSIGVERIFY
    OP_CODESEPARATOR   OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY

and takes the witness items `T`, `A`, `H`, `B` and the index, the index on top. A lock is a row of
gates and then `<fresh key> OP_CHECKSIG`. This file proves that a lock accepts exactly when every
gate's opening is the entry of its table at the index, every `T` is within its limit, the four
checks of every gate succeed, and the last signature verifies under the fresh key.

Not modelled: the choice of a bank by `OP_IF`.
-/
import GateProof.Pick

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The parts of a gate -/

/-- The pick with the opening one item deeper: `B` lies between the index and `H`. -/
def pickCoreTight (m : ℕ) : List Op :=
  [Op.num m, Op.roll, Op.num (m - 1), Op.min, Op.roll, Op.num (m + 1), Op.pick, Op.hash160,
    Op.equalVerify]

theorem run_pickCoreTight (E : Env n Ty) (L : List Bytes) (hL : L ≠ [])
    (hm : L.length + 1 < 2 ^ 31) (a B H : Bytes)
    (rest : List Bytes) (sep ka : ℕ) (hka : E.numOf a = some ka) :
    run E (pickCoreTight L.length) ⟨L ++ a :: B :: H :: rest, sep⟩ =
      if L[Nat.min ka (L.length - 1)]? = some (E.hash160 H)
      then some ⟨L.eraseIdx (Nat.min ka (L.length - 1)) ++ B :: H :: rest, sep⟩ else none := by
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL
  obtain ⟨k, hk⟩ : ∃ k, Nat.min ka (L.length - 1) = k := ⟨_, rfl⟩
  have hklt : k < L.length := by
    have : k ≤ L.length - 1 := hk ▸ Nat.min_le_right _ _
    omega
  have e1 : (L ++ a :: B :: H :: rest)[L.length]? = some a := by
    rw [List.getElem?_append_right (le_refl _)]; simp
  have e2 : (L ++ a :: B :: H :: rest).eraseIdx L.length = L ++ B :: H :: rest := by
    rw [List.eraseIdx_append_of_length_le (le_refl _)]; simp
  obtain ⟨hp, hhp⟩ : ∃ hp, L[k]? = some hp := ⟨L[k], List.getElem?_eq_getElem hklt⟩
  have e3 : (L ++ B :: H :: rest)[k]? = some hp := by rw [List.getElem?_append_left hklt, hhp]
  have e4 : (L ++ B :: H :: rest).eraseIdx k = L.eraseIdx k ++ B :: H :: rest :=
    List.eraseIdx_append_of_lt_length hklt _
  have hlen : (L.eraseIdx k).length = L.length - 1 := List.length_eraseIdx_of_lt hklt
  have e5 : (hp :: (L.eraseIdx k ++ B :: H :: rest))[L.length + 1]? = some H := by
    have : L.length + 1 = ((L.eraseIdx k).length + 1) + 1 := by omega
    rw [this, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    simp
  rw [hk, hhp]
  have step : run E (pickCoreTight L.length) ⟨L ++ a :: B :: H :: rest, sep⟩ =
      if hp = E.hash160 H then some ⟨L.eraseIdx k ++ B :: H :: rest, sep⟩ else none := by
    have n0 := E.numOf_ofNum L.length (by omega)
    have n1 := E.numOf_ofNum (L.length - 1) (by omega)
    have nk := E.numOf_ofNum k (by omega)
    have n2 := E.numOf_ofNum (L.length + 1) hm
    simp only [pickCoreTight, run, stepOp, n0, n1, nk, n2, Option.bind_some, e1, Option.map_some,
      e2, hka, hk, e3, e4, e5]
    split_ifs <;> rfl
  rw [step]
  by_cases hc : hp = E.hash160 H
  · rw [if_pos hc, if_pos (by rw [hc])]
  · rw [if_neg hc, if_neg (fun h => hc (Option.some.inj h))]

/-- The pick of a gate in the current form: the hashes pushed, the pick, the drops. -/
def tightPickOps (hs : List Bytes) : List Op :=
  hs.map Op.push ++ (pickCoreTight hs.length ++ dropOps (hs.length - 1))

theorem run_tightPickOps (E : Env n Ty) (hs : List Bytes) (hne : hs ≠ [])
    (hm : hs.length + 1 < 2 ^ 31) (a B H : Bytes)
    (rest : List Bytes) (sep ka : ℕ) (hka : E.numOf a = some ka) :
    run E (tightPickOps hs) ⟨a :: B :: H :: rest, sep⟩ =
      if hs.reverse[Nat.min ka (hs.length - 1)]? = some (E.hash160 H)
      then some ⟨B :: H :: rest, sep⟩ else none := by
  have hL : hs.reverse ≠ [] := by simpa using hne
  unfold tightPickOps
  rw [run_append, run_pushes, Option.bind_some, run_append]
  have key := run_pickCoreTight E hs.reverse hL (by simpa using hm) a B H rest sep ka hka
  rw [List.length_reverse] at key
  rw [key]
  by_cases hc : hs.reverse[Nat.min ka (hs.length - 1)]? = some (E.hash160 H)
  · rw [if_pos hc, if_pos hc, Option.bind_some]
    have hpos : 0 < hs.length := List.length_pos_iff.mpr hne
    have hklt : Nat.min ka (hs.length - 1) < hs.reverse.length := by
      rw [List.length_reverse]
      have : Nat.min ka (hs.length - 1) ≤ hs.length - 1 := Nat.min_le_right _ _
      omega
    have hlen : (hs.reverse.eraseIdx (Nat.min ka (hs.length - 1))).length = hs.length - 1 := by
      rw [List.length_eraseIdx_of_lt hklt, List.length_reverse]
    have := run_dropOps E (hs.reverse.eraseIdx (Nat.min ka (hs.length - 1))) (B :: H :: rest) sep
    rw [hlen] at this
    exact this
  · rw [if_neg hc, if_neg hc]; rfl

theorem run_tightPickOps_none (E : Env n Ty) (hs : List Bytes) (hm : hs.length + 1 < 2 ^ 31)
    (a : Bytes) (rest : List Bytes) (sep : ℕ) (hka : E.numOf a = none) : run E (tightPickOps hs) ⟨a :: rest, sep⟩ = none := by
  unfold tightPickOps
  rw [run_append, run_pushes, Option.bind_some, run_append]
  have e1 : (hs.reverse ++ a :: rest)[hs.length]? = some a := by
    rw [← List.length_reverse, List.getElem?_append_right (le_refl _)]; simp
  simp only [pickCoreTight, run, stepOp, E.numOf_ofNum hs.length (by omega), Option.bind_some, e1,
    Option.map_some, hka, Option.bind_none]

/-- The two checks before the separator, in four opcodes each: `H` under `A`, then `T` under `B`.
The stack is `B`, `H`, `A`, `T`, top first. -/
def checksTightX : List Op :=
  [Op.over, Op.num 3, Op.pick, Op.checkSigVerify, Op.num 3, Op.pick, Op.over, Op.checkSigVerify]

/-- The two checks after the separator use up the four items: `H` under `B`, then `T` under `A`. -/
def checksTightY : List Op := [Op.checkSigVerify, Op.checkSigVerify]

theorem run_checksTightX (E : Env n Ty) (B H A T : Bytes) (s : List Bytes) (sep : ℕ) :
    run E checksTightX ⟨B :: H :: A :: T :: s, sep⟩ =
      if CheckSig E sep H A ∧ CheckSig E sep T B then some ⟨B :: H :: A :: T :: s, sep⟩
      else none := by
  by_cases h1 : CheckSig E sep H A <;> by_cases h2 : CheckSig E sep T B <;>
    simp [checksTightX, run, stepOp, E.numOf_ofNum 3 (by norm_num), h1, h2]

theorem run_checksTightY (E : Env n Ty) (B H A T : Bytes) (s : List Bytes) (sep : ℕ) :
    run E checksTightY ⟨B :: H :: A :: T :: s, sep⟩ =
      if CheckSig E sep H B ∧ CheckSig E sep T A then some ⟨s, sep⟩ else none := by
  by_cases h1 : CheckSig E sep H B <;> by_cases h2 : CheckSig E sep T A <;>
    simp [checksTightY, run, stepOp, h1, h2]

/-! ### One gate -/

/-- A gate of the lock: the hashes of its table, its byte limit, and where the script code starts
after each of its two separators. -/
structure TightGate where
  hs : List Bytes
  cap : ℕ
  posX : ℕ
  posMid : ℕ

/-- The witness items of a gate. -/
structure GateItems where
  T : Bytes
  A : Bytes
  H : Bytes
  B : Bytes
  index : Bytes

/-- A gate whose numbers Bitcoin reads: a table that is not empty, and a table size and a byte
limit below 2^31. A script is at most 10,000 bytes, so both hold for every script that Bitcoin
runs. -/
def TightGate.Sized (g : TightGate) : Prop :=
  g.hs ≠ [] ∧ g.hs.length + 1 < 2 ^ 31 ∧ g.cap < 2 ^ 31

/-- The opcodes of a gate. -/
def TightGate.ops (g : TightGate) : List Op :=
  Op.codeSeparator g.posX :: (tightPickOps g.hs ++ (sizeCheck g.cap ++ (checksTightX ++
    (Op.codeSeparator g.posMid :: checksTightY))))

/-- What a gate asks of its items: the index is a number and the opening hashes to the entry of
the table at `min(index, m - 1)`, counted from the last hash pushed; `T` is within the limit; and
the four checks succeed, two for the script code after the first separator and two after the
second. -/
def GateOK (E : Env n Ty) (g : TightGate) (w : GateItems) : Prop :=
  (∃ ka, E.numOf w.index = some ka ∧
      g.hs.reverse[Nat.min ka (g.hs.length - 1)]? = some (E.hash160 w.H)) ∧
    w.T.length ≤ g.cap ∧
    (CheckSig E g.posX w.H w.A ∧ CheckSig E g.posX w.T w.B) ∧
    (CheckSig E g.posMid w.H w.B ∧ CheckSig E g.posMid w.T w.A)

/-- **One gate.** A gate with a table that is not empty uses up its five items and goes on exactly
when `GateOK` holds. Otherwise the script fails. -/
theorem TightGate.run_ops (E : Env n Ty) (g : TightGate) (hg : g.Sized) (w : GateItems)
    (rest : List Bytes) (sep : ℕ) :
    run E g.ops ⟨w.index :: w.B :: w.H :: w.A :: w.T :: rest, sep⟩ =
      if GateOK E g w then some ⟨rest, g.posMid⟩ else none := by
  obtain ⟨hne, hm, hcap31⟩ := hg
  unfold TightGate.ops
  have hsep : run E (Op.codeSeparator g.posX :: (tightPickOps g.hs ++ (sizeCheck g.cap ++
      (checksTightX ++ (Op.codeSeparator g.posMid :: checksTightY)))))
      ⟨w.index :: w.B :: w.H :: w.A :: w.T :: rest, sep⟩ =
      (run E (tightPickOps g.hs) ⟨w.index :: w.B :: w.H :: w.A :: w.T :: rest, g.posX⟩).bind
        (run E (sizeCheck g.cap ++ (checksTightX ++ (Op.codeSeparator g.posMid :: checksTightY)))) := by
    rw [run, stepOp, Option.bind_some, run_append]
  rw [hsep]
  cases hka : E.numOf w.index with
  | none =>
    rw [run_tightPickOps_none E g.hs hm w.index _ g.posX hka, Option.bind_none, if_neg]
    rintro ⟨⟨ka, hk, -⟩, -⟩
    rw [hka] at hk
    exact absurd hk (by simp)
  | some ka =>
    rw [run_tightPickOps E g.hs hne hm w.index w.B w.H _ g.posX ka hka]
    by_cases c1 : g.hs.reverse[Nat.min ka (g.hs.length - 1)]? = some (E.hash160 w.H)
    swap
    · rw [if_neg c1, Option.bind_none, if_neg]
      rintro ⟨⟨ka', hk, hh⟩, -⟩
      rw [hka] at hk
      obtain rfl := Option.some.inj hk
      exact c1 hh
    rw [if_pos c1, Option.bind_some, run_append, run_sizeCheck E g.cap hcap31]
    by_cases c2 : w.T.length ≤ g.cap
    swap
    · rw [if_neg c2, Option.bind_none, if_neg (fun hh => c2 hh.2.1)]
    rw [if_pos c2, Option.bind_some, run_append, run_checksTightX]
    by_cases c3 : CheckSig E g.posX w.H w.A ∧ CheckSig E g.posX w.T w.B
    swap
    · rw [if_neg c3, Option.bind_none, if_neg (fun hh => c3 hh.2.2.1)]
    rw [if_pos c3, Option.bind_some]
    have hmid : run E (Op.codeSeparator g.posMid :: checksTightY)
        ⟨w.B :: w.H :: w.A :: w.T :: rest, g.posX⟩ =
        run E checksTightY ⟨w.B :: w.H :: w.A :: w.T :: rest, g.posMid⟩ := by
      rw [run, stepOp, Option.bind_some]
    rw [hmid, run_checksTightY]
    by_cases c4 : CheckSig E g.posMid w.H w.B ∧ CheckSig E g.posMid w.T w.A
    · rw [if_pos c4, if_pos ⟨⟨ka, hka, c1⟩, c2, c3, c4⟩]
    · rw [if_neg c4, if_neg (fun hh => c4 hh.2.2.2)]

/-! ### A lock of several gates -/

/-- The opcodes of a row of gates. -/
def gatesOps : List TightGate → List Op
  | [] => []
  | g :: gs => g.ops ++ gatesOps gs

/-- The witness of a lock on the stack, top first: the items of the first gate, then of the next,
and the last signature at the bottom. -/
def lockStack : List GateItems → Bytes → List Bytes
  | [], last => [last]
  | w :: ws, last => w.index :: w.B :: w.H :: w.A :: w.T :: lockStack ws last

/-- Where the script code starts after the last separator of a row of gates. -/
def lastSep : List TightGate → ℕ → ℕ
  | [], sep => sep
  | g :: gs, _ => lastSep gs g.posMid

/-- A row of gates uses up the items of every gate and leaves the last signature exactly when
every gate is passed. -/
theorem run_gatesOps (E : Env n Ty) (last : Bytes) :
    ∀ (gs : List TightGate) (ws : List GateItems) (sep : ℕ), (∀ g ∈ gs, g.Sized) →
      gs.length = ws.length →
      run E (gatesOps gs) ⟨lockStack ws last, sep⟩ =
        if List.Forall₂ (GateOK E) gs ws then some ⟨[last], lastSep gs sep⟩ else none
  | [], [], sep, _, _ => by simp [gatesOps, lockStack, lastSep, run]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | g :: gs, w :: ws, sep, hne, hlen => by
    have ih := run_gatesOps E last gs ws g.posMid (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg'))
      (by simpa using hlen)
    simp only [gatesOps, lockStack, lastSep, List.forall₂_cons]
    rw [run_append, g.run_ops E (hne g List.mem_cons_self) w]
    by_cases c : GateOK E g w
    · rw [if_pos c, Option.bind_some, ih]
      by_cases c' : List.Forall₂ (GateOK E) gs ws
      · rw [if_pos c', if_pos ⟨c, c'⟩]
      · rw [if_neg c', if_neg (fun hh => c' hh.2)]
    · rw [if_neg c, Option.bind_none, if_neg (fun hh => c hh.1)]

/-- The script of a lock: its gates, then `<fresh key> OP_CHECKSIG`. -/
def lockOps (gs : List TightGate) (fresh : Bytes) : List Op :=
  gatesOps gs ++ [Op.push fresh, Op.checkSig]

/-- **The lock accepts exactly what the model assumes.** A lock of gates with tables that are not
empty, run on the items of its gates and a last signature, ends with one true item exactly when
every gate is passed and the last signature verifies under the fresh key, for the script code
after the last separator. -/
theorem lock_accepts_iff (E : Env n Ty) (gs : List TightGate) (ws : List GateItems)
    (fresh last : Bytes) (hne : ∀ g ∈ gs, g.Sized) (hlen : gs.length = ws.length) :
    (∃ x sep, run E (lockOps gs fresh) ⟨lockStack ws last, 0⟩ = some ⟨[x], sep⟩ ∧
        E.truthy x = true) ↔
      List.Forall₂ (GateOK E) gs ws ∧ CheckSig E (lastSep gs 0) last fresh := by
  unfold lockOps
  rw [run_append, run_gatesOps E last gs ws 0 hne hlen]
  by_cases c : List.Forall₂ (GateOK E) gs ws
  swap
  · rw [if_neg c]
    constructor
    · rintro ⟨x, sep, h, -⟩; exact absurd h (by simp)
    · rintro ⟨h, -⟩; exact absurd h c
  rw [if_pos c, Option.bind_some]
  have hend : run E [Op.push fresh, Op.checkSig] ⟨[last], lastSep gs 0⟩ =
      some ⟨[E.ofNum (if CheckSig E (lastSep gs 0) last fresh then 1 else 0)], lastSep gs 0⟩ := by
    simp [run, stepOp]
  rw [hend]
  constructor
  · rintro ⟨x, sep, h, ht⟩
    refine ⟨c, ?_⟩
    by_contra hc
    rw [if_neg hc] at h
    simp only [Option.some.injEq, State.mk.injEq, List.cons.injEq, and_true] at h
    rw [← h.1, E.truthy_zero] at ht
    exact absurd ht (by simp)
  · rintro ⟨-, hc⟩
    exact ⟨_, _, rfl, by rw [if_pos hc]; exact E.truthy_one⟩

end Gate
