/-
The P2WSH lock with pins: the lock without a clamp of `NoClamp.lean` with pins at its first `k`
positions, as `qsb2/p2wsh_pins.py` builds it with `script_of(coms, pub, limits, k)` (branch
`pqai-btc-pins`).

A commitment is `HASH160(opening) = RIPEMD160(SHA256(opening))`; the tag of an entry is
`SHA256(opening)`. A position without a pin picks as in `NoClamp.lean`. Pinned position `i`:

    <a> OP_PICK OP_ROLL <a + 2> OP_PICK OP_HASH160 OP_EQUALVERIFY       the gate's entry, as before
    <a - 1> OP_ROLL [<i> OP_ADD] OP_ROLL                                the entry i places below it
    <a + 3> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY                         opened by the tag

with `a = m + 4 i`, `m` the commitments that the script counts as left. The witness, top first:
for each position `idx B H A T`, and at a pinned position its tag after `T`; then the last item.

The model of `Script.lean` has neither `OP_ADD` nor `OP_RIPEMD160`. They are added here, on top of
it and without changing it: `POp` is an opcode of the model or one of the two, `pstep` runs it, and
`OP_RIPEMD160` is a function `rip` given with the environment. The picks of the lock are a list of
`POp`; the gates and the end are the `Prog` of `NoClamp.lean`, run by `xrun` as there.

This file has the model and the run of the picks:

* `half1_keep`, `half2_keep`, `pinPos_keep`, `ppicks_keep`: the count. On a stack whose top part
  holds no number, every pick takes at most one item of that part, and keeps the rest in order.
  For the pin's tag this needs the invariant `|P| ≤ m + 2 i`: the fetch of the tag, from depth
  `a + 3`, lies under the top part however many earlier picks went below the pool.
* `half1_honest`, `half2_honest`, `ppicks_from_any`: either every pick took an entry of the pool,
  and then the entries are those of `pinRun` (the same list of entries left that the picks use),
  the openings and the tags at their places in the witness hash to them; or the top part is at
  least one entry longer than the script counts.
* `pinRun_perm`, `pinRun_length`, `unPin_rebuild`, `pflat_at`: what the walk takes, and the
  witness rebuilt with an index in front of each position and a tag at each pinned one.
* `pinlock_sound`: **claim 1, the lock with pins from any witness.** When some pick took an item
  from under the pool, a commitment is on top when the gates start and `nfirst_gate_fails` of
  `NoClamp.lean` ends the run. Otherwise every pick took an entry of the pool, and the witness is
  as `pinRun` says.

`PinsBytes.lean` has the lock given as bytes, `PinsCount.lean` the count of arrangements,
`PinsCases.lean` claims 2 and 3, `PinsChance.lean` claim 4.
-/
import GateProof.NoClamp

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### Two more opcodes -/

/-- An opcode of the picks: one of the model, or `OP_ADD`, or `OP_RIPEMD160`. -/
inductive POp
  | base (o : Op)
  | add
  | ripemd160
deriving DecidableEq

def POp.bytes : POp → Bytes
  | .base o => o.bytes
  | .add => [0x93]
  | .ripemd160 => [0xa6]

/-- One opcode. `OP_ADD` adds two numbers and pushes the sum. `OP_RIPEMD160` replaces the top item
by `rip` of it. The rest is `stepOp`. -/
noncomputable def pstep (E : Env n Ty) (rip : Bytes → Bytes) : POp → State → Option State
  | .base o, st => stepOp E o st
  | .add, ⟨b :: a :: s, sep⟩ =>
      (E.numOf a).bind fun ka => (E.numOf b).map fun kb => ⟨E.ofNum (ka + kb) :: s, sep⟩
  | .ripemd160, ⟨a :: s, sep⟩ => some ⟨rip a :: s, sep⟩
  | _, _ => none

noncomputable def prun (E : Env n Ty) (rip : Bytes → Bytes) : List POp → State → Option State
  | [], st => some st
  | o :: os, st => (pstep E rip o st).bind (prun E rip os)

theorem prun_append (E : Env n Ty) (rip : Bytes → Bytes) (a b : List POp) (st : State) :
    prun E rip (a ++ b) st = (prun E rip a st).bind (prun E rip b) := by
  induction a generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, prun]
    cases pstep E rip o st with
    | none => rfl
    | some st' => simpa using ih st'

theorem prun_base (E : Env n Ty) (rip : Bytes → Bytes) (ops : List Op) (st : State) :
    prun E rip (ops.map POp.base) st = run E ops st := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, prun, pstep, run]
    cases stepOp E o st with
    | none => rfl
    | some st' => simpa using ih st'

/-! ### The picks -/

/-- `<i> OP_ADD`, left out for `i = 0`. -/
def addOps (i : ℕ) : List POp := if i = 0 then [] else [.base (.num i), .add]

/-- The first half of a pinned position: `<a> OP_PICK OP_ROLL <a + 2> OP_PICK OP_HASH160
OP_EQUALVERIFY`. The index is copied, not taken. -/
def half1 (a : ℕ) : List Op :=
  [.num a, .pick] ++ ([.roll] ++ [.num (a + 2), .pick, .hash160, .equalVerify])

/-- The tag: `<t> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY`. -/
def tagOps (t : ℕ) : List POp := [.base (.num t), .base .roll, .ripemd160, .base .equalVerify]

/-- The second half: `<a - 1> OP_ROLL [<i> OP_ADD] OP_ROLL <a + 3> OP_ROLL OP_RIPEMD160
OP_EQUALVERIFY`. -/
def half2 (a i : ℕ) : List POp :=
  [.base (.num (a - 1)), .base .roll] ++ (addOps i ++ ([.base .roll] ++ tagOps (a + 3)))

/-- A pinned position. -/
def pinPos (a i : ℕ) : List POp := (half1 a).map .base ++ half2 a i

/-- A position without a pin, as in `NoClamp.lean`. -/
def plainPos (a : ℕ) : List POp := (poolPickU a (a + 1)).map .base

/-- The picks from position `i` on, `r` of them, the script counting `m` commitments left: the
first `k` positions have pins. -/
def ppicks (k : ℕ) : ℕ → ℕ → ℕ → List POp
  | _, _, 0 => []
  | i, m, r + 1 =>
    (if i < k then pinPos (m + 4 * i) i else plainPos (m + 4 * i)) ++
      ppicks k (i + 1) (if i < k then m - 2 else m - 1) r

/-- How many commitments `r` positions from position `i` on take out: two at a pinned position,
one at another. -/
def pcnt (k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, r + 1 => (if i < k then 2 else 1) + pcnt k (i + 1) r

/-- **The entries the picks take, as a list of entries left.** From position `i`, with the entries
`left` in the order of the stack: the position's index `d` takes `left[d]`; at a pinned position the
entry that is then `i` places below, `(left.eraseIdx d)[d + i]`, is taken too. Returns the gates'
entries, the pins' entries and the entries left at the end. -/
def pinRun (k : ℕ) : ℕ → List Bytes → List ℕ → Option (List Bytes × List Bytes × List Bytes)
  | _, left, [] => some ([], [], left)
  | i, left, d :: ds =>
    match left[d]? with
    | none => none
    | some e =>
      if i < k then
        match (left.eraseIdx d)[d + i]? with
        | none => none
        | some c => (pinRun k (i + 1) ((left.eraseIdx d).eraseIdx (d + i)) ds).map
            fun x => (e :: x.1, c :: x.2.1, x.2.2)
      else (pinRun k (i + 1) (left.eraseIdx d) ds).map fun x => (e :: x.1, x.2.1, x.2.2)

theorem pcnt_succ (k i r : ℕ) : pcnt k i (r + 1) = (if i < k then 2 else 1) + pcnt k (i + 1) r :=
  rfl

/-- The witness without the index of each position and without the tags: `r` groups from position
`i` on. -/
def unPin (k : ℕ) : ℕ → ℕ → List Bytes → List Bytes
  | _, 0, w => w
  | i, r + 1, w => (w.drop 1).take 4 ++ unPin k (i + 1) r (w.drop (if i < k then 6 else 5))

/-- Where group `j` starts, counted from position `i`. -/
def pgrp (k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, j + 1 => (if i < k then 6 else 5) + pgrp k (i + 1) j

/-! ### One step at a time -/

theorem copy_from_any (E : Env n Ty) (a : ℕ) (ha : a < 2 ^ 31) (s : List Bytes) (sep : ℕ)
    (st' : State) (h : run E [Op.num a, Op.pick] ⟨s, sep⟩ = some st') :
    ∃ x, s[a]? = some x ∧ st' = ⟨x :: s, sep⟩ := by
  have hn := E.numOf_ofNum a ha
  cases hs : s[a]? with
  | none => simp [run, stepOp, hn, hs] at h
  | some x =>
    simp only [run, stepOp, hn, hs, Option.bind_some, Option.map_some, Option.some.injEq] at h
    exact ⟨x, rfl, h.symm⟩

theorem addOps_from_any (E : Env n Ty) (rip : Bytes → Bytes) (i : ℕ) (hi : i < 2 ^ 31)
    (z : Bytes) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : prun E rip (addOps i) ⟨z :: s, sep⟩ = some st') :
    (i = 0 ∧ st' = ⟨z :: s, sep⟩) ∨
      (i ≠ 0 ∧ ∃ kz, E.numOf z = some kz ∧ st' = ⟨E.ofNum (kz + i) :: s, sep⟩) := by
  unfold addOps at h
  by_cases h0 : i = 0
  · rw [if_pos h0] at h
    simp only [prun, Option.some.injEq] at h
    exact Or.inl ⟨h0, h.symm⟩
  · rw [if_neg h0] at h
    right
    refine ⟨h0, ?_⟩
    have hn := E.numOf_ofNum i hi
    cases hz : E.numOf z with
    | none => simp [prun, pstep, stepOp, hn, hz] at h
    | some kz =>
      simp only [prun, pstep, stepOp, hn, hz, Option.bind_some, Option.map_some,
        Option.some.injEq] at h
      exact ⟨kz, rfl, h.symm⟩

theorem tagOps_from_any (E : Env n Ty) (rip : Bytes → Bytes) (t : ℕ) (ht : t < 2 ^ 31)
    (ht1 : 1 ≤ t) (c : Bytes) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : prun E rip (tagOps t) ⟨c :: s, sep⟩ = some st') :
    ∃ y, s[t - 1]? = some y ∧ rip y = c ∧ st' = ⟨s.eraseIdx (t - 1), sep⟩ := by
  have hn := E.numOf_ofNum t ht
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  cases hs : s[t']? with
  | none => simp [tagOps, prun, pstep, stepOp, hn, hs] at h
  | some y =>
    simp only [tagOps, prun, pstep, stepOp, hn, List.getElem?_cons_succ, hs, Option.bind_some,
      Option.map_some, List.eraseIdx_cons_succ] at h
    by_cases hc : c = rip y
    · rw [if_pos hc] at h
      exact ⟨y, by simpa using hs, hc.symm, by simpa using (Option.some.inj h).symm⟩
    · rw [if_neg hc] at h
      exact absurd h (by simp)

theorem roll_top_from_any (E : Env n Ty) (rip : Bytes → Bytes) (z : Bytes) (s : List Bytes)
    (sep : ℕ) (st' : State) (h : prun E rip [.base .roll] ⟨z :: s, sep⟩ = some st') :
    ∃ kz c, E.numOf z = some kz ∧ s[kz]? = some c ∧ st' = ⟨c :: s.eraseIdx kz, sep⟩ := by
  have : prun E rip [.base .roll] ⟨z :: s, sep⟩ = run E [Op.roll] ⟨z :: s, sep⟩ := prun_base E rip [Op.roll] _
  rw [this] at h
  exact plainRoll_from_any E z s sep st' h

/-! ### The count: a pick takes at most one entry of the top part -/

/-- The first half of a pinned position, on `P ++ Y` with no number in `P`: `P` or `P` less one
entry is left on top. -/
theorem half1_keep (E : Env n Ty) (a : ℕ) (ha : a + 2 < 2 ^ 31) (P Y : List Bytes) (sep : ℕ)
    (st' : State) (h : run E (half1 a) ⟨P ++ Y, sep⟩ = some st') :
    ∃ P' Y', P'.Sublist P ∧ P.length ≤ P'.length + 1 ∧ st' = ⟨P' ++ Y', sep⟩ := by
  unfold half1 at h
  rw [run_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, -, rfl⟩ := copy_from_any E a (by omega) _ sep st1 h1
  rw [run_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ka, c, -, -, rfl⟩ := plainRoll_from_any E x _ sep st2 h3
  obtain ⟨H, -, -, rfl⟩ := test_from_any E (a + 2) (by omega) c _ sep st' h4
  rcases eraseIdx_app P Y ka with ⟨hlt, he⟩ | ⟨-, he⟩
  · refine ⟨P.eraseIdx ka, Y, List.eraseIdx_sublist _ _, ?_, by rw [he]⟩
    rw [List.length_eraseIdx, if_pos hlt]
    omega
  · exact ⟨P, _, List.Sublist.refl _, by omega, by rw [he]⟩

/-- The second half, on `P ++ Y` with no number in `P` and `P` no longer than `a + 2`: `P` or `P`
less one entry is left on top. The index is fetched from depth `a - 1`: if that is an entry of `P`,
it is no number and the run ends. The pin takes one item. The tag is fetched from depth `a + 3`,
under the pin's item: `P` is at most `a + 2` long, so the tag is no entry of `P`. -/
theorem half2_keep (E : Env n Ty) (rip : Bytes → Bytes) (a i : ℕ) (ha : a + 3 < 2 ^ 31)
    (hi : i < 2 ^ 31) (P Y : List Bytes) (hP : ∀ c ∈ P, E.numOf c = none)
    (hPa : P.length ≤ a + 2) (sep : ℕ) (st' : State)
    (h : prun E rip (half2 a i) ⟨P ++ Y, sep⟩ = some st') :
    ∃ P' Y', P'.Sublist P ∧ P.length ≤ P'.length + 1 ∧ st' = ⟨P' ++ Y', sep⟩ := by
  unfold half2 at h
  rw [prun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have h1' : run E [Op.num (a - 1), Op.roll] ⟨P ++ Y, sep⟩ = some st1 := by
    rw [← prun_base E rip]; exact h1
  obtain ⟨z, hz, rfl⟩ := fetch_from_any E (a - 1) (by omega) _ sep st1 h1'
  -- the fetched index is no entry of P: an entry of P is no number
  have hzY : P.length ≤ a - 1 := by
    by_contra hlt
    push_neg at hlt
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hz
    obtain rfl := Option.some.inj hz
    have hnone := hP _ (List.getElem_mem hlt)
    rw [prun_append] at h2
    obtain ⟨st3, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    rcases addOps_from_any E rip i hi _ _ sep st3 h3 with ⟨-, rfl⟩ | ⟨-, kz, hkz, -⟩
    · rw [prun_append] at h4
      obtain ⟨st5, h5, -⟩ := Option.bind_eq_some_iff.mp h4
      obtain ⟨kz, -, hkz, -⟩ := roll_top_from_any E rip _ _ sep st5 h5
      rw [hnone] at hkz
      exact absurd hkz (by simp)
    · rw [hnone] at hkz
      exact absurd hkz (by simp)
  have he : (P ++ Y).eraseIdx (a - 1) = P ++ Y.eraseIdx (a - 1 - P.length) :=
    List.eraseIdx_append_of_length_le hzY _
  rw [he] at h2
  rw [prun_append] at h2
  obtain ⟨st3, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  have hz' : ∃ z', st3 = ⟨z' :: (P ++ Y.eraseIdx (a - 1 - P.length)), sep⟩ := by
    rcases addOps_from_any E rip i hi _ _ sep st3 h3 with ⟨-, rfl⟩ | ⟨-, kz, -, rfl⟩
    · exact ⟨z, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨z', rfl⟩ := hz'
  rw [prun_append] at h4
  obtain ⟨st5, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
  obtain ⟨kz, c, -, -, rfl⟩ := roll_top_from_any E rip _ _ sep st5 h5
  obtain ⟨y, hy, -, rfl⟩ := tagOps_from_any E rip (a + 3) ha (by omega) c _ sep st' h6
  rw [show a + 3 - 1 = a + 2 by omega] at hy ⊢
  rcases eraseIdx_app P (Y.eraseIdx (a - 1 - P.length)) kz with ⟨hlt, he2⟩ | ⟨-, he2⟩
  · rw [he2] at hy ⊢
    have hl : (P.eraseIdx kz).length = P.length - 1 := by
      rw [List.length_eraseIdx, if_pos hlt]
    refine ⟨P.eraseIdx kz, (Y.eraseIdx (a - 1 - P.length)).eraseIdx (a + 2 - (P.eraseIdx kz).length),
      List.eraseIdx_sublist _ _, by omega, ?_⟩
    rw [List.eraseIdx_append_of_length_le (by omega)]
  · rw [he2] at hy ⊢
    refine ⟨P, ((Y.eraseIdx (a - 1 - P.length)).eraseIdx (kz - P.length)).eraseIdx (a + 2 - P.length),
      List.Sublist.refl _, by omega, ?_⟩
    rw [List.eraseIdx_append_of_length_le (by omega)]

/-- A pinned position takes at most two entries of `P`. -/
theorem pinPos_keep (E : Env n Ty) (rip : Bytes → Bytes) (a i : ℕ) (ha : a + 3 < 2 ^ 31)
    (hi : i < 2 ^ 31) (P Y : List Bytes) (hP : ∀ c ∈ P, E.numOf c = none)
    (hPa : P.length ≤ a + 2) (sep : ℕ) (st' : State)
    (h : prun E rip (pinPos a i) ⟨P ++ Y, sep⟩ = some st') :
    ∃ P' Y', P'.Sublist P ∧ P.length ≤ P'.length + 2 ∧ st' = ⟨P' ++ Y', sep⟩ := by
  unfold pinPos at h
  rw [prun_append, prun_base] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨P1, Y1, hs1, hl1, rfl⟩ := half1_keep E a (by omega) P Y sep st1 h1
  obtain ⟨P2, Y2, hs2, hl2, rfl⟩ := half2_keep E rip a i ha hi P1 Y1
    (fun c hc => hP c (hs1.subset hc)) (by have := hs1.length_le; omega) sep st' h2
  exact ⟨P2, Y2, hs2.trans hs1, by omega, rfl⟩

/-- **The count, for all picks.** From position `i` with the script counting `m` commitments,
on `P ++ Y` with no number in `P` and `P` at most `m + 2 i` long: the picks leave a part of `P` on
top, in order, shorter by at most what the script counts them to take. The invariant
`|P| ≤ m + 2 i` holds from the start, where `P` is the pool and `i = 0`, and is kept: `P` never
grows and `m + 2 i` never falls. It is what keeps every tag's fetch under `P`. -/
theorem ppicks_keep (E : Env n Ty) (rip : Bytes → Bytes) (k : ℕ) :
    ∀ (r i m : ℕ) (P Y : List Bytes) (sep : ℕ) (st' : State),
      m + 4 * (i + r) + 3 < 2 ^ 31 → (∀ c ∈ P, E.numOf c = none) → P.length ≤ m + 2 * i →
      prun E rip (ppicks k i m r) ⟨P ++ Y, sep⟩ = some st' →
      ∃ P' Y', P'.Sublist P ∧ P.length ≤ P'.length + pcnt k i r ∧ st' = ⟨P' ++ Y', sep⟩
  | 0, i, m, P, Y, sep, st', _, _, _, h => by
    simp only [ppicks, prun, Option.some.injEq] at h
    exact ⟨P, Y, List.Sublist.refl _, by simp [pcnt], h.symm⟩
  | r + 1, i, m, P, Y, sep, st', hb, hP, hPm, h => by
    simp only [ppicks] at h
    rw [prun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    by_cases hik : i < k
    · rw [if_pos hik] at h1 h2
      obtain ⟨P1, Y1, hs1, hl1, rfl⟩ := pinPos_keep E rip (m + 4 * i) i (by omega) (by omega)
        P Y hP (by omega) sep st1 h1
      obtain ⟨P2, Y2, hs2, hl2, rfl⟩ := ppicks_keep E rip k r (i + 1) (m - 2) P1 Y1 sep st'
        (by omega) (fun c hc => hP c (hs1.subset hc)) (by have := hs1.length_le; omega) h2
      exact ⟨P2, Y2, hs2.trans hs1, by rw [pcnt_succ, if_pos hik]; omega, rfl⟩
    · rw [if_neg hik] at h1 h2
      unfold plainPos at h1
      rw [prun_base] at h1
      obtain ⟨P1, Y1, hs1, hl1, rfl⟩ := npick_keep E (m + 4 * i) (m + 4 * i + 1) (by omega)
        (by omega) P Y hP sep st1 h1
      obtain ⟨P2, Y2, hs2, hl2, rfl⟩ := ppicks_keep E rip k r (i + 1) (m - 1) P1 Y1 sep st'
        (by omega) (fun c hc => hP c (hs1.subset hc)) (by have := hs1.length_le; omega) h2
      exact ⟨P2, Y2, hs2.trans hs1, by rw [pcnt_succ, if_neg hik]; omega, rfl⟩

/-! ### The honest path: every pick takes an entry of the pool -/

/-- **The first half of a pinned position, from the pool.** The pool of `m` entries is on top, then
`D`, the items of the gates already picked for, then `R`, which starts with this position's index.
The index is copied. If it names an entry of the pool, that entry is taken and the opening, the
third item of `R`, hashes to it; the index stays. If not, the pool is whole on top. -/
theorem half1_honest (E : Env n Ty) (a m : ℕ) (ha : a + 2 < 2 ^ 31) (pool D R : List Bytes)
    (hlen : pool.length = m) (hD : a = m + D.length) (sep : ℕ) (st' : State)
    (h : run E (half1 a) ⟨pool ++ (D ++ R), sep⟩ = some st') :
    ∃ x R1 d, R = x :: R1 ∧ E.numOf x = some d ∧
      ((d < m ∧ ∃ e H, pool[d]? = some e ∧ R1[1]? = some H ∧ E.hash160 H = e ∧
          st' = ⟨pool.eraseIdx d ++ (D ++ R), sep⟩) ∨
       (m ≤ d ∧ ∃ Y, st' = ⟨pool ++ Y, sep⟩)) := by
  unfold half1 at h
  rw [run_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, rfl⟩ := copy_from_any E a (by omega) _ sep st1 h1
  rw [run_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨d, c, hd, hc, rfl⟩ := plainRoll_from_any E x _ sep st2 h3
  obtain ⟨H, hH, hhash, rfl⟩ := test_from_any E (a + 2) (by omega) c _ sep st' h4
  have hpd : (pool ++ D).length = a := by simp [hlen, hD]
  obtain ⟨R1, rfl⟩ : ∃ R1, R = x :: R1 := by
    cases R with
    | nil =>
      rw [← List.append_assoc, List.append_nil, List.getElem?_eq_none (by omega)] at hx
      exact absurd hx (by simp)
    | cons x' R1 =>
      rw [← List.append_assoc, List.getElem?_append_right (by omega), hpd, Nat.sub_self] at hx
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      exact ⟨R1, by rw [hx]⟩
  refine ⟨x, R1, d, rfl, hd, ?_⟩
  by_cases hdm : d < m
  · left
    have hc' : pool[d]? = some c := by rwa [List.getElem?_append_left (by omega)] at hc
    have he : (pool ++ (D ++ x :: R1)).eraseIdx d = pool.eraseIdx d ++ (D ++ x :: R1) :=
      List.eraseIdx_append_of_lt_length (by omega) _
    rw [he] at hH ⊢
    have hlen2 : (c :: pool.eraseIdx d ++ D).length = a := by
      rw [List.length_append, List.length_cons, List.length_eraseIdx, if_pos (by omega)]
      omega
    have hH' : R1[1]? = some H := by
      rw [← List.cons_append, ← List.append_assoc, List.getElem?_append_right (by omega), hlen2,
        show a + 2 - a = 2 by omega] at hH
      simpa using hH
    exact ⟨hdm, c, H, hc', hH', hhash, rfl⟩
  · right
    refine ⟨by omega, (D ++ x :: R1).eraseIdx (d - m), ?_⟩
    rw [List.eraseIdx_append_of_length_le (by omega), hlen]

/-- **The second half, from the pool.** The pool of `m1` entries is on top, then `D`, then the
index `x` that the first half copied, a number `d`. The index is taken, `i` is added, and the item
at `d + i` is taken. If it is an entry of the pool, the fifth item under the index is the tag and
its `rip` is that entry. If not, the pool is whole on top. -/
theorem half2_honest (E : Env n Ty) (rip : Bytes → Bytes) (a i m1 : ℕ) (ha : a + 3 < 2 ^ 31)
    (hi : i < 2 ^ 31) (pool D R1 : List Bytes) (x : Bytes) (d : ℕ) (hx : E.numOf x = some d)
    (hdi : d + i < 2 ^ 31) (hlen : pool.length = m1) (hD : a = m1 + 1 + D.length) (sep : ℕ)
    (st' : State) (h : prun E rip (half2 a i) ⟨pool ++ (D ++ x :: R1), sep⟩ = some st') :
    (d + i < m1 ∧ ∃ c t, pool[d + i]? = some c ∧ R1[4]? = some t ∧ rip t = c ∧
        st' = ⟨pool.eraseIdx (d + i) ++ (D ++ R1.eraseIdx 4), sep⟩) ∨
      (m1 ≤ d + i ∧ ∃ Y, st' = ⟨pool ++ Y, sep⟩) := by
  unfold half2 at h
  rw [prun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have h1' : run E [Op.num (a - 1), Op.roll] ⟨pool ++ (D ++ x :: R1), sep⟩ = some st1 := by
    rw [← prun_base E rip]; exact h1
  obtain ⟨z, hz, rfl⟩ := fetch_from_any E (a - 1) (by omega) _ sep st1 h1'
  have hpd : (pool ++ D).length = a - 1 := by simp [hlen]; omega
  rw [← List.append_assoc, List.getElem?_append_right (by omega), hpd, Nat.sub_self] at hz
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
  subst hz
  have herase : (pool ++ (D ++ x :: R1)).eraseIdx (a - 1) = pool ++ (D ++ R1) := by
    rw [← List.append_assoc, List.eraseIdx_append_of_length_le (by omega), hpd, Nat.sub_self]
    simp
  rw [herase] at h2
  rw [prun_append] at h2
  obtain ⟨st3, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  have htop : ∃ z', E.numOf z' = some (d + i) ∧ st3 = ⟨z' :: (pool ++ (D ++ R1)), sep⟩ := by
    rcases addOps_from_any E rip i hi _ _ sep st3 h3 with ⟨rfl, rfl⟩ | ⟨-, kz, hkz, rfl⟩
    · exact ⟨x, hx, rfl⟩
    · rw [hx] at hkz
      obtain rfl := Option.some.inj hkz
      exact ⟨_, E.numOf_ofNum _ hdi, rfl⟩
  obtain ⟨z', hz', rfl⟩ := htop
  rw [prun_append] at h4
  obtain ⟨st5, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
  obtain ⟨kz, c, hkz, hc, rfl⟩ := roll_top_from_any E rip _ _ sep st5 h5
  rw [hz'] at hkz
  obtain rfl := Option.some.inj hkz
  obtain ⟨t, ht, hrip, rfl⟩ := tagOps_from_any E rip (a + 3) ha (by omega) c _ sep st' h6
  rw [show a + 3 - 1 = a + 2 by omega] at ht ⊢
  by_cases hj : d + i < m1
  · left
    have hc' : pool[d + i]? = some c := by rwa [List.getElem?_append_left (by omega)] at hc
    have he : (pool ++ (D ++ R1)).eraseIdx (d + i) = pool.eraseIdx (d + i) ++ (D ++ R1) :=
      List.eraseIdx_append_of_lt_length (by omega) _
    have hl : (pool.eraseIdx (d + i) ++ D).length = a - 2 := by
      rw [List.length_append, List.length_eraseIdx, if_pos (by omega)]
      omega
    rw [he] at ht ⊢
    rw [← List.append_assoc, List.getElem?_append_right (by omega), hl,
      show a + 2 - (a - 2) = 4 by omega] at ht
    refine ⟨hj, c, t, hc', ht, hrip, ?_⟩
    rw [← List.append_assoc, List.eraseIdx_append_of_length_le (by omega), hl,
      show a + 2 - (a - 2) = 4 by omega, List.append_assoc]
  · right
    refine ⟨by omega, (((D ++ R1)).eraseIdx (d + i - m1)).eraseIdx (a + 2 - m1), ?_⟩
    rw [List.eraseIdx_append_of_length_le (by omega), hlen, List.eraseIdx_append_of_length_le
      (by simp [hlen]; omega)]
    simp [hlen]

/-- **A pinned position, from the pool.** Either both picks took entries of the pool: the index
`x` names the gate's entry `e = pool[d]`, the opening `H` hashes to it, the entry `c` that is then
`i` places below is taken, and the tag `t` is its `rip` preimage; the items left are the gate's
four, in order. Or at least `m - 1` entries of the pool are left on top. -/
theorem pinPos_honest (E : Env n Ty) (rip : Bytes → Bytes) (a i m : ℕ) (ha : a + 3 < 2 ^ 31)
    (hi : i < 2 ^ 31) (hmi : m + i < 2 ^ 31) (pool D R : List Bytes)
    (hnum : ∀ c ∈ pool, E.numOf c = none) (hlen : pool.length = m) (hD : a = m + D.length)
    (sep : ℕ) (st' : State) (h : prun E rip (pinPos a i) ⟨pool ++ (D ++ R), sep⟩ = some st') :
    (∃ x B H A T t R' d e c, R = x :: B :: H :: A :: T :: t :: R' ∧ E.numOf x = some d ∧
        pool[d]? = some e ∧ (pool.eraseIdx d)[d + i]? = some c ∧
        E.hash160 H = e ∧ rip t = c ∧
        st' = ⟨(pool.eraseIdx d).eraseIdx (d + i) ++ (D ++ (B :: H :: A :: T :: R')), sep⟩) ∨
      (∃ P Y, P.Sublist pool ∧ m + 1 ≤ P.length + 2 ∧ st' = ⟨P ++ Y, sep⟩) := by
  unfold pinPos at h
  rw [prun_append, prun_base] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, R1, d, rfl, hd, hcase⟩ := half1_honest E a m (by omega) pool D R hlen hD sep st1 h1
  rcases hcase with ⟨hdm, e, H, he, hH, hhash, rfl⟩ | ⟨-, Y, rfl⟩
  · have hl1 : (pool.eraseIdx d).length = m - 1 := by
      rw [List.length_eraseIdx, if_pos (by omega)]
      omega
    rcases half2_honest E rip a i (m - 1) ha hi (pool.eraseIdx d) D R1 x d hd (by omega) hl1
        (by omega) sep st' h2 with ⟨hj, c, t, hc, ht, hrip, rfl⟩ | ⟨-, Y, rfl⟩
    · left
      obtain ⟨B, H', A, T, t', R', rfl⟩ : ∃ B H' A T t' R', R1 = B :: H' :: A :: T :: t' :: R' := by
        match R1, ht with
        | B :: H' :: A :: T :: t' :: R', _ => exact ⟨B, H', A, T, t', R', rfl⟩
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hH ht
      subst hH ht
      exact ⟨x, B, _, A, T, _, R', d, e, c, rfl, hd, he, hc, hhash, hrip, by simp⟩
    · right
      exact ⟨pool.eraseIdx d, Y, List.eraseIdx_sublist _ _, by omega, rfl⟩
  · right
    obtain ⟨P', Y', hs, hl, rfl⟩ := half2_keep E rip a i ha hi pool Y hnum (by omega) sep st' h2
    exact ⟨P', Y', hs, by omega, rfl⟩

/-- **All picks, from the pool.** From position `i`, the script counting `m` commitments, with the
pool of `m` entries on top, then `D`, the `4 i` items of the gates already picked for, then `R`.
Either every pick took an entry of the pool: then the indexes, read as numbers, are the `ds` of a
run of `pinRun` on the pool; the opening of group `j` of `R` hashes to the `j`-th gate entry; at a
pinned position the tag of group `j` has the `j`-th pin entry as its `rip`; and what is left is the
pool's rest, `D` and `R` without indexes and tags. Or some pick took an item from under the pool,
and the top part is at least one entry longer than the script counts. -/
theorem ppicks_from_any (E : Env n Ty) (rip : Bytes → Bytes) (k : ℕ) :
    ∀ (r i m : ℕ) (pool D R : List Bytes) (sep : ℕ) (st' : State),
      (∀ c ∈ pool, E.numOf c = none) → pool.length = m → D.length = 4 * i →
      m + 4 * (i + r) + 3 < 2 ^ 31 →
      prun E rip (ppicks k i m r) ⟨pool ++ (D ++ R), sep⟩ = some st' →
      (∃ ds gE pE left, ds.length = r ∧ pinRun k i pool ds = some (gE, pE, left) ∧
        (∀ j, j < r → ∃ x, R[pgrp k i j]? = some x ∧ E.numOf x = ds[j]?) ∧
        (∀ j, j < r → ∃ H, R[pgrp k i j + 2]? = some H ∧ gE[j]? = some (E.hash160 H)) ∧
        (∀ j, j < r → i + j < k → ∃ t, R[pgrp k i j + 5]? = some t ∧ pE[j]? = some (rip t)) ∧
        st' = ⟨left ++ (D ++ unPin k i r R), sep⟩) ∨
      (∃ P Y, P.Sublist pool ∧ m + 1 ≤ P.length + pcnt k i r ∧ st' = ⟨P ++ Y, sep⟩)
  | 0, i, m, pool, D, R, sep, st', _, _, _, _, h => by
    simp only [ppicks, prun, Option.some.injEq] at h
    exact Or.inl ⟨[], [], [], pool, rfl, rfl, by simp, by simp, by simp, by rw [← h]; rfl⟩
  | r + 1, i, m, pool, D, R, sep, st', hnum, hlen, hD, hb, h => by
    simp only [ppicks] at h
    rw [prun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    by_cases hik : i < k
    · rw [if_pos hik] at h1 h2
      rcases pinPos_honest E rip (m + 4 * i) i m (by omega) (by omega) (by omega) pool D R hnum
          hlen (by omega) sep st1 h1 with
        ⟨x, B, H, A, T, t, R', d, e, c, rfl, hd, he, hc, hhash, hrip, rfl⟩ | ⟨P, Y, hs, hl, rfl⟩
      · have hdm : d < m := by
          have := (List.getElem?_eq_some_iff.mp he).1
          omega
        have hcm : d + i < m - 1 := by
          have := (List.getElem?_eq_some_iff.mp hc).1
          rw [List.length_eraseIdx, if_pos (by omega)] at this
          omega
        have hl2 : ((pool.eraseIdx d).eraseIdx (d + i)).length = m - 2 := by
          rw [List.length_eraseIdx, if_pos (by rw [List.length_eraseIdx, if_pos (by omega)]; omega),
            List.length_eraseIdx, if_pos (by omega)]
          omega
        have hst : (pool.eraseIdx d).eraseIdx (d + i) ++ (D ++ (B :: H :: A :: T :: R')) =
            (pool.eraseIdx d).eraseIdx (d + i) ++ ((D ++ [B, H, A, T]) ++ R') := by simp
        rw [hst] at h2
        rcases ppicks_from_any E rip k r (i + 1) (m - 2) _ (D ++ [B, H, A, T]) R' sep st'
            (fun c' hc' => hnum c' (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hc'))) hl2
            (by simp [hD]; omega) (by omega) h2 with
          ⟨ds, gE, pE, left, hds, hrun, hidx, hgate, hpin, rfl⟩ | ⟨P, Y, hs, hl, rfl⟩
        · refine Or.inl ⟨d :: ds, e :: gE, c :: pE, left, by simp [hds], ?_, ?_, ?_, ?_, ?_⟩
          · simp [pinRun, he, hik, hc, hrun]
          · intro j hj
            cases j with
            | zero => exact ⟨x, by simp [pgrp], by simpa using hd⟩
            | succ j =>
              obtain ⟨x', hx', hn⟩ := hidx j (by omega)
              refine ⟨x', ?_, by simpa using hn⟩
              have e2 : pgrp k i (j + 1) = pgrp k (i + 1) j + 6 := by
                simp only [pgrp, if_pos hik]; omega
              rw [e2]
              simpa using hx'
          · intro j hj
            cases j with
            | zero => exact ⟨H, by simp [pgrp], by simp [hhash]⟩
            | succ j =>
              obtain ⟨H', hH', hg⟩ := hgate j (by omega)
              refine ⟨H', ?_, by simpa using hg⟩
              have e2 : pgrp k i (j + 1) + 2 = (pgrp k (i + 1) j + 2) + 6 := by
                simp only [pgrp, if_pos hik]; omega
              rw [e2]
              simpa using hH'
          · intro j hj hjk
            cases j with
            | zero => exact ⟨t, by simp [pgrp], by simp [hrip]⟩
            | succ j =>
              obtain ⟨t', ht', hp⟩ := hpin j (by omega) (by omega)
              refine ⟨t', ?_, by simpa using hp⟩
              have e2 : pgrp k i (j + 1) + 5 = (pgrp k (i + 1) j + 5) + 6 := by
                simp only [pgrp, if_pos hik]; omega
              rw [e2]
              simpa using ht'
          · simp [unPin, hik]
        · refine Or.inr ⟨P, Y, hs.trans ((List.eraseIdx_sublist _ _).trans
            (List.eraseIdx_sublist _ _)), by rw [pcnt_succ, if_pos hik]; omega, rfl⟩
      · obtain ⟨P', Y', hs', hl', rfl⟩ := ppicks_keep E rip k r (i + 1) (m - 2) P Y sep st'
          (by omega) (fun c hc => hnum c (hs.subset hc)) (by have := hs.length_le; omega) h2
        exact Or.inr ⟨P', Y', hs'.trans hs, by rw [pcnt_succ, if_pos hik]; omega, rfl⟩
    · rw [if_neg hik] at h1 h2
      unfold plainPos at h1
      rw [prun_base] at h1
      obtain ⟨x, R1, d, rfl, hd, hcase⟩ :=
        npick_from_any E (m + 4 * i) m (by omega) pool D R hlen (by omega) sep st1 h1
      rcases hcase with ⟨hdm, e, H, he, hH, hhash, rfl⟩ | ⟨-, Y, rfl⟩
      · have hl1 : (pool.eraseIdx d).length = m - 1 := by
          rw [List.length_eraseIdx, if_pos (by omega)]
          omega
        cases r with
        | zero =>
          simp only [ppicks, prun, Option.some.injEq] at h2
          subst h2
          refine Or.inl ⟨[d], [e], [], pool.eraseIdx d, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · simp [pinRun, he, hik]
          · intro j hj
            obtain rfl : j = 0 := by omega
            exact ⟨x, by simp [pgrp], by simpa using hd⟩
          · intro j hj
            obtain rfl : j = 0 := by omega
            exact ⟨H, by simpa [pgrp] using hH, by simp [hhash]⟩
          · intro j hj hjk
            omega
          · simp [unPin, hik]
        | succ r =>
          by_cases hR1 : 4 ≤ R1.length
          · have hst : pool.eraseIdx d ++ (D ++ R1) =
                pool.eraseIdx d ++ ((D ++ R1.take 4) ++ R1.drop 4) := by
              rw [List.append_assoc, List.take_append_drop]
            rw [hst] at h2
            rcases ppicks_from_any E rip k (r + 1) (i + 1) (m - 1) (pool.eraseIdx d)
                (D ++ R1.take 4) (R1.drop 4) sep st'
                (fun c' hc' => hnum c' (List.mem_of_mem_eraseIdx hc')) hl1
                (by simp [hD, List.length_take]; omega) (by omega) h2 with
              ⟨ds, gE, pE, left, hds, hrun, hidx, hgate, hpin, rfl⟩ | ⟨P, Y, hs, hl, rfl⟩
            · refine Or.inl ⟨d :: ds, e :: gE, pE, left, by simp [hds], ?_, ?_, ?_, ?_, ?_⟩
              · simp [pinRun, he, hik, hrun]
              · intro j hj
                cases j with
                | zero => exact ⟨x, by simp [pgrp], by simpa using hd⟩
                | succ j =>
                  obtain ⟨x', hx', hn⟩ := hidx j (by omega)
                  refine ⟨x', ?_, by simpa using hn⟩
                  rw [List.getElem?_drop] at hx'
                  have e2 : pgrp k i (j + 1) = (4 + pgrp k (i + 1) j) + 1 := by
                    simp only [pgrp, if_neg hik]; omega
                  rw [e2, List.getElem?_cons_succ]
                  exact hx'
              · intro j hj
                cases j with
                | zero => exact ⟨H, by simpa [pgrp] using hH, by simp [hhash]⟩
                | succ j =>
                  obtain ⟨H', hH', hg⟩ := hgate j (by omega)
                  refine ⟨H', ?_, by simpa using hg⟩
                  rw [List.getElem?_drop] at hH'
                  have e2 : pgrp k i (j + 1) + 2 = (4 + (pgrp k (i + 1) j + 2)) + 1 := by
                    simp only [pgrp, if_neg hik]; omega
                  rw [e2, List.getElem?_cons_succ]
                  exact hH'
              · intro j hj hjk
                omega
              · simp [unPin, hik, List.append_assoc]
            · exact Or.inr ⟨P, Y, hs.trans (List.eraseIdx_sublist _ _),
                by rw [pcnt_succ, if_neg hik]; omega, rfl⟩
          · exfalso
            simp only [ppicks, if_neg (show ¬ i + 1 < k by omega)] at h2
            rw [prun_append] at h2
            obtain ⟨st3, h3, -⟩ := Option.bind_eq_some_iff.mp h2
            unfold plainPos poolPickU at h3
            rw [prun_base, run_append] at h3
            obtain ⟨st4, h4, -⟩ := Option.bind_eq_some_iff.mp h3
            obtain ⟨y, hy, -⟩ := fetch_from_any E (m - 1 + 4 * (i + 1)) (by omega) _ sep st4 h4
            have hl : (pool.eraseIdx d ++ (D ++ R1)).length ≤ m - 1 + 4 * (i + 1) := by
              simp only [List.length_append, hl1, hD]
              omega
            rw [List.getElem?_eq_none hl] at hy
            exact absurd hy (by simp)
      · obtain ⟨P', Y', hs', hl', rfl⟩ := ppicks_keep E rip k r (i + 1) (m - 1) pool Y sep st'
          (by omega) hnum (by omega) h2
        exact Or.inr ⟨P', Y', hs', by rw [pcnt_succ, if_neg hik]; omega, rfl⟩

/-! ### What `pinRun` takes, and the witness rebuilt -/

/-- The entries taken and the entries left are together the entries that were there. -/
theorem pinRun_perm (k : ℕ) : ∀ (ds : List ℕ) (i : ℕ) (left gE pE rest : List Bytes),
    pinRun k i left ds = some (gE, pE, rest) → (gE ++ pE ++ rest).Perm left
  | [], i, left, gE, pE, rest, h => by
    simp only [pinRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | d :: ds, i, left, gE, pE, rest, h => by
    simp only [pinRun] at h
    cases he : left[d]? with
    | none => rw [he] at h; exact absurd h (by simp)
    | some e =>
      rw [he] at h
      dsimp only at h
      have hd : d < left.length := (List.getElem?_eq_some_iff.mp he).1
      have hpe : (e :: left.eraseIdx d).Perm left := by
        have := List.getElem_cons_eraseIdx_perm hd
        rwa [(List.getElem?_eq_some_iff.mp he).2] at this
      by_cases hik : i < k
      · rw [if_pos hik] at h
        cases hc : (left.eraseIdx d)[d + i]? with
        | none => rw [hc] at h; exact absurd h (by simp)
        | some c =>
          rw [hc] at h
          obtain ⟨⟨g', p', r'⟩, hrun, hx⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          have ih := pinRun_perm k ds (i + 1) _ g' p' r' hrun
          have hci : d + i < (left.eraseIdx d).length := (List.getElem?_eq_some_iff.mp hc).1
          have hpc : (c :: (left.eraseIdx d).eraseIdx (d + i)).Perm (left.eraseIdx d) := by
            have := List.getElem_cons_eraseIdx_perm hci
            rwa [(List.getElem?_eq_some_iff.mp hc).2] at this
          have h1 : (e :: g' ++ c :: p' ++ r').Perm (e :: c :: (g' ++ p' ++ r')) := by
            simp only [List.cons_append, List.append_assoc]
            refine List.Perm.cons e ?_
            exact List.perm_middle.trans (List.Perm.refl _)
          exact h1.trans ((List.Perm.cons e ((List.Perm.cons c ih).trans hpc)).trans hpe)
      · rw [if_neg hik] at h
        obtain ⟨⟨g', p', r'⟩, hrun, hx⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        have ih := pinRun_perm k ds (i + 1) _ g' p' r' hrun
        simpa using (List.Perm.cons e ih).trans hpe

/-- `pinRun` gives one gate entry for each index, and one pin entry for each pinned position. -/
theorem pinRun_length (k : ℕ) : ∀ (ds : List ℕ) (i : ℕ) (left gE pE rest : List Bytes),
    pinRun k i left ds = some (gE, pE, rest) →
      gE.length = ds.length ∧ pE.length = min k (i + ds.length) - min k i
  | [], i, left, gE, pE, rest, h => by
    simp only [pinRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | d :: ds, i, left, gE, pE, rest, h => by
    simp only [pinRun] at h
    cases he : left[d]? with
    | none => rw [he] at h; exact absurd h (by simp)
    | some e =>
      rw [he] at h
      dsimp only at h
      by_cases hik : i < k
      · rw [if_pos hik] at h
        cases hc : (left.eraseIdx d)[d + i]? with
        | none => rw [hc] at h; exact absurd h (by simp)
        | some c =>
          rw [hc] at h
          obtain ⟨⟨g', p', r'⟩, hrun, hx⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          obtain ⟨h1, h2⟩ := pinRun_length k ds (i + 1) _ g' p' r' hrun
          simp only [List.length_cons, h1, h2, true_and]
          omega
      · rw [if_neg hik] at h
        obtain ⟨⟨g', p', r'⟩, hrun, hx⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        obtain ⟨h1, h2⟩ := pinRun_length k ds (i + 1) _ g' p' r' hrun
        simp only [List.length_cons, h1, h2, true_and]
        omega

theorem pcnt_eq (k : ℕ) : ∀ r i, pcnt k i r = r + (min k (i + r) - min k i)
  | 0, i => by simp [pcnt]
  | r + 1, i => by
    rw [pcnt_succ, pcnt_eq k r (i + 1)]
    split_ifs <;> omega

theorem unPin_nil (k : ℕ) : ∀ i r, unPin k i r [] = []
  | _, 0 => rfl
  | i, r + 1 => by simp [unPin, unPin_nil k (i + 1) r]

/-- The items of the gates with, for each position, its index in front and, at a pinned position,
its tag after `T`, as the builder lays them out, the first position's on top. -/
def pflat (k : ℕ) : ℕ → List Bytes → List Bytes → List PRead → List Bytes
  | i, a :: ix, ts, r :: rs =>
    if i < k then
      match ts with
      | t :: ts' => [a, r.B, r.H, r.A, r.T, t] ++ pflat k (i + 1) ix ts' rs
      | [] => []
    else [a, r.B, r.H, r.A, r.T] ++ pflat k (i + 1) ix ts rs
  | _, _, _, _ => []

/-- **The witness, rebuilt.** If the witness without its indexes and tags is the gates' items and a
last item, the witness is those items with an index in front of each position and a tag at each
pinned one. -/
theorem unPin_rebuild (k : ℕ) : ∀ (rs : List PRead) (i : ℕ) (w : List Bytes) (last : Bytes),
    unPin k i rs.length w = flat rs ++ [last] →
      ∃ idx ts, idx.length = rs.length ∧ ts.length = min k (i + rs.length) - min k i ∧
        w = pflat k i idx ts rs ++ [last]
  | [], i, w, last, h => ⟨[], [], rfl, by simp, by simpa [unPin, pflat] using h⟩
  | r :: rs, i, w, last, h => by
    simp only [List.length_cons, unPin] at h
    have hlong : (if i < k then 6 else 5) ≤ w.length := by
      by_contra hs
      push_neg at hs
      have hd0 : w.drop (if i < k then 6 else 5) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd0, unPin_nil] at h
      have := congrArg List.length h
      simp only [List.append_nil, List.length_take, List.length_drop, flat, List.flatMap_cons,
        List.length_append, List.length_cons, List.length_nil] at this
      split_ifs at hs <;> omega
    by_cases hik : i < k
    · rw [if_pos hik] at h hlong
      match w, hlong, h with
      | a :: B :: H :: A :: T :: t :: w', _, h =>
        simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, flat,
          List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, h'⟩ := h
        obtain ⟨idx, ts, hl, hts, rfl⟩ := unPin_rebuild k rs (i + 1) w' last (by simpa [flat] using h')
        refine ⟨a :: idx, t :: ts, by simp [hl], by simp [hts]; omega, ?_⟩
        simp [pflat, hik]
    · rw [if_neg hik] at h hlong
      match w, hlong, h with
      | a :: B :: H :: A :: T :: w', _, h =>
        simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, flat,
          List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, h'⟩ := h
        obtain ⟨idx, ts, hl, hts, rfl⟩ := unPin_rebuild k rs (i + 1) w' last (by simpa [flat] using h')
        refine ⟨a :: idx, ts, by simp [hl], by rw [hts]; omega, ?_⟩
        simp [pflat, hik]

/-- In the witness of `pflat`, group `j` starts at `pgrp k i j`: there stand the index, the
opening two places further, and at a pinned position the tag five places further. -/
theorem pflat_at (k : ℕ) : ∀ (rs : List PRead) (i : ℕ) (idx ts : List Bytes) (t : List Bytes) (j : ℕ)
    (r : PRead), idx.length = rs.length → ts.length = min k (i + rs.length) - min k i →
    rs[j]? = some r →
      (pflat k i idx ts rs ++ t)[pgrp k i j]? = idx[j]? ∧
      (pflat k i idx ts rs ++ t)[pgrp k i j + 2]? = some r.H ∧
      (i + j < k → (pflat k i idx ts rs ++ t)[pgrp k i j + 5]? = ts[j]?)
  | [], _, _, _, _, _, _, _, _, h => by simp at h
  | r0 :: rs, i, idx, ts, t, j, r, hl, hts, h => by
    match idx, hl with
    | a :: idx', hl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      by_cases hik : i < k
      · match ts, hts with
        | [], hts => simp at hts; omega
        | t0 :: ts', hts =>
          simp only [List.length_cons] at hts
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            simp [pflat, hik, pgrp]
          | succ j =>
            simp only [List.getElem?_cons_succ] at h
            obtain ⟨h1, h2, h3⟩ := pflat_at k rs (i + 1) idx' ts' t j r hl (by omega) h
            have e0 : pgrp k i (j + 1) = pgrp k (i + 1) j + 6 := by simp only [pgrp, if_pos hik]; omega
            simp only [pflat, if_pos hik, e0, List.cons_append, List.nil_append,
              List.getElem?_cons_succ] at h1 h2 h3 ⊢
            refine ⟨by simpa using h1, by simpa [show pgrp k (i + 1) j + 6 + 2 = pgrp k (i + 1) j + 2 + 6 by omega] using h2, ?_⟩
            intro hj
            simpa [show pgrp k (i + 1) j + 6 + 5 = pgrp k (i + 1) j + 5 + 6 by omega] using h3 (by omega)
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          refine ⟨by simp [pflat, hik, pgrp], by simp [pflat, hik, pgrp], fun hj => by omega⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at h
          obtain ⟨h1, h2, -⟩ := pflat_at k rs (i + 1) idx' ts t j r hl (by omega) h
          have e0 : pgrp k i (j + 1) = pgrp k (i + 1) j + 5 := by simp only [pgrp, if_neg hik]; omega
          simp only [pflat, if_neg hik, e0, List.cons_append, List.nil_append,
            List.getElem?_cons_succ] at h1 h2 ⊢
          refine ⟨by simpa using h1, by simpa [show pgrp k (i + 1) j + 5 + 2 = pgrp k (i + 1) j + 2 + 5 by omega] using h2, fun hj => by omega⟩

/-! ### The lock with pins -/

/-- The lock with pins: its pool in the order in which the script pushes it, `C_n` first, the
number of pinned positions, the gates and the fresh key. -/
structure PinLock where
  pool : List Bytes
  k : ℕ
  gates : List PGate
  fresh : Bytes

/-- The pushes, the picks and the pins, and the drops of the `N - h - k` commitments left. -/
def PinLock.prefixOps (L : PinLock) : List POp :=
  L.pool.map (fun c => POp.base (.push c)) ++ (ppicks L.k 0 L.pool.length L.gates.length ++
    (dropOps (L.pool.length - L.gates.length - L.k)).map POp.base)

/-- The gates and the end, as in `NoClamp.lean`. -/
def PinLock.rest (L : PinLock) : Prog :=
  pgatesProg L.gates ++ opsProg ((tailOps Pad.none L.fresh).map XOp.base)

def PinLock.prefixBytes (L : PinLock) : Bytes := L.prefixOps.flatMap POp.bytes

/-- The byte at which the first gate starts. -/
def PinLock.gatesOff (L : PinLock) : ℕ := L.prefixBytes.length

def PinLock.bytes (L : PinLock) : Bytes := L.prefixBytes ++ L.rest.bytes

/-- At most as many pins as gates, at least `h + k` commitments, and the numbers of the script
below 2^31. -/
def PinLock.Valid (L : PinLock) : Prop :=
  L.k ≤ L.gates.length ∧ L.gates.length + L.k ≤ L.pool.length ∧
    L.pool.length + 4 * L.gates.length + 3 < 2 ^ 31 ∧ ∀ g ∈ L.gates, g.cap < 2 ^ 31

/-- The lock accepts a witness: the picks run, then the gates and the end from the byte where they
start, and exactly one true item is left. The picks have no separator, so the script code starts
at byte 0 when the gates begin. -/
def PinLockAccepts (E : Env n Ty) (rip : Bytes → Bytes) (L : PinLock) (w : List Bytes) : Prop :=
  ∃ s1, prun E rip L.prefixOps ⟨w, 0⟩ = some s1 ∧
    ∃ x alt sep, xrun E L.rest L.gatesOff ⟨s1.stack, [], s1.sep⟩ = some ⟨[x], alt, sep⟩ ∧
      E.truthy x = true

/-- **Claim 1: the lock with pins, from any witness.** No commitment reads as a number (`hnum`,
contract 4 for 20 bytes) and none parses as a key (`hkey`, contract 5). If the lock accepts a
witness, it is for each position an index, the gate's items and, at a pinned position, a tag; and
one last item. Then:

* the indexes, read as numbers, are the `ds` of a run of `pinRun` on the pool in the order of the
  stack: position `j` takes the `j`-th gate entry, the hash of its opening, and pinned position
  `j` takes the entry that is then `j` places below, the `rip` of its tag;
* the gates' entries, the pins' entries and some rest are a rearrangement of the pool, so the
  `h + k` entries taken are pairwise different entries of the pool;
* every gate's conditions hold, and the last item verifies under the fresh key. -/
theorem pinlock_sound (E : Env n Ty) (rip : Bytes → Bytes) (L : PinLock) (hL : L.Valid)
    (hnum : ∀ c ∈ L.pool, E.numOf c = none) (hkey : ∀ c ∈ L.pool, E.parseKey c = none)
    (w : List Bytes) (hacc : PinLockAccepts E rip L w) :
    ∃ idx tags ds rs last left sepEnd, w = pflat L.k 0 idx tags rs ++ [last] ∧
      idx.length = L.gates.length ∧ tags.length = L.k ∧
      List.Forall₂ (fun x d => E.numOf x = some d) idx ds ∧
      pinRun L.k 0 L.pool.reverse ds =
        some (rs.map fun r => E.hash160 r.H, tags.map rip, left) ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  obtain ⟨hkh, hhk, hb, hcaps⟩ := hL
  obtain ⟨s1, hs1, x, alt, sep, hrun, hx⟩ := hacc
  unfold PinLock.prefixOps at hs1
  rw [prun_append] at hs1
  have hpush : L.pool.map (fun c => POp.base (.push c)) = (L.pool.map Op.push).map POp.base := by
    simp
  rw [hpush, prun_base, run_pushes, Option.bind_some, prun_append] at hs1
  obtain ⟨s2, hp, hd⟩ := Option.bind_eq_some_iff.mp hs1
  have hp' : prun E rip (ppicks L.k 0 L.pool.length L.gates.length)
      ⟨L.pool.reverse ++ ([] ++ w), 0⟩ = some s2 := by simpa using hp
  have hcnt : pcnt L.k 0 L.gates.length = L.gates.length + L.k := by
    rw [pcnt_eq]; simp; omega
  rw [prun_base] at hd
  unfold PinLock.rest at hrun
  rcases ppicks_from_any E rip L.k L.gates.length 0 L.pool.length L.pool.reverse [] w 0 s2
      (fun c hc => hnum c (List.mem_reverse.mp hc)) (by simp) (by simp) (by omega) hp' with
    ⟨ds, gE, pE, left, hds, hpr, hidx, hgate, hpin, rfl⟩ | ⟨P, Y, hsub, hPl, rfl⟩
  · -- every pick took an entry of the pool
    have hperm := pinRun_perm L.k ds 0 _ gE pE left hpr
    obtain ⟨hgl, hpl⟩ := pinRun_length L.k ds 0 _ gE pE left hpr
    have hleft : left.length = L.pool.length - L.gates.length - L.k := by
      have := hperm.length_eq
      simp only [List.length_append, List.length_reverse] at this
      rw [hds] at hgl hpl
      simp at hpl
      omega
    simp only [List.nil_append] at hd
    rw [← hleft, run_dropOps] at hd
    obtain rfl := Option.some.inj hd
    rw [xrun_append] at hrun
    obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨rs, rest, hstack, hgates, hst2⟩ := pgates_sound E L.gates _ _ st2 hcaps h3
    rw [xrun_opsProg, xrunOps_base] at h4
    obtain ⟨s5, hs5, h5⟩ := Option.map_eq_some_iff.mp h4
    obtain ⟨s5stack, s5sep⟩ := s5
    simp only [XState.mk.injEq] at h5
    obtain ⟨rfl, -, rfl⟩ := h5
    obtain ⟨last, hlast, hcheck⟩ := tail_from_any E Pad.none L.fresh st2.stack st2.sep x _ hs5 hx
    have hrest : rest = [last] := by
      rw [hst2] at hlast
      exact hlast
    subst hrest
    have hlen := hgates.length
    obtain ⟨idx, tags, hidxl, htagl, hw⟩ :=
      unPin_rebuild L.k rs 0 w last (by rw [hlen]; exact hstack)
    have htagl' : tags.length = L.k := by rw [htagl]; simp; omega
    -- the gates' entries are the hashes of the openings, the pins' entries the rip of the tags
    have hg : gE = rs.map fun r => E.hash160 r.H := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < L.gates.length
      · obtain ⟨H, hH, hgj⟩ := hgate j hj
        have hrj : j < rs.length := by omega
        have hr := List.getElem?_eq_getElem hrj
        obtain ⟨-, h2, -⟩ := pflat_at L.k rs 0 idx tags [last] j rs[j] hidxl htagl hr
        rw [← hw, hH] at h2
        obtain rfl := Option.some.inj h2
        rw [hgj, List.getElem?_map, hr]
        rfl
      · rw [List.getElem?_eq_none (by rw [hgl]; omega), List.getElem?_eq_none (by simp; omega)]
    have hpE : pE = tags.map rip := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < L.k
      · obtain ⟨t, ht, hpj⟩ := hpin j (by omega) (by omega)
        have hrj : j < rs.length := by omega
        obtain ⟨-, -, h3⟩ := pflat_at L.k rs 0 idx tags [last] j rs[j] hidxl htagl
          (List.getElem?_eq_getElem hrj)
        rw [← hw, ht] at h3
        rw [hpj, List.getElem?_map, ← h3 (by omega)]
        rfl
      · rw [List.getElem?_eq_none (by rw [hpl, hds]; simp; omega),
          List.getElem?_eq_none (by simp; omega)]
    have hfor : List.Forall₂ (fun x d => E.numOf x = some d) idx ds := by
      rw [List.forall₂_iff_get]
      refine ⟨by omega, fun j h1 h2 => ?_⟩
      simp only [List.get_eq_getElem]
      obtain ⟨x', hx', hn⟩ := hidx j (by omega)
      obtain ⟨h1', -, -⟩ := pflat_at L.k rs 0 idx tags [last] j rs[j] hidxl htagl
        (List.getElem?_eq_getElem (by omega))
      rw [← hw, hx', List.getElem?_eq_getElem h1] at h1'
      rw [← Option.some.inj h1', hn, List.getElem?_eq_getElem h2]
    subst hg hpE
    refine ⟨idx, tags, ds, rs, last, left, st2.sep, hw, by omega, htagl', hfor, hpr, ?_, hgates,
      hcheck⟩
    exact hperm.trans (List.reverse_perm _)
  · -- some pick took an item from under the pool: a commitment is on top after the drops
    exfalso
    rw [hcnt] at hPl
    have hPle : P.length ≤ L.pool.length := by
      have := hsub.length_le
      simpa using this
    obtain ⟨g0, gs, hgs⟩ : ∃ g0 gs, L.gates = g0 :: gs := by
      cases h : L.gates with
      | nil => rw [h] at hPl hkh; simp at hPl hkh; omega
      | cons g0 gs => exact ⟨g0, gs, rfl⟩
    set q := L.pool.length - L.gates.length - L.k with hq
    obtain ⟨C, P2, hCd⟩ : ∃ C P2, P.drop q = C :: P2 := by
      cases h : P.drop q with
      | nil =>
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega
      | cons C P2 => exact ⟨C, P2, rfl⟩
    have hCmem : C ∈ L.pool := by
      have : C ∈ P := List.mem_of_mem_drop (by rw [hCd]; simp)
      exact List.mem_reverse.mp (hsub.subset this)
    have hl : (P.take q).length = q := by
      rw [List.length_take]
      omega
    have hsplit : P ++ Y = P.take q ++ (C :: (P2 ++ Y)) := by
      rw [← List.cons_append, ← hCd, ← List.append_assoc, List.take_append_drop]
    have hdrop := run_dropOps E (P.take q) (C :: (P2 ++ Y)) 0
    rw [hl, ← hsplit] at hdrop
    rw [hdrop] at hd
    obtain rfl := Option.some.inj hd
    rw [xrun_append] at hrun
    rw [nfirst_gate_fails E L.gates (by rw [hgs]; simp) hcaps C (hkey C hCmem)] at hrun
    exact absurd hrun (by simp)

end Gate
