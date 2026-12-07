/-
The table pick of `gate_lock.py`, for one bank.

The script pushes the hashes of a bank, rolls the one that the witness's index names to the top,
and compares it with the hash of the opening:

    <h_1> ... <h_m>  m OP_ROLL  m-1 OP_MIN  OP_ROLL  m OP_PICK  OP_HASH160  OP_EQUALVERIFY
    OP_2DROP ... (OP_DROP)

This file proves what that leaves: the opening, exactly when its hash is the entry of the table at
the index. The choice of a bank by `OP_IF` is not modelled.
-/
import GateProof.Script

namespace Gate

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

theorem run_pushes (E : Env n Ty) (hs s : List Bytes) (sep : ℕ) :
    run E (hs.map Op.push) ⟨s, sep⟩ = some ⟨hs.reverse ++ s, sep⟩ := by
  induction hs generalizing s with
  | nil => rfl
  | cons h t ih => simp [run, stepOp, ih]

theorem run_twoDrops (E : Env n Ty) (j : ℕ) (xs s : List Bytes) (sep : ℕ)
    (h : xs.length = 2 * j) :
    run E (List.replicate j Op.twoDrop) ⟨xs ++ s, sep⟩ = some ⟨s, sep⟩ := by
  induction j generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; rfl
  | succ j ih =>
    match xs, h with
    | [], h => simp at h
    | [_], h => simp at h; omega
    | _ :: _ :: xs', h =>
      simp only [List.replicate_succ, run, List.cons_append, stepOp, Option.bind_some]
      exact ih xs' (by simp at h; omega)

/-- `OP_2DROP` as often as it fits, then one `OP_DROP` if an item is left: drops `m` items. -/
def dropOps (m : ℕ) : List Op :=
  List.replicate (m / 2) Op.twoDrop ++ (if m % 2 = 1 then [Op.drop] else [])

theorem run_dropOps (E : Env n Ty) (xs s : List Bytes) (sep : ℕ) :
    run E (dropOps xs.length) ⟨xs ++ s, sep⟩ = some ⟨s, sep⟩ := by
  obtain ⟨ys, zs, rfl, hy, hz⟩ : ∃ ys zs, xs = ys ++ zs ∧ ys.length = 2 * (xs.length / 2) ∧
      zs.length = xs.length % 2 :=
    ⟨xs.take (2 * (xs.length / 2)), xs.drop (2 * (xs.length / 2)),
      (List.take_append_drop _ _).symm, by rw [List.length_take]; omega,
      by rw [List.length_drop]; omega⟩
  unfold dropOps
  rw [run_append, List.append_assoc, run_twoDrops E _ ys (zs ++ s) sep hy, Option.bind_some]
  by_cases hodd : (ys ++ zs).length % 2 = 1
  · rw [if_pos hodd]
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (hz.trans hodd)
    rfl
  · rw [if_neg hodd]
    have : zs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rfl

/-- The pick, once the hashes are on the stack. `L` is the bank as it lies on the stack, top
first, above the index item `a` and the opening `H`. -/
def pickCore (m : ℕ) : List Op :=
  [Op.num m, Op.roll, Op.num (m - 1), Op.min, Op.roll, Op.num m, Op.pick, Op.hash160,
    Op.equalVerify]

theorem run_pickCore (E : Env n Ty) (L : List Bytes) (hL : L ≠ []) (hm : L.length < 2 ^ 31)
    (a H : Bytes) (rest : List Bytes) (sep ka : ℕ) (hka : E.numOf a = some ka) :
    run E (pickCore L.length) ⟨L ++ a :: H :: rest, sep⟩ =
      if L[Nat.min ka (L.length - 1)]? = some (E.hash160 H)
      then some ⟨L.eraseIdx (Nat.min ka (L.length - 1)) ++ H :: rest, sep⟩ else none := by
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL
  obtain ⟨k, hk⟩ : ∃ k, Nat.min ka (L.length - 1) = k := ⟨_, rfl⟩
  have hklt : k < L.length := by
    have : k ≤ L.length - 1 := hk ▸ Nat.min_le_right _ _
    omega
  have e1 : (L ++ a :: H :: rest)[L.length]? = some a := by
    rw [List.getElem?_append_right (le_refl _)]; simp
  have e2 : (L ++ a :: H :: rest).eraseIdx L.length = L ++ H :: rest := by
    rw [List.eraseIdx_append_of_length_le (le_refl _)]; simp
  obtain ⟨hp, hhp⟩ : ∃ hp, L[k]? = some hp := ⟨L[k], List.getElem?_eq_getElem hklt⟩
  have e3 : (L ++ H :: rest)[k]? = some hp := by rw [List.getElem?_append_left hklt, hhp]
  have e4 : (L ++ H :: rest).eraseIdx k = L.eraseIdx k ++ H :: rest :=
    List.eraseIdx_append_of_lt_length hklt _
  have hlen : (L.eraseIdx k).length = L.length - 1 := List.length_eraseIdx_of_lt hklt
  have e5 : (hp :: (L.eraseIdx k ++ H :: rest))[L.length]? = some H := by
    have : L.length = (L.eraseIdx k).length + 1 := by omega
    rw [this, List.getElem?_cons_succ, List.getElem?_append_right (le_refl _)]; simp
  rw [hk, hhp]
  have step : run E (pickCore L.length) ⟨L ++ a :: H :: rest, sep⟩ =
      if hp = E.hash160 H then some ⟨L.eraseIdx k ++ H :: rest, sep⟩ else none := by
    have n0 := E.numOf_ofNum L.length hm
    have n1 := E.numOf_ofNum (L.length - 1) (by omega)
    have nk := E.numOf_ofNum k (by omega)
    simp only [pickCore, run, stepOp, n0, n1, nk, Option.bind_some, e1, Option.map_some, e2,
      hka, hk, e3, e4, e5]
    split_ifs <;> rfl
  rw [step]
  by_cases hc : hp = E.hash160 H
  · rw [if_pos hc, if_pos (by rw [hc])]
  · rw [if_neg hc, if_neg (fun h => hc (Option.some.inj h))]

/-- The pick of one bank: its hashes pushed, then `pickCore` and the drops. -/
def pickOps (hs : List Bytes) : List Op :=
  hs.map Op.push ++ (pickCore hs.length ++ dropOps (hs.length - 1))

/-- **The table pick.** With the index item `a` on top of the opening `H`, the pick of a bank
`hs` leaves `H` exactly when the hash of `H` is the entry of the bank that the index names: entry
`min a (m - 1)`, counted from the last one pushed. Otherwise the script fails. So the opening shown
has to be the one at the index, and no other entry of the table. -/
theorem run_pickOps (E : Env n Ty) (hs : List Bytes) (hne : hs ≠ []) (hm : hs.length < 2 ^ 31)
    (a H : Bytes) (rest : List Bytes) (sep ka : ℕ) (hka : E.numOf a = some ka) :
    run E (pickOps hs) ⟨a :: H :: rest, sep⟩ =
      if hs.reverse[Nat.min ka (hs.length - 1)]? = some (E.hash160 H)
      then some ⟨H :: rest, sep⟩ else none := by
  have hL : hs.reverse ≠ [] := by simpa using hne
  have hpos : 0 < hs.length := List.length_pos_iff.mpr hne
  unfold pickOps
  rw [run_append, run_pushes, Option.bind_some, run_append]
  have key := run_pickCore E hs.reverse hL (by simpa using hm) a H rest sep ka hka
  rw [List.length_reverse] at key
  rw [key]
  by_cases hc : hs.reverse[Nat.min ka (hs.length - 1)]? = some (E.hash160 H)
  · rw [if_pos hc, if_pos hc, Option.bind_some]
    have hklt : Nat.min ka (hs.length - 1) < hs.reverse.length := by
      rw [List.length_reverse]
      have : Nat.min ka (hs.length - 1) ≤ hs.length - 1 := Nat.min_le_right _ _
      omega
    have hlen : (hs.reverse.eraseIdx (Nat.min ka (hs.length - 1))).length = hs.length - 1 := by
      rw [List.length_eraseIdx_of_lt hklt, List.length_reverse]
    have := run_dropOps E (hs.reverse.eraseIdx (Nat.min ka (hs.length - 1))) (H :: rest) sep
    rw [hlen] at this
    exact this
  · rw [if_neg hc, if_neg hc]; rfl

/-- An index item that is no number fails the pick. -/
theorem run_pickOps_none (E : Env n Ty) (hs : List Bytes) (hm : hs.length < 2 ^ 31) (a H : Bytes)
    (rest : List Bytes) (sep : ℕ) (hka : E.numOf a = none) : run E (pickOps hs) ⟨a :: H :: rest, sep⟩ = none := by
  unfold pickOps
  rw [run_append, run_pushes, Option.bind_some, run_append]
  have e1 : (hs.reverse ++ a :: H :: rest)[hs.length]? = some a := by
    rw [← List.length_reverse, List.getElem?_append_right (le_refl _)]; simp
  simp only [pickCore, run, stepOp, E.numOf_ofNum hs.length hm, Option.bind_some, e1,
    Option.map_some, hka, Option.bind_none]

end Gate
