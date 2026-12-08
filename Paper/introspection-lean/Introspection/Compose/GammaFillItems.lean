import Introspection.Compose.GammaHit

/-! The witness of the PQSB-legacy signer and its extraction, step 1: `legacyFill` read
    item by item (`fGrp`, `fStack`, `grp_fStack`). Used by `GammaFill.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ
namespace GammaFill

/-! ## The witness `legacyFill` read item by item -/

section fill
variable (L : Script.Legacy)

/-- The component of slot `i`'s scalar in `legacyFill`. -/
def fPos (i : ℕ) : ℕ := i + L.G i

/-- The list entries of slot `i` in `legacyFill`. -/
def fXs (sel : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range (L.ti i)).map fun k => sel (fPos L i + 1 + k) - L.S

/-- The list entries of the slots before `i`. -/
def fU (sel : ℕ → ℕ) (i : ℕ) : List ℕ :=
  ((List.range (i - 1)).map fun a => fXs L sel (a + 1)).flatten

/-- The scalar entries of the slots before `i`. -/
def fE (sel : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range (i - 1)).map fun a => sel (fPos L (a + 1))

/-- The scalar entries of vectors 1 to 3 that the slots before `i` did not take. -/
def fSc (sel : ℕ → ℕ) (i : ℕ) : List ℕ := (L.vecs 1 4).filter fun x => x ∉ fE L sel i

def fMi (sel : ℕ → ℕ) (i : ℕ) : ℕ :=
  (Script.Impl.region L.K (fU L sel i) (fSc L sel i)).idxOf (.sc (sel (fPos L i)))

def fIdx (sel : ℕ → ℕ) (i k : ℕ) : ℕ :=
  k + 3 + (Script.Impl.auxTags L.K (fU L sel i ++ (fXs L sel i).take k)).idxOf
    (.com ((fXs L sel i).getD k 0))

def fGrp (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes) (i : ℕ) :
    Script.Stack :=
  ((List.range (L.ti i)).reverse.map fun k => Script.encode ((fIdx L sel i k : ℕ) : ℤ)) ++
    ((List.range (L.ti i)).reverse.map fun k => sig (fPos L i + 1 + k)) ++
    ((List.range (L.ti i)).reverse.map fun k => it i (3 + k)) ++
    [it i 1, it i 0, it i 2, sig (fPos L i), Script.encode ((fMi L sel i : ℕ) : ℤ)]

def fStack (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes) : Script.Stack :=
  [it 0 0, it 0 2, it 0 1, sig 0, Script.encode ((sel 0 : ℕ) : ℤ)] ++ fGrp L it sel sig 1 ++
    fGrp L it sel sig 2 ++ fGrp L it sel sig 3

/-- The entry of component `c` of `n`. -/
def fsel (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (c : ℕ) : ℕ :=
  (((List.ofFn n).getD c (n ⟨0, by omega⟩)).1 : ℕ)

/-- The depth of component `c` of `n`. -/
def fdep (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (c : ℕ) : ℕ :=
  ((List.ofFn n).getD c (n ⟨0, by omega⟩)).2

def fsig (σ : Fin (4 + L.tsum) → Bytes) (c : ℕ) : Bytes :=
  (List.ofFn σ).getD c Script.empty

theorem legacyFill_eq (gate : LegGate L) (p : Fin (L.S + L.K) → Bytes)
    (w : LegacyDigests L.K) (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (σ : Fin (4 + L.tsum) → Bytes) :
    legacyFill L gate p w n σ = fStack L (gate p w n σ) (fsel L n) (fsig L σ) := rfl

/-- The extraction's openings of slot `i` for `legacyFill`. -/
def fBlk (sel : ℕ → ℕ) (sig : ℕ → Bytes) (i : ℕ) : List ((ℕ × ℕ) × Bytes) :=
  ((sel (fPos L i), 0), sig (fPos L i)) :: (List.range (L.ti i)).map fun m =>
    ((sel (fPos L i + 1 + m), i - 1), sig (fPos L i + 1 + m))

theorem getD_of_lt {α : Type} {l : List α} {m : ℕ} (d : α) (hm : m < l.length) :
    l.getD m d = l[m] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]

theorem getD_left {α : Type} {A B : List α} {m : ℕ} (d : α) (hm : m < A.length) :
    (A ++ B).getD m d = A.getD m d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

private theorem getD_right {α : Type} (A B : List α) (m : ℕ) (d : α) :
    (A ++ B).getD (A.length + m) d = B.getD m d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem getD_right' {α : Type} (A B : List α) (m : ℕ) {c : ℕ} (d : α)
    (hc : c = A.length + m) : (A ++ B).getD c d = B.getD m d := by
  rw [hc, getD_right]

private theorem getD_revRange {α : Type} (f : ℕ → α) {t m : ℕ} (d : α) (hm : m < t) :
    ((List.range t).reverse.map f).getD m d = f (t - 1 - m) := by
  rw [getD_of_lt d (by simpa using hm)]
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]

theorem num_encode {m : ℕ} (hm : m < 256 ^ 3) :
    Script.Impl.num (Script.encode (m : ℤ)) = m := by
  simp [Script.Impl.num, Script.decode_encode_nat hm]

/-- Items of a group `A ++ B ++ C ++ T` with `t` items in each of `A, B, C`. -/
private theorem fld_grp_T {A B C T : Script.Stack} {t : ℕ} (hA : A.length = t)
    (hB : B.length = t) (hC : C.length = t) (m : ℕ) :
    Script.Impl.fld (A ++ B ++ C ++ T) (3 * t + m) = Script.Impl.fld T m := by
  have h : 3 * t + m = (A ++ B ++ C).length + m := by simp [hA, hB, hC]; omega
  rw [Script.Impl.fld, h, getD_right]
  rfl

private theorem fld_grp_B {A B C T : Script.Stack} {t : ℕ} (hA : A.length = t)
    (hB : B.length = t) (hC : C.length = t) {m : ℕ} (hm : m < t) :
    Script.Impl.fld (A ++ B ++ C ++ T) (t + m) = Script.Impl.fld B m := by
  rw [Script.Impl.fld, getD_left _ (by simp [hA, hB, hC]; omega),
    getD_left _ (by simp [hA, hB]; omega), ← hA, getD_right]
  rfl

private theorem fld_grp_A {A B C T : Script.Stack} {t : ℕ} (hA : A.length = t)
    (hB : B.length = t) (hC : C.length = t) {m : ℕ} (hm : m < t) :
    Script.Impl.fld (A ++ B ++ C ++ T) m = Script.Impl.fld A m := by
  rw [Script.Impl.fld, getD_left _ (by simp [hA, hB, hC]; omega),
    getD_left _ (by simp [hA, hB]; omega), getD_left _ (by omega)]
  rfl

section items
variable (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)

private theorem fGrp_length (i : ℕ) : (fGrp L it sel sig i).length = 3 * L.ti i + 5 := by
  simp [fGrp]
  omega

theorem fld_fGrp_sig (i : ℕ) :
    Script.Impl.fld (fGrp L it sel sig i) (3 * L.ti i + 3) = sig (fPos L i) :=
  fld_grp_T (by simp) (by simp) (by simp) 3

theorem fld_fGrp_mi (i : ℕ) :
    Script.Impl.fld (fGrp L it sel sig i) (3 * L.ti i + 4) =
      Script.encode ((fMi L sel i : ℕ) : ℤ) :=
  fld_grp_T (by simp) (by simp) (by simp) 4

theorem fld_fGrp_open {i k : ℕ} (hk : k < L.ti i) :
    Script.Impl.fld (fGrp L it sel sig i) (2 * L.ti i - 1 - k) = sig (fPos L i + 1 + k) := by
  rw [show 2 * L.ti i - 1 - k = L.ti i + (L.ti i - 1 - k) by omega,
    fGrp, fld_grp_B (by simp) (by simp) (by simp) (by omega), Script.Impl.fld,
    getD_revRange _ _ (by omega), show L.ti i - 1 - (L.ti i - 1 - k) = k by omega]

theorem fld_fGrp_idx {i k : ℕ} (hk : k < L.ti i) :
    Script.Impl.fld (fGrp L it sel sig i) (L.ti i - 1 - k) =
      Script.encode ((fIdx L sel i k : ℕ) : ℤ) := by
  rw [fGrp, fld_grp_A (t := L.ti i) (by simp) (by simp) (by simp) (by omega), Script.Impl.fld,
    getD_revRange _ _ (by omega), show L.ti i - 1 - (L.ti i - 1 - k) = k by omega]

private theorem grp_eq {w A G R : Script.Stack} {i : ℕ} (hw : w = A ++ G ++ R)
    (hA : A.length = L.grpStart i) (hG : G.length = 3 * L.ti i + 5) : L.grp w i = G := by
  subst hw
  rw [Script.Legacy.grp, List.append_assoc, List.drop_left' hA, List.take_left' hG]

theorem grp_fStack {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    L.grp (Script.empty :: fStack L it sel sig) i = fGrp L it sel sig i := by
  have h1 := fGrp_length L it sel sig 1
  have h2 := fGrp_length L it sel sig 2
  interval_cases i
  · exact grp_eq L (A := Script.empty :: [it 0 0, it 0 2, it 0 1, sig 0,
      Script.encode ((sel 0 : ℕ) : ℤ)]) (R := fGrp L it sel sig 2 ++ fGrp L it sel sig 3)
      (by simp [fStack]) (by simp [Script.Legacy.grpStart]) (fGrp_length L it sel sig 1)
  · exact grp_eq L (A := Script.empty :: [it 0 0, it 0 2, it 0 1, sig 0,
      Script.encode ((sel 0 : ℕ) : ℤ)] ++ fGrp L it sel sig 1) (R := fGrp L it sel sig 3)
      (by simp [fStack]) (by simp [Script.Legacy.grpStart, h1])
      (fGrp_length L it sel sig 2)
  · exact grp_eq L (A := Script.empty :: [it 0 0, it 0 2, it 0 1, sig 0,
      Script.encode ((sel 0 : ℕ) : ℤ)] ++ fGrp L it sel sig 1 ++ fGrp L it sel sig 2) (R := [])
      (by simp [fStack]) (by simp [Script.Legacy.grpStart, List.range_succ, h1, h2])
      (fGrp_length L it sel sig 3)

end items

end fill
end GammaFill
end Introspection.PQSB
