import Introspection.Compose.GammaFill

/-! The requests of the PQSB-legacy simulator, step 1: the entries of the layout, the
    shape of a selection (`legacySelOf_shape`, `legSimSel_shape`) and the subsets of the three
    slots (`LegChain`, `legBuild_chain`). Used by `GammaSimReq.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

namespace GammaSimReq

/-! ## The entries of the layout -/

private theorem Ni_fin (L : Script.Legacy) (i : Fin 4) : L.Ni i = L.N i := by
  simp [Script.Legacy.Ni]

/-- A scalar index `x` of vector `i` gives an entry below `S`. -/
theorem off_add_lt_S {L : Script.Legacy} (i : Fin 4) {x : ℕ} (hx : x < L.N i) :
    L.off i + x < L.S := by
  have hi := i.isLt
  have h1 : L.off ((i : ℕ) + 1) = L.off i + L.Ni i := L.off_succ i
  have h2 : L.off ((i : ℕ) + 1) ≤ L.off 4 := L.off_mono (by omega)
  have h3 : L.off 4 = L.S := by
    have e1 : L.off 1 = L.off 0 + L.Ni 0 := L.off_succ 0
    have e2 : L.off 2 = L.off 1 + L.Ni 1 := L.off_succ 1
    have e3 : L.off 3 = L.off 2 + L.Ni 2 := L.off_succ 2
    have e4 : L.off 4 = L.off 3 + L.Ni 3 := L.off_succ 3
    have n0 : L.Ni 0 = L.N 0 := Ni_fin L 0
    have n1 : L.Ni 1 = L.N 1 := Ni_fin L 1
    have n2 : L.Ni 2 = L.N 2 := Ni_fin L 2
    have n3 : L.Ni 3 = L.N 3 := Ni_fin L 3
    have o0 : L.off 0 = 0 := rfl
    have hS : L.S = L.N 0 + L.N 1 + L.N 2 + L.N 3 := rfl
    omega
  rw [Ni_fin] at h1
  omega

/-- A scalar index `x` of vector `i` is an entry of the vectors `i` to `i`. -/
theorem mem_vecs_pick {L : Script.Legacy} (i : Fin 4) {x : ℕ} (hx : x < L.N i) :
    L.off i + x ∈ L.vecs i (i + 1) := by
  rw [mem_vecs L]
  have h1 : L.off ((i : ℕ) + 1) = L.off i + L.Ni i := L.off_succ i
  rw [Ni_fin] at h1
  omega

theorem toSel_val {L : Script.Legacy} (h0 : 0 < L.N 0) {y : ℕ × ℕ}
    (hy : y.1 < L.S + L.K) : ((L.toSel h0 y).1 : ℕ) = y.1 := by
  simp [Script.Legacy.toSel, hy]

/-! ## The shape of a selection

The two selections of the simulator, `legSimSel L h0 j X` for two lists `X` of subsets of the
right sizes, list their openings in the same order: a scalar entry is the same in both and a
list entry is a list entry in both. -/

/-- The openings that `legacySelOf` lists: slot 0's scalar, then each slot's scalar and list
    entries. -/
private def selList (L : Script.Legacy) (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) :
    List (ℕ × ℕ) :=
  (e 0, 0) :: (List.finRange 3).flatMap fun j =>
    (e j.succ, 0) :: (xs j).map fun x => (L.S + x, (j : ℕ))

private theorem legacySelOf_apply (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ)
    (xs : Fin 3 → List ℕ) (c : Fin (4 + L.tsum)) :
    legacySelOf L h0 e xs c = L.toSel h0 ((selList L e xs).getD c (e 0, 0)) := rfl

/-- Two openings of the same shape: the same scalar entry, or two list entries. -/
private def ShapeRel (L : Script.Legacy) (a b : ℕ × ℕ) : Prop :=
  (a.1 < L.S ∧ a = b) ∨ (L.S ≤ a.1 ∧ a.1 < L.S + L.K ∧ L.S ≤ b.1 ∧ b.1 < L.S + L.K)

private theorem forall₂_flatMap {α β : Type} {R : β → β → Prop} (f f' : α → List β) :
    ∀ l : List α, (∀ a ∈ l, List.Forall₂ R (f a) (f' a)) →
      List.Forall₂ R (l.flatMap f) (l.flatMap f')
  | [], _ => List.Forall₂.nil
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h a List.mem_cons_self)
      (forall₂_flatMap f f' l fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem forall₂_map {α β : Type} {R : β → β → Prop} (g g' : α → β) :
    ∀ l l' : List α, l.length = l'.length →
      (∀ x ∈ l, ∀ x' ∈ l', R (g x) (g' x')) → List.Forall₂ R (l.map g) (l'.map g')
  | [], [], _, _ => List.Forall₂.nil
  | a :: l, b :: l', h, hR =>
    List.Forall₂.cons (hR a List.mem_cons_self b List.mem_cons_self)
      (forall₂_map g g' l l' (by simpa using h) fun x hx x' hx' =>
        hR x (List.mem_cons_of_mem _ hx) x' (List.mem_cons_of_mem _ hx'))
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

private theorem getD_rel {α : Type} {R : α → α → Prop} {l l' : List α} {d d' : α}
    (h : List.Forall₂ R l l') (hd : R d d') (c : ℕ) : R (l.getD c d) (l'.getD c d') := by
  induction h generalizing c with
  | nil => simpa using hd
  | cons hab _ ih =>
    cases c with
    | zero => simpa using hab
    | succ c => simpa using ih c

private theorem forall₂_selList (L : Script.Legacy) (e : Fin 4 → ℕ) (xs xs' : Fin 3 → List ℕ)
    (he : ∀ m, e m < L.S) (hlen : ∀ j, (xs j).length = (xs' j).length)
    (hK : ∀ j, ∀ x ∈ xs j, x < L.K) (hK' : ∀ j, ∀ x ∈ xs' j, x < L.K) :
    List.Forall₂ (ShapeRel L) (selList L e xs) (selList L e xs') := by
  unfold selList
  refine List.Forall₂.cons (Or.inl ⟨he 0, rfl⟩) (forall₂_flatMap _ _ _ fun j _ => ?_)
  refine List.Forall₂.cons (Or.inl ⟨he j.succ, rfl⟩) (forall₂_map _ _ _ _ (hlen j) ?_)
  intro x hx x' hx'
  have h1 := hK j x hx
  have h2 := hK' j x' hx'
  exact Or.inr ⟨by show L.S ≤ L.S + x; omega, by show L.S + x < L.S + L.K; omega,
    by show L.S ≤ L.S + x'; omega, by show L.S + x' < L.S + L.K; omega⟩

/-- The selection has the shape of any other with the same sizes: the scalar entries agree, the
    others are list entries. -/
private theorem legacySelOf_shape (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ)
    (xs xs' : Fin 3 → List ℕ) (he : ∀ m, e m < L.S)
    (hlen : ∀ j, (xs j).length = (xs' j).length) (hK : ∀ j, ∀ x ∈ xs j, x < L.K)
    (hK' : ∀ j, ∀ x ∈ xs' j, x < L.K) (c : Fin (4 + L.tsum)) :
    ((((legacySelOf L h0 e xs c).1 : Fin (L.S + L.K)) : ℕ) < L.S ∧
        legacySelOf L h0 e xs c = legacySelOf L h0 e xs' c) ∨
      (L.S ≤ ((legacySelOf L h0 e xs c).1 : ℕ) ∧ L.S ≤ ((legacySelOf L h0 e xs' c).1 : ℕ)) := by
  have hR := getD_rel (forall₂_selList L e xs xs' he hlen hK hK') (d := (e 0, 0)) (d' := (e 0, 0))
    (Or.inl ⟨he 0, rfl⟩) c
  simp only [legacySelOf_apply]
  rcases hR with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · left
    have hy : ((selList L e xs).getD c (e 0, 0)).1 < L.S + L.K := by omega
    refine ⟨?_, by rw [h2]⟩
    rw [toSel_val h0 hy]
    exact h1
  · right
    rw [toSel_val h0 h2, toSel_val h0 h4]
    exact ⟨h1, h3⟩

private theorem selList_length (L : Script.Legacy) (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ)
    (hxs : ∀ j, (xs j).length = L.t j) : (selList L e xs).length = 4 + L.tsum := by
  have h3 : List.finRange 3 = [0, 1, 2] := rfl
  simp only [selList, h3, List.flatMap_cons, List.flatMap_nil, List.length_cons,
    List.length_append, List.length_map, List.length_nil, hxs, Script.Legacy.tsum]
  omega

private theorem mem_selList (L : Script.Legacy) (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ)
    (i : Fin 4) : (e i, 0) ∈ selList L e xs := by
  unfold selList
  refine Fin.cases ?_ (fun j => ?_) i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_self⟩)

/-- Every scalar entry `e i` is an opening of the selection. -/
private theorem legacySelOf_exists (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ)
    (xs : Fin 3 → List ℕ) (hxs : ∀ j, (xs j).length = L.t j) (i : Fin 4) :
    ∃ c : Fin (4 + L.tsum), legacySelOf L h0 e xs c = L.toSel h0 (e i, 0) := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (mem_selList L e xs i)
  have hlen := selList_length L e xs hxs
  refine ⟨⟨idx, by omega⟩, ?_⟩
  rw [legacySelOf_apply]
  show L.toSel h0 ((selList L e xs).getD idx (e 0, 0)) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]

theorem legSimSel_shape {L : Script.Legacy} (h0 : 0 < L.N 0) (j : Fin 4 → ℕ)
    (hj : ∀ i : Fin 4, L.off i + j i < L.S) {X X' : Fin 3 → Finset (Fin L.K)}
    (hX : ∀ i, (X i).card = L.t i) (hX' : ∀ i, (X' i).card = L.t i) (c : Fin (4 + L.tsum)) :
    ((((legSimSel L h0 j X c).1 : Fin (L.S + L.K)) : ℕ) < L.S ∧
        legSimSel L h0 j X c = legSimSel L h0 j X' c) ∨
      (L.S ≤ ((legSimSel L h0 j X c).1 : ℕ) ∧ L.S ≤ ((legSimSel L h0 j X' c).1 : ℕ)) :=
  legacySelOf_shape L h0 (fun i => L.off i + j i)
    (fun jj => ((X jj).sort (· ≤ ·)).map Fin.val) (fun jj => ((X' jj).sort (· ≤ ·)).map Fin.val)
    hj (fun jj => by simp [hX jj, hX' jj])
    (fun jj x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact y.isLt)
    (fun jj x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact y.isLt) c

theorem legSimSel_exists {L : Script.Legacy} (h0 : 0 < L.N 0) (j : Fin 4 → ℕ)
    {X : Fin 3 → Finset (Fin L.K)} (hX : ∀ i, (X i).card = L.t i) (i : Fin 4) :
    ∃ c : Fin (4 + L.tsum), legSimSel L h0 j X c = L.toSel h0 (L.off i + j i, 0) :=
  legacySelOf_exists L h0 (fun i => L.off i + j i) (fun jj => ((X jj).sort (· ≤ ·)).map Fin.val)
    (fun jj => by simp [hX jj]) i

/-! ## The subsets of the three slots -/

private theorem ti_one (L : Script.Legacy) : L.ti 1 = L.t 0 := by
  rfl

private theorem ti_two (L : Script.Legacy) : L.ti 2 = L.t 1 := by
  rfl

private theorem ti_three (L : Script.Legacy) : L.ti 3 = L.t 2 := by
  rfl

private theorem G_one (L : Script.Legacy) : L.G 1 = 0 := by
  rfl

private theorem G_two (L : Script.Legacy) : L.G 2 = L.t 0 := by
  rfl

private theorem G_three (L : Script.Legacy) : L.G 3 = L.t 0 + L.t 1 := by
  rfl

private theorem mem_legCand {L : Script.Legacy} {i : Fin 4} (hi : i ≠ 0)
    {T X : Finset (Fin L.K)} : X ∈ legCand L i T ↔ X.card = L.ti i ∧ Disjoint X T := by
  simp [legCand, hi, Finset.mem_powersetCard]

/-- The subsets of the three slots: the first a candidate of slot 1, the second a candidate of
    slot 2 when the first is taken, the third a candidate of slot 3 when both are taken. -/
def LegChain (L : Script.Legacy) (X : Fin 3 → Finset (Fin L.K)) : Prop :=
  X 0 ∈ legCand L 1 ∅ ∧ X 1 ∈ legCand L 2 (X 0) ∧ X 2 ∈ legCand L 3 (X 0 ∪ X 1)

theorem LegChain.card {L : Script.Legacy} {X : Fin 3 → Finset (Fin L.K)}
    (h : LegChain L X) :
    (∀ jj, (X jj).card = L.t jj) ∧ ∀ jj jj', jj ≠ jj' → Disjoint (X jj) (X jj') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c1, -⟩ := (mem_legCand (by decide)).1 h1
  obtain ⟨c2, d2⟩ := (mem_legCand (by decide)).1 h2
  obtain ⟨c3, d3⟩ := (mem_legCand (by decide)).1 h3
  rw [Finset.disjoint_union_right] at d3
  refine ⟨fun jj => ?_, fun jj jj' hne => ?_⟩
  · fin_cases jj
    · exact c1.trans (ti_one L)
    · exact c2.trans (ti_two L)
    · exact c3.trans (ti_three L)
  · fin_cases jj <;> fin_cases jj'
    exacts [absurd rfl hne, d2.symm, d3.1.symm, d2, absurd rfl hne, d3.2.symm, d3.1, d3.2,
      absurd rfl hne]

private theorem card_G2 {L : Script.Legacy} {X1 : Finset (Fin L.K)} (h1 : X1 ∈ legCand L 1 ∅) :
    X1.card = L.G 2 := by
  obtain ⟨c1, -⟩ := (mem_legCand (by decide)).1 h1
  exact (c1.trans (ti_one L)).trans (G_two L).symm

private theorem card_G3 {L : Script.Legacy} {X1 X2 : Finset (Fin L.K)}
    (h1 : X1 ∈ legCand L 1 ∅) (h2 : X2 ∈ legCand L 2 X1) : (X1 ∪ X2).card = L.G 3 := by
  obtain ⟨c1, -⟩ := (mem_legCand (by decide)).1 h1
  obtain ⟨c2, d2⟩ := (mem_legCand (by decide)).1 h2
  rw [Finset.card_union_of_disjoint d2.symm, G_three]
  exact congrArg₂ (· + ·) (c1.trans (ti_one L)) (c2.trans (ti_two L))

theorem legChain_default {L : Script.Legacy} (hL : L.Ok) : LegChain L (legDefXs L) := by
  have h1 : legDefault L 1 ∅ ∈ legCand L 1 ∅ :=
    legDefault_mem L 1 ∅
      (legCand_nonempty L hL 1 ∅ (by rw [Finset.card_empty]; exact (G_one L).symm))
  have h2 : legDefault L 2 (legDefault L 1 ∅) ∈ legCand L 2 (legDefault L 1 ∅) :=
    legDefault_mem L 2 _ (legCand_nonempty L hL 2 _ (card_G2 h1))
  have h3 : legDefault L 3 (legDefault L 1 ∅ ∪ legDefault L 2 (legDefault L 1 ∅)) ∈
      legCand L 3 (legDefault L 1 ∅ ∪ legDefault L 2 (legDefault L 1 ∅)) :=
    legDefault_mem L 3 _ (legCand_nonempty L hL 3 _ (card_G3 h1 h2))
  exact ⟨h1, h2, h3⟩

theorem legBuild_chain {L : Script.Legacy} (hL : L.Ok) (j : Fin 4 → ℕ)
    (s : Fin 4 → ZMod qS) (u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256)) :
    LegChain L (legBuild L j s u f₀).2 := by
  have h1 : ∀ F : LegIdx L.K → Fin (2 ^ 256),
      legOneHit L 1 (j 1) (s 1) ∅ F ∈ legCand L 1 ∅ := fun F =>
    legOneHit_mem L 1 _ _ _ F
      (legCand_nonempty L hL 1 ∅ (by rw [Finset.card_empty]; exact (G_one L).symm))
  have h2 : ∀ X1, X1 ∈ legCand L 1 ∅ → ∀ F : LegIdx L.K → Fin (2 ^ 256),
      legOneHit L 2 (j 2) (s 2) X1 F ∈ legCand L 2 X1 := fun X1 hX1 F =>
    legOneHit_mem L 2 _ _ _ F (legCand_nonempty L hL 2 X1 (card_G2 hX1))
  have h3 : ∀ X1 X2, X1 ∈ legCand L 1 ∅ → X2 ∈ legCand L 2 X1 →
      ∀ F : LegIdx L.K → Fin (2 ^ 256),
      legOneHit L 3 (j 3) (s 3) (X1 ∪ X2) F ∈ legCand L 3 (X1 ∪ X2) := fun X1 X2 hX1 hX2 F =>
    legOneHit_mem L 3 _ _ _ F (legCand_nonempty L hL 3 _ (card_G3 hX1 hX2))
  exact ⟨h1 _, h2 _ (h1 _) _, h3 _ _ (h1 _) (h2 _ (h1 _) _) _⟩

end GammaSimReq
end Introspection.PQSB
