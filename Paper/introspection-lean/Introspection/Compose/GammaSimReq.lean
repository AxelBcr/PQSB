import Introspection.Compose.GammaFill

/-! The requests of the PQSB-legacy simulator (slice GSR).

    `legSim_requests`: every tree of the simulator answers exactly the components of the
    payload it outputs (the field `requests` of `Simulatable`). `legSim_within`: it makes no
    query to `H`. `legSim_simOut`: its output at the draws `z` is the witness `legacyFill` of its
    selection `legSimSel` (the scalars `off i + j_i`, the subsets of `legBuild`) with the honest
    components, and the table of `legBuild` at the scalars of the key (`legSimScal`).

    Proof. The run lemma of `SimTree.requestList` (`run_requestList`, `Compose/Sim.lean`):
    with every request allowed, the list nodup and every listed
    component unanswered, the run answers component `c` with `(n c, sign H k c (n c))`, appends
    these pairs, and leaves the other components. The first list is the scalar components of
    `legSimSel L h0 j (legDefXs L)` (entries below `S`), the second those of the final selection
    (entries at least `S`). Both selections list the openings in the same order, since the
    components' positions depend only on `|X_i| = t_i` (`legSimSel_shape`; the sets of `legCand`
    have these sizes, `LegChain`). So the two lists partition the components, the scalar pairs
    are found in the answers of the first list (`legSimSel_exists`; `lookupSel_eq`), and the
    answered requests are `full` of the payload (`legacyFill_read`, `legSelOfPick_shape`). The
    answer to `(off i + j_i, 0)` is the secret `k.1 (off i + j_i)` (`walk_zero`), so the scalars
    the tree reads are `legSimScal L k.1 j`. The tree is cut in two (`legTree`, `legTail`); the
    run of each is one lemma (`legTree_run`, `legTail_run`) for any scheme whose signing does
    not depend on the component and opens a scalar at depth 0 as its secret. `legSim_within`:
    every node is a request or `done`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

/-! ## The entries of the layout -/

private theorem Ni_fin (L : Script.Legacy) (i : Fin 4) : L.Ni i = L.N i := by
  simp [Script.Legacy.Ni]

/-- A scalar index `x` of vector `i` gives an entry below `S`. -/
private theorem off_add_lt_S {L : Script.Legacy} (i : Fin 4) {x : ℕ} (hx : x < L.N i) :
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
private theorem mem_vecs_pick {L : Script.Legacy} (i : Fin 4) {x : ℕ} (hx : x < L.N i) :
    L.off i + x ∈ L.vecs i (i + 1) := by
  rw [mem_vecs L]
  have h1 : L.off ((i : ℕ) + 1) = L.off i + L.Ni i := L.off_succ i
  rw [Ni_fin] at h1
  omega

private theorem toSel_val {L : Script.Legacy} (h0 : 0 < L.N 0) {y : ℕ × ℕ}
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

private theorem legSimSel_shape {L : Script.Legacy} (h0 : 0 < L.N 0) (j : Fin 4 → ℕ)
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

private theorem legSimSel_exists {L : Script.Legacy} (h0 : 0 < L.N 0) (j : Fin 4 → ℕ)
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
private def LegChain (L : Script.Legacy) (X : Fin 3 → Finset (Fin L.K)) : Prop :=
  X 0 ∈ legCand L 1 ∅ ∧ X 1 ∈ legCand L 2 (X 0) ∧ X 2 ∈ legCand L 3 (X 0 ∪ X 1)

private theorem LegChain.card {L : Script.Legacy} {X : Fin 3 → Finset (Fin L.K)}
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

private theorem legChain_default {L : Script.Legacy} (hL : L.Ok) : LegChain L (legDefXs L) := by
  have h1 : legDefault L 1 ∅ ∈ legCand L 1 ∅ :=
    legDefault_mem L 1 ∅
      (legCand_nonempty L hL 1 ∅ (by rw [Finset.card_empty]; exact (G_one L).symm))
  have h2 : legDefault L 2 (legDefault L 1 ∅) ∈ legCand L 2 (legDefault L 1 ∅) :=
    legDefault_mem L 2 _ (legCand_nonempty L hL 2 _ (card_G2 h1))
  have h3 : legDefault L 3 (legDefault L 1 ∅ ∪ legDefault L 2 (legDefault L 1 ∅)) ∈
      legCand L 3 (legDefault L 1 ∅ ∪ legDefault L 2 (legDefault L 1 ∅)) :=
    legDefault_mem L 3 _ (legCand_nonempty L hL 3 _ (card_G3 h1 h2))
  exact ⟨h1, h2, h3⟩

private theorem legBuild_chain {L : Script.Legacy} (hL : L.Ok) (j : Fin 4 → ℕ)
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

/-! ## The tree -/

/-- The base scheme of PQSB-legacy with `4 + tsum` components, and its keys. -/
private abbrev LegScheme (L : Script.Legacy) :=
  Scheme Point Answer ((Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes))
    (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes (4 + L.tsum)

private abbrev LegKey (L : Script.Legacy) := (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)

/-- The components whose entry in the selection `n` is a scalar entry. -/
private def scalarComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    List (Fin (4 + L.tsum)) :=
  (List.finRange (4 + L.tsum)).filter fun c => ((n c).1 : ℕ) < L.S

/-- The components whose entry in the selection `n` is a list entry. -/
private def listComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    List (Fin (4 + L.tsum)) :=
  (List.finRange (4 + L.tsum)).filter fun c => L.S ≤ ((n c).1 : ℕ)

private theorem mem_scalarComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (c : Fin (4 + L.tsum)) : c ∈ scalarComps L n ↔ ((n c).1 : ℕ) < L.S := by
  simp [scalarComps]

private theorem mem_listComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (c : Fin (4 + L.tsum)) : c ∈ listComps L n ↔ L.S ≤ ((n c).1 : ℕ) := by
  simp [listComps]

private theorem nodup_scalarComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    (scalarComps L n).Nodup :=
  (List.nodup_finRange _).filter _

private theorem nodup_listComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    (listComps L n).Nodup :=
  (List.nodup_finRange _).filter _

/-- The scalars that the simulator reads from the answers `acc` of its first requests. -/
private noncomputable def legScalIn (L : Script.Legacy) (h0 : 0 < L.N 0) (j : Fin 4 → ℕ)
    (acc : List (Sel (L.S + L.K) × Bytes)) : Fin 4 → ZMod qS :=
  fun i => (((scalarOf (Script.lookupSel acc (L.toSel h0 (L.off i + j i, 0))
    Script.empty)).getD 0 : ℕ) : ZMod qS)

/-- The second half of the tree: request the list openings of the selection of `b`, then output
    the witness with the table of `b`. -/
private noncomputable def legTail (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j : Fin 4 → ℕ)
    (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K)))
    (acc : List (Sel (L.S + L.K) × Bytes)) :
    Script.SimTree Point Answer (Sel (L.S + L.K)) Bytes (4 + L.tsum)
      (Script.Stack × LegacyDigests L.K) :=
  Script.SimTree.requestList (legSimSel L h0 j b.2) (listComps L (legSimSel L h0 j b.2)) acc
    fun acc' => .done (legacyFill L gate p ((legTab L.K).symm b.1) (legSimSel L h0 j b.2)
      (fun c => Script.lookupSel acc' (legSimSel L h0 j b.2 c) Script.empty),
      (legTab L.K).symm b.1)

/-- `legSimTree` at the draws `j`, `u`, `f₀`. -/
private noncomputable def legTree (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256)) :
    Script.SimTree Point Answer (Sel (L.S + L.K)) Bytes (4 + L.tsum)
      (Script.Stack × LegacyDigests L.K) :=
  Script.SimTree.requestList (legSimSel L h0 j (legDefXs L))
    (scalarComps L (legSimSel L h0 j (legDefXs L))) []
    fun acc => legTail L h0 gate p j (legBuild L j (legScalIn L h0 j acc) u f₀) acc

private theorem legSimTree_eq (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (z : LegZ L) :
    legSimTree L h0 gate p z =
      legTree L h0 gate p (fun i => z.1 i) (fun i => z.2.1 i) z.2.2 := rfl

private theorem legTail_within (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j : Fin 4 → ℕ)
    (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K)))
    (acc : List (Sel (L.S + L.K) × Bytes)) : (legTail L h0 gate p j b acc).Within 0 :=
  Script.SimTree.requestList_within _ 0 _ _ _ fun _ => .done _ _

private theorem legTree_within (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256)) :
    (legTree L h0 gate p j u f₀).Within 0 :=
  Script.SimTree.requestList_within _ 0 _ _ _ fun acc => legTail_within L h0 gate p j _ acc

/-! ### The first requests -/

/-- The answers to the first requests: the scalar openings of the selection `n`. -/
private def headAcc {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) : List (Sel (L.S + L.K) × Bytes) :=
  (scalarComps L n).map fun c => (n c, sch.sign H k c (n c))

/-- The requests answered by then. -/
private def headReq {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) : Requests (Sel (L.S + L.K)) Bytes (4 + L.tsum) :=
  fun i => if i ∈ scalarComps L n then some (n i, sch.sign H k i (n i)) else Requests.empty i

private theorem run_head {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer)
    (k : LegKey L) (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (f : List (Sel (L.S + L.K) × Bytes) →
      Script.SimTree Point Answer (Sel (L.S + L.K)) Bytes (4 + L.tsum)
        (Script.Stack × LegacyDigests L.K)) :
    (Script.SimTree.requestList n (scalarComps L n) [] f).run sch H k Requests.empty =
      (f (headAcc sch H k n)).run sch H k (headReq sch H k n) := by
  have h := Script.SimTree.run_requestList sch H k hallowed n (scalarComps L n) [] f
    Requests.empty (nodup_scalarComps L n) (fun _ _ => rfl)
  rw [List.nil_append] at h
  exact h

private theorem head_facts {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer)
    (k : LegKey L) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    (∀ q ∈ headAcc sch H k n, ∃ c, q.2 = sch.sign H k c q.1) ∧
    (∀ c, ((n c).1 : ℕ) < L.S → headReq sch H k n c = some (n c, sch.sign H k c (n c)) ∧
      n c ∈ (headAcc sch H k n).map Prod.fst) ∧
    (∀ c, L.S ≤ ((n c).1 : ℕ) → headReq sch H k n c = none) := by
  refine ⟨fun q hq => ?_, fun c hc => ⟨?_, ?_⟩, fun c hc => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨c, rfl⟩
  · have hmem : c ∈ scalarComps L n := (mem_scalarComps L n c).2 hc
    simp [headReq, hmem]
  · exact List.mem_map.mpr ⟨(n c, sch.sign H k c (n c)),
      List.mem_map.mpr ⟨c, (mem_scalarComps L n c).2 hc, rfl⟩, rfl⟩
  · have hmem : c ∉ scalarComps L n :=
      fun h => absurd ((mem_scalarComps L n c).1 h) (not_lt.mpr hc)
    simp [headReq, hmem, Requests.empty]

/-! ### The second requests -/

/-- The second half of the run, for any selection `nn` of the right shape: the pairs of the first
    requests are those of `n₁` at its scalar entries, and `nn` has the same scalar entries; the
    list openings are requested now, every component is answered with the honest opening, the
    payload carries these answers, and the extraction reads them back. -/
private theorem run_tail {L : Script.Legacy} (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (hsign : ∀ i i' m, sch.sign H k i m = sch.sign H k i' m)
    (p : Fin (L.S + L.K) → Bytes) (w : LegacyDigests L.K)
    (nn n₁ : Fin (4 + L.tsum) → Sel (L.S + L.K)) (hnn : LegacyShape L h0 nn)
    (hshape : ∀ c, (((nn c).1 : ℕ) < L.S ∧ nn c = n₁ c) ∨
      (L.S ≤ ((nn c).1 : ℕ) ∧ L.S ≤ ((n₁ c).1 : ℕ)))
    (acc : List (Sel (L.S + L.K) × Bytes)) (τ : Requests (Sel (L.S + L.K)) Bytes (4 + L.tsum))
    (H1 : ∀ q ∈ acc, ∃ c, q.2 = sch.sign H k c q.1)
    (H2 : ∀ c, ((n₁ c).1 : ℕ) < L.S →
      τ c = some (n₁ c, sch.sign H k c (n₁ c)) ∧ n₁ c ∈ acc.map Prod.fst)
    (H3 : ∀ c, L.S ≤ ((n₁ c).1 : ℕ) → τ c = none) :
    ∃ τ', (Script.SimTree.requestList nn (listComps L nn) acc fun acc' =>
        Script.SimTree.done (legacyFill L gate p w nn
          (fun c => Script.lookupSel acc' (nn c) Script.empty), w)).run sch H k τ =
        some ((legacyFill L gate p w nn (fun c => sch.sign H k c (nn c)), w), τ') ∧
      (∀ c, τ' c = some (nn c, sch.sign H k c (nn c))) ∧
      L.implExt h0 (Script.empty :: legacyFill L gate p w nn
        (fun c => sch.sign H k c (nn c))) = (nn, fun c => sch.sign H k c (nn c)) := by
  have hnone : ∀ c ∈ listComps L nn, τ c = none := fun c hc => by
    have hc2 := (mem_listComps L nn c).1 hc
    rcases hshape c with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 (not_lt.mpr hc2)
    · exact H3 c h2
  rw [Script.SimTree.run_requestList sch H k hallowed nn (listComps L nn) acc _ τ
    (nodup_listComps L nn) hnone]
  have hσ : ∀ c, Script.lookupSel (acc ++ (listComps L nn).map fun c =>
      (nn c, sch.sign H k c (nn c))) (nn c) Script.empty = sch.sign H k c (nn c) := fun c => by
    refine Script.lookupSel_eq _ _ _ _ (fun q hq hqx => ?_) ?_
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨c', hc'⟩ := H1 q hq
        rw [hc', hqx]
        exact hsign _ _ _
      · obtain ⟨c', -, rfl⟩ := List.mem_map.mp hq
        have h : nn c' = nn c := hqx
        show sch.sign H k c' (nn c') = _
        rw [h]
        exact hsign _ _ _
    · by_cases hc : c ∈ listComps L nn
      · exact List.mem_map.mpr ⟨(nn c, sch.sign H k c (nn c)),
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)), rfl⟩
      · rcases hshape c with ⟨h1, h2⟩ | ⟨h1, -⟩
        · obtain ⟨-, hm⟩ := H2 c (h2 ▸ h1)
          rw [← h2] at hm
          obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨q, List.mem_append.mpr (Or.inl hq), hqe⟩
        · exact absurd ((mem_listComps L nn c).2 h1) hc
  have hfun : (fun c => Script.lookupSel (acc ++ (listComps L nn).map fun c =>
      (nn c, sch.sign H k c (nn c))) (nn c) Script.empty) =
        fun c => sch.sign H k c (nn c) := funext hσ
  refine ⟨fun i => if i ∈ listComps L nn then some (nn i, sch.sign H k i (nn i)) else τ i,
    ?_, fun c => ?_, legacyFill_read L hL h0 gate p w nn hnn _⟩
  · exact congrArg (fun σ => some ((legacyFill L gate p w nn σ, w),
      fun i => if i ∈ listComps L nn then some (nn i, sch.sign H k i (nn i)) else τ i)) hfun
  · show (if c ∈ listComps L nn then some (nn c, sch.sign H k c (nn c)) else τ c) = _
    by_cases hc : c ∈ listComps L nn
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      rcases hshape c with ⟨h1, h2⟩ | ⟨h1, -⟩
      · obtain ⟨h3, -⟩ := H2 c (h2 ▸ h1)
        rw [h3, h2]
      · exact absurd ((mem_listComps L nn c).2 h1) hc

/-- The second half of the run of the tree. -/
private theorem legTail_run {L : Script.Legacy} (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (hsign : ∀ i i' m, sch.sign H k i m = sch.sign H k i' m)
    (p : Fin (L.S + L.K) → Bytes) (j : Fin 4 → ℕ) (hj : ∀ i, j i < L.N i)
    (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K))) (hb : LegChain L b.2)
    (acc : List (Sel (L.S + L.K) × Bytes)) (τ : Requests (Sel (L.S + L.K)) Bytes (4 + L.tsum))
    (H1 : ∀ q ∈ acc, ∃ c, q.2 = sch.sign H k c q.1)
    (H2 : ∀ c, ((legSimSel L h0 j (legDefXs L) c).1 : ℕ) < L.S →
      τ c = some (legSimSel L h0 j (legDefXs L) c,
        sch.sign H k c (legSimSel L h0 j (legDefXs L) c)) ∧
      legSimSel L h0 j (legDefXs L) c ∈ acc.map Prod.fst)
    (H3 : ∀ c, L.S ≤ ((legSimSel L h0 j (legDefXs L) c).1 : ℕ) → τ c = none) :
    ∃ τ', (legTail L h0 gate p j b acc).run sch H k τ =
        some ((legacyFill L gate p ((legTab L.K).symm b.1) (legSimSel L h0 j b.2)
          (fun c => sch.sign H k c (legSimSel L h0 j b.2 c)), (legTab L.K).symm b.1), τ') ∧
      (∀ c, τ' c = some (legSimSel L h0 j b.2 c, sch.sign H k c (legSimSel L h0 j b.2 c))) ∧
      L.implExt h0 (Script.empty :: legacyFill L gate p ((legTab L.K).symm b.1)
        (legSimSel L h0 j b.2) (fun c => sch.sign H k c (legSimSel L h0 j b.2 c))) =
        (legSimSel L h0 j b.2, fun c => sch.sign H k c (legSimSel L h0 j b.2 c)) := by
  obtain ⟨hcard, hdisj⟩ := hb.card
  obtain ⟨hcard₁, -⟩ := (legChain_default hL).card
  have hjS : ∀ i : Fin 4, L.off i + j i < L.S := fun i => off_add_lt_S i (hj i)
  have he0 : (fun i : Fin 4 => L.off i + j i) 0 < L.N 0 := by
    have h := hj 0
    have o0 : L.off 0 = 0 := rfl
    show L.off 0 + j 0 < L.N 0
    omega
  have he : ∀ jj : Fin 3, (fun i : Fin 4 => L.off i + j i) jj.succ ∈
      L.vecs ((jj : ℕ) + 1) ((jj : ℕ) + 2) := fun jj => mem_vecs_pick jj.succ (hj jj.succ)
  have hread : LegacyShape L h0 (legSimSel L h0 j b.2) :=
    legSelOfPick_shape L h0 (fun i => L.off i + j i) b.2 he0 he hcard hdisj
  exact run_tail hL h0 gate sch H k hallowed hsign p ((legTab L.K).symm b.1)
    (legSimSel L h0 j b.2) (legSimSel L h0 j (legDefXs L)) hread
    (legSimSel_shape h0 j hjS hcard hcard₁) acc τ H1 H2 H3

/-- The run of the tree at the draws `j`, `u`, `f₀`, for a scheme whose signing does not depend
    on the component and opens a scalar at depth 0 as its secret. -/
private theorem legTree_run {L : Script.Legacy} (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (hsign : ∀ i i' m, sch.sign H k i m = sch.sign H k i' m)
    (hscal : ∀ i x (hx : x < L.S + L.K), sch.sign H k i (L.toSel h0 (x, 0)) = k.1 ⟨x, hx⟩)
    (p : Fin (L.S + L.K) → Bytes) (j u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256))
    (hj : ∀ i, j i < L.N i) (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K)))
    (hb : b = legBuild L j (legSimScal L k.1 j) u f₀) :
    ∃ τ', (legTree L h0 gate p j u f₀).run sch H k Requests.empty =
        some ((legacyFill L gate p ((legTab L.K).symm b.1) (legSimSel L h0 j b.2)
          (fun c => sch.sign H k c (legSimSel L h0 j b.2 c)), (legTab L.K).symm b.1), τ') ∧
      (∀ c, τ' c = some (legSimSel L h0 j b.2 c, sch.sign H k c (legSimSel L h0 j b.2 c))) ∧
      L.implExt h0 (Script.empty :: legacyFill L gate p ((legTab L.K).symm b.1)
        (legSimSel L h0 j b.2) (fun c => sch.sign H k c (legSimSel L h0 j b.2 c))) =
        (legSimSel L h0 j b.2, fun c => sch.sign H k c (legSimSel L h0 j b.2 c)) := by
  subst hb
  have hjS : ∀ i : Fin 4, L.off i + j i < L.S := fun i => off_add_lt_S i (hj i)
  have hSK : ∀ i : Fin 4, L.off i + j i < L.S + L.K := fun i => by have := hjS i; omega
  obtain ⟨hcard₁, -⟩ := (legChain_default hL).card
  obtain ⟨hH1, hH2, hH3⟩ := head_facts sch H k (legSimSel L h0 j (legDefXs L))
  have hlook : ∀ i : Fin 4, Script.lookupSel (headAcc sch H k (legSimSel L h0 j (legDefXs L)))
      (L.toSel h0 (L.off i + j i, 0)) Script.empty = k.1 ⟨L.off i + j i, hSK i⟩ := fun i => by
    refine Script.lookupSel_eq _ _ _ _ (fun q hq hqx => ?_) ?_
    · obtain ⟨c, hc⟩ := hH1 q hq
      rw [hc, hqx]
      exact hscal c _ (hSK i)
    · obtain ⟨c, hc⟩ := legSimSel_exists h0 j hcard₁ i
      have hlt : ((legSimSel L h0 j (legDefXs L) c).1 : ℕ) < L.S := by
        rw [hc, toSel_val h0 (y := (L.off i + j i, 0)) (hSK i)]
        exact hjS i
      rw [← hc]
      exact (hH2 c hlt).2
  have hs : legScalIn L h0 j (headAcc sch H k (legSimSel L h0 j (legDefXs L))) =
      legSimScal L k.1 j := funext fun i => by
    simp [legScalIn, legSimScal, legScalar, hlook i, Script.Legacy.pAt, hSK i]
  unfold legTree
  rw [run_head sch H k hallowed, hs]
  exact legTail_run hL h0 gate sch H k hallowed hsign p j hj
    (legBuild L j (legSimScal L k.1 j) u f₀) (legBuild_chain hL _ _ _ _)
    (headAcc sch H k (legSimSel L h0 j (legDefXs L)))
    (headReq sch H k (legSimSel L h0 j (legDefXs L))) hH1 hH2 hH3

/-- At depth 0 the base scheme answers the secret of the entry. -/
private theorem legacyBase_sign_scalar {A : Type} (L : Script.Legacy) (h0 : 0 < L.N 0)
    (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (ht : 0 < 4 + L.tsum) (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (i : Fin (4 + L.tsum))
    (x : ℕ) (hx : x < L.S + L.K) :
    (legacyBase L N Lw n aux cell (4 + L.tsum) ht).sign H k i (L.toSel h0 (x, 0)) =
      k.1 ⟨x, hx⟩ := by
  have hts : L.toSel h0 (x, 0) = (⟨x, hx⟩, 0) := by simp [Script.Legacy.toSel, hx]
  rw [hts]
  rfl

private theorem legZ_lt {L : Script.Legacy} (hL : L.Ok) (z : LegZ L) (i : Fin 4) :
    ((z.1 i : Fin (L.N i - 1 + 1)) : ℕ) < L.N i := by
  have h1 := (z.1 i).isLt
  have h2 := hL.N_pos i
  omega

section
variable {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
  (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) (L : Script.Legacy) (hL : L.Ok)
  (h0 : 0 < L.N 0) {A : Type} (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
  (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes) (J : Fin L.K → Bytes)
  (gate : LegGate L)

theorem legSim_requests :
    ∀ H k, ∀ s ∈ support (legSim L h0 gate
        ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)),
      ∃ g w, s.run (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base H k
        Requests.empty =
          some ((g, w), (legacyConG C key L hL h0 N Lw n aux cell pub J gate).full g) := by
  intro H k s hs
  simp only [legSim, support_map, Set.mem_image] at hs
  obtain ⟨z, -, rfl⟩ := hs
  rw [legSimTree_eq]
  obtain ⟨τ', hrun, hτ', hread⟩ := legTree_run hL h0 gate
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base H k (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun i x hx => legacyBase_sign_scalar L h0 N Lw n aux cell _ H k i x hx)
    ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
    (fun i => z.1 i) (fun i => z.2.1 i) z.2.2 (fun i => legZ_lt hL z i) _ rfl
  refine ⟨_, _, hrun.trans (congrArg some (Prod.ext rfl (funext fun c => ?_)))⟩
  dsimp only
  have hfull : ∀ g, (legacyConG C key L hL h0 N Lw n aux cell pub J gate).full g c =
      some ((L.implExt h0 (Script.empty :: g)).1 c, (L.implExt h0 (Script.empty :: g)).2 c) :=
    fun g => rfl
  rw [hfull, hread, hτ' c]

theorem legSim_within : ∀ p, ∀ s ∈ support (legSim L h0 gate p), s.Within 0 := by
  intro p s hs
  simp only [legSim, support_map, Set.mem_image] at hs
  obtain ⟨z, -, rfl⟩ := hs
  rw [legSimTree_eq]
  exact legTree_within L h0 gate p _ _ _

theorem legSim_simOut (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (z : LegZ L) :
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).simOut H k
        (legSimTree L h0 gate ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
          z) =
      some (legacyFill L gate ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
          ((legTab L.K).symm (legBuild L (fun i => z.1 i) (legSimScal L k.1 fun i => z.1 i)
            (fun i => z.2.1 i) z.2.2).1)
          (legSimSel L h0 (fun i => z.1 i) (legBuild L (fun i => z.1 i)
            (legSimScal L k.1 fun i => z.1 i) (fun i => z.2.1 i) z.2.2).2)
          (fun c => (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.sign H k c
            (legSimSel L h0 (fun i => z.1 i) (legBuild L (fun i => z.1 i)
              (legSimScal L k.1 fun i => z.1 i) (fun i => z.2.1 i) z.2.2).2 c)),
        (legTab L.K).symm (legBuild L (fun i => z.1 i) (legSimScal L k.1 fun i => z.1 i)
          (fun i => z.2.1 i) z.2.2).1) := by
  obtain ⟨τ', hrun, -, -⟩ := legTree_run hL h0 gate
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base H k (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun i x hx => legacyBase_sign_scalar L h0 N Lw n aux cell _ H k i x hx)
    ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
    (fun i => z.1 i) (fun i => z.2.1 i) z.2.2 (fun i => legZ_lt hL z i) _ rfl
  rw [legSimTree_eq]
  exact congrArg (Option.map Prod.fst) hrun

end

end Introspection.PQSB
