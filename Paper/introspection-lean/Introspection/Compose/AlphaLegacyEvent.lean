import Introspection.Compose.AlphaLegacyChecks

/-! `ForgerBound` of PQSB-legacy, step 4: the event of an accepted variant of a released
    signature (`legacy_event`). Used by `AlphaLegacyForger.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace LegacyForger

/-! ## The accepted variants of a released signature -/

/-- An accepted variant of a released signature passes the relaxed predicate in every slot, at
    the digests of `a0Of` and `a1Of`. -/
theorem legacy_event {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (key : Bytes → Option Pt) (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) (pub : Bytes)
    (J : Fin L.K → Bytes) (hJ : legacyDummyOk L J) (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (hk : LegacyKeyOk L H k)
    (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) (he0 : e 0 < L.N 0)
    (hes : ∀ j : Fin 3, e j.succ ∈ L.vecs (j + 1) (j + 2))
    (hxl : ∀ j, (xs j).length = L.t j) (hxnd : ∀ j, (xs j).Nodup)
    (hxK : ∀ j, ∀ x ∈ xs j, x < L.K) (wd : LegacyDigests L.K) (w : Script.Stack)
    (H' : Point → Answer)
    (hacc : Script.AcceptsBare ((legacyChecks C key L J).env H' wd)
      (Script.legacyLock L pub J k.2) w)
    (hva : ∀ i : Fin (4 + L.tsum),
      VA L H k.2 ((L.implExt h0 w).1 i) ((L.implExt h0 w).2 i))
    (hfol : ∀ i : Fin (4 + L.tsum),
      Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
        (fun j => some (legacySelOf L h0 e xs j, walk (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) H (legacySelOf L h0 e xs j).1 0
          (min (legacySelOf L h0 e xs j).2 (legacyLen L.S L.K (legacySelOf L h0 e xs j).1))
          (k.1 (legacySelOf L h0 e xs j).1)))
        ((L.implExt h0 w).1 i) ((L.implExt h0 w).2 i)) :
    ∀ i : Fin 4, _root_.PQSB.RelaxedAccepts C (L.D i) ((svOf L h0 k e i : ℕ) : ZMod qS)
      (legDig wd (a0Of L i).1 (a0Of L i).2) (legDig wd (a1Of L xs i).1 (a1Of L xs i).2)
      (legDig wd (a0Of L i).1 (a0Of L i).2 1) (legDig wd (a1Of L xs i).1 (a1Of L xs i).2 1) := by
  classical
  have hrel := relCases_legacySelOf L h0 e xs he0 hes hxK
  have helt := e_lt L e he0 hes
  have hcert := Script.legacy_impl L hL pub J k.2 (fun x => (hJ.2 x).1) hk.1 _
    (legacyChecks_coreSig C key L J H' wd) w hacc
  have hQ0 := compQ_of_mem h0 (length_cert_le L w) hva hfol
  have hal : ∀ e' σ, e' < L.K →
      ¬ CompQ L h0 H k (legacySelOf L h0 e xs) ((L.S + e', 3), σ) :=
    fun e' σ he' hq' => alias_absurd h0 _ hk he' hq'.1 hq'.2
  obtain ⟨ee1, ee2, ee3, r1, r2, r3, hcross⟩ := cert_scalar L _ hal hcert
    (fun x hx => hQ0 x (List.mem_cons_of_mem _ hx))
  -- slot 0
  obtain ⟨-, -, -, hT0, -, h8, h15, h17, h19⟩ := hcert.1
  have hj0 : L.j0 w < L.N 0 := by
    unfold Script.Legacy.j0
    have : L.Ni 0 = L.N 0 := rfl
    omega
  have hjS : L.j0 w < L.S := lt_of_lt_of_le hj0 (by unfold Script.Legacy.S; omega)
  have hq0 : Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
      (fun j => some (legacySelOf L h0 e xs j, walk (enc (legacyTag L.S L.K))
        (dec (legacyTag L.S L.K)) H (legacySelOf L h0 e xs j).1 0
        (min (legacySelOf L h0 e xs j).2 (legacyLen L.S L.K (legacySelOf L h0 e xs j).1))
        (k.1 (legacySelOf L h0 e xs j).1)))
      (L.toSel h0 (L.j0 w, 0)) (Script.Impl.fld w 4) := (hQ0 _ List.mem_cons_self).1
  obtain ⟨hm0, hSg0⟩ := follows_scalar h0 hrel hjS hq0
  -- slots 1 to 3
  obtain ⟨hO1, ⟨jj1, hT1, hsc1, hnx1⟩, hqs1, hql1⟩ := r1
  obtain ⟨hO2, ⟨jj2, hT2, hsc2, hnx2⟩, hqs2, hql2⟩ := r2
  obtain ⟨hO3, ⟨jj3, hT3, hsc3, hnx3⟩, hqs3, hql3⟩ := r3
  have hee1 : ee1 < L.S := vecs_lt_S L (by norm_num) hO1.1
  have hee2 : ee2 < L.S := vecs_lt_S L (by norm_num) hO2.1
  have hee3 : ee3 < L.S := vecs_lt_S L (by norm_num) hO3.1
  obtain ⟨hm1, hSg1⟩ := follows_scalar h0 hrel hee1 hqs1.1
  obtain ⟨hm2, hSg2⟩ := follows_scalar h0 hrel hee2 hqs2.1
  obtain ⟨hm3, hSg3⟩ := follows_scalar h0 hrel hee3 hqs3.1
  dsimp only at hSg1 hSg2 hSg3
  -- the scalars are the released ones
  have hnd1 : (L.vecs 1 4).Nodup := List.Nodup.map (add_right_injective _) List.nodup_range
  have hsc1' : (L.vecs 1 4)[jj1]? = some ee1 := hsc1
  have hsc2' : ((L.vecs 1 4).eraseIdx jj1)[jj2]? = some ee2 := by
    rw [hnx1] at hsc2
    exact hsc2
  have hsc3' : (((L.vecs 1 4).eraseIdx jj1).eraseIdx jj2)[jj3]? = some ee3 := by
    rw [hnx2, hnx1] at hsc3
    exact hsc3
  have hnd2 : ((L.vecs 1 4).eraseIdx jj1).Nodup := hnd1.sublist (List.eraseIdx_sublist _ _)
  have d12 : ee1 ≠ ee2 := fun h =>
    not_mem_eraseIdx hnd1 hsc1' (h ▸ List.mem_of_getElem? hsc2')
  have d13 : ee1 ≠ ee3 := fun h => not_mem_eraseIdx hnd1 hsc1'
    (h ▸ (List.eraseIdx_sublist _ _).subset (List.mem_of_getElem? hsc3'))
  have d23 : ee2 ≠ ee3 := fun h =>
    not_mem_eraseIdx hnd2 hsc2' (h ▸ List.mem_of_getElem? hsc3')
  have off1 := off_one L
  have hjn1 : L.j0 w ≠ ee1 := by
    have := (mem_vecs L).mp hO1.1
    omega
  have hjn2 : L.j0 w ≠ ee2 := by
    have := (mem_vecs L).mp hO2.1
    omega
  have hjn3 : L.j0 w ≠ ee3 := by
    have := (mem_vecs L).mp hO3.1
    omega
  let ℓ : Fin 4 → ℕ := ![L.j0 w, ee1, ee2, ee3]
  have hinj : Function.Injective ℓ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [ℓ] at hab; omega)
  let I : Fin 4 → Finset ℕ := fun i => (L.vecs i (i + 1)).toFinset
  have hsI : ∀ i, e i ∈ I i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show e 0 ∈ (L.vecs 0 (0 + 1)).toFinset
      rw [List.mem_toFinset, mem_vecs]
      have h00 : L.off 0 = 0 := rfl
      simp only [Nat.zero_add]
      omega
    · show e j.succ ∈ (L.vecs (j + 1) (j + 1 + 1)).toFinset
      exact List.mem_toFinset.mpr (hes j)
  have hdisjI : ∀ a b : Fin 4, a ≠ b → Disjoint (I a) (I b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [I, List.mem_toFinset, mem_vecs] at hxa hxb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · have := L.off_mono (a := (a : ℕ) + 1) (b := b) (by omega)
      omega
    · have := L.off_mono (a := (b : ℕ) + 1) (b := a) (by omega)
      omega
  have heligAux : ∀ (i x : ℕ), 1 ≤ i → i ≤ 3 → L.off 1 ≤ x → x < L.off (i + 1) →
      ∃ j : Fin 4, (j : ℕ) ≤ i ∧ x ∈ I j := by
    intro i x hi1 hi3 h1 h2
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_vec L i h1 h2
    exact ⟨⟨j, by omega⟩, hj2, by simp only [I, List.mem_toFinset, mem_vecs]; exact ⟨hj3, hj4⟩⟩
  have heligI : ∀ i : Fin 4, ∃ j ≤ i, ℓ i ∈ I j := by
    intro i
    fin_cases i
    · refine ⟨0, le_rfl, ?_⟩
      show L.j0 w ∈ (L.vecs 0 (0 + 1)).toFinset
      rw [List.mem_toFinset, mem_vecs]
      have h00 : L.off 0 = 0 := rfl
      simp only [Nat.zero_add]
      omega
    · obtain ⟨j, hj, hjI⟩ := heligAux 1 ee1 le_rfl (by norm_num) ((mem_vecs L).mp hO1.1).1
        ((mem_vecs L).mp hO1.1).2
      exact ⟨j, Fin.le_def.mpr hj, hjI⟩
    · obtain ⟨j, hj, hjI⟩ := heligAux 2 ee2 (by norm_num) (by norm_num) ((mem_vecs L).mp hO2.1).1
        ((mem_vecs L).mp hO2.1).2
      exact ⟨j, Fin.le_def.mpr hj, hjI⟩
    · obtain ⟨j, hj, hjI⟩ := heligAux 3 ee3 (by norm_num) le_rfl ((mem_vecs L).mp hO3.1).1
        ((mem_vecs L).mp hO3.1).2
      exact ⟨j, Fin.le_def.mpr hj, hjI⟩
  have hdisc : ∀ i : Fin 4, ∃ j, ℓ i = e j := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  have hℓ := _root_.PQSB.scalar_selection_fixed I hdisjI e ℓ hsI hinj heligI hdisc
  have e0 : L.j0 w = e 0 := congrFun hℓ 0
  have e1 : ee1 = e 1 := congrFun hℓ 1
  have e2 : ee2 = e 2 := congrFun hℓ 2
  have e3 : ee3 = e 3 := congrFun hℓ 3
  -- the list entries are the released ones
  have hK1 : ∀ x ∈ L.es w L.st1 1, x < L.K := fun x hx => (hO1.2.2.2.1 x hx).1
  have hK2 : ∀ x ∈ L.es w (L.next w L.st1 1) 2, x < L.K := fun x hx => (hO2.2.2.2.1 x hx).1
  have hK3 : ∀ x ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3, x < L.K :=
    fun x hx => (hO3.2.2.2.1 x hx).1
  have hav : ∀ (i : ℕ) (st : Script.Impl.XState), (∀ x ∈ L.es w st i, x < L.K) →
      (∀ x ∈ L.es w st i,
        ∃ b, CompQ L h0 H k (legacySelOf L h0 e xs) ((L.S + x, i - 1), b)) →
      ∀ x ∈ L.es w st i, ∃ m : Fin 3, x ∈ xs m ∧ (m : ℕ) ≤ i - 1 := by
    intro i st hK hq' x hx
    obtain ⟨b, hb⟩ := hq' x hx
    exact follows_list h0 hrel helt (hK x hx) hb.1
  have hu2 : (L.next w L.st1 1).u = L.es w L.st1 1 := by
    rw [hnx1]
    simp [Script.Legacy.st1]
  have hu3 : (L.next w (L.next w L.st1 1) 2).u =
      L.es w L.st1 1 ++ L.es w (L.next w L.st1 1) 2 := by
    rw [hnx2, hu2]
  have dis12 : ∀ x ∈ L.es w (L.next w L.st1 1) 2, x ∉ L.es w L.st1 1 := by
    intro x hx hx1
    have := (hO2.2.2.2.1 x hx).2
    rw [hu2] at this
    exact this hx1
  have dis13 : ∀ x ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3, x ∉ L.es w L.st1 1 := by
    intro x hx hx1
    have := (hO3.2.2.2.1 x hx).2
    rw [hu3] at this
    exact this (List.mem_append_left _ hx1)
  have dis23 : ∀ x ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3,
      x ∉ L.es w (L.next w L.st1 1) 2 := by
    intro x hx hx2
    have := (hO3.2.2.2.1 x hx).2
    rw [hu3] at this
    exact this (List.mem_append_right _ hx2)
  have hX := _root_.PQSB.aux_selection_fixed (fun j => (xs j).toFinset)
    (fun j => (![L.es w L.st1 1, L.es w (L.next w L.st1 1) 2,
      L.es w (L.next w (L.next w L.st1 1) 2) 3] j).toFinset)
    (by
      intro j
      fin_cases j
      · show (L.es w L.st1 1).toFinset.card = (xs 0).toFinset.card
        rw [List.toFinset_card_of_nodup hO1.2.2.2.2.1, List.toFinset_card_of_nodup (hxnd 0),
          hO1.2.2.1, hxl 0]
        rfl
      · show (L.es w (L.next w L.st1 1) 2).toFinset.card = (xs 1).toFinset.card
        rw [List.toFinset_card_of_nodup hO2.2.2.2.2.1, List.toFinset_card_of_nodup (hxnd 1),
          hO2.2.2.1, hxl 1]
        rfl
      · show (L.es w (L.next w (L.next w L.st1 1) 2) 3).toFinset.card = (xs 2).toFinset.card
        rw [List.toFinset_card_of_nodup hO3.2.2.2.2.1, List.toFinset_card_of_nodup (hxnd 2),
          hO3.2.2.1, hxl 2]
        rfl)
    (disj_of_three dis12 dis13 dis23)
    (by
      intro j x hx
      rw [List.mem_toFinset] at hx
      fin_cases j
      · obtain ⟨m, hxm, hmle⟩ := hav 1 L.st1 hK1 hql1 x hx
        exact ⟨m, Fin.le_def.mpr (by show (m : ℕ) ≤ 0; omega), List.mem_toFinset.mpr hxm⟩
      · obtain ⟨m, hxm, hmle⟩ := hav 2 (L.next w L.st1 1) hK2 hql2 x hx
        exact ⟨m, Fin.le_def.mpr (by show (m : ℕ) ≤ 1; omega), List.mem_toFinset.mpr hxm⟩
      · obtain ⟨m, hxm, hmle⟩ := hav 3 (L.next w (L.next w L.st1 1) 2) hK3 hql3 x hx
        exact ⟨m, Fin.le_def.mpr (by show (m : ℕ) ≤ 2; omega), List.mem_toFinset.mpr hxm⟩)
  have hXi : ∀ (j : Fin 3) (x : ℕ),
      x ∈ ![L.es w L.st1 1, L.es w (L.next w L.st1 1) 2,
        L.es w (L.next w (L.next w L.st1 1) 2) 3] j ↔ x ∈ xs j := by
    intro j x
    have h : (![L.es w L.st1 1, L.es w (L.next w L.st1 1) 2,
        L.es w (L.next w (L.next w L.st1 1) 2) 3] j).toFinset = (xs j).toFinset := congrFun hX j
    rw [← List.mem_toFinset, h, List.mem_toFinset]
  have hX1 : ∀ x : Fin L.K, (x : ℕ) ∈ L.es w L.st1 1 ↔ x ∈ (a1Of L xs 1).2 := by
    intro x
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, mem_a1_succ]
    exact hXi 0 x
  have hX2 : ∀ x : Fin L.K, (x : ℕ) ∈ L.es w (L.next w L.st1 1) 2 ↔ x ∈ (a1Of L xs 2).2 := by
    intro x
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, mem_a1_succ]
    exact hXi 1 x
  have hX3 : ∀ x : Fin L.K, (x : ℕ) ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3 ↔
      x ∈ (a1Of L xs 3).2 := by
    intro x
    rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, mem_a1_succ]
    exact hXi 2 x
  -- the scalars are openings
  have hscal : ∀ i : Fin 4, ∃ s, svOf L h0 k e i = s ∧ s < qS ∧
      opening s = k.1 (fe L h0 (e i)) := by
    intro i
    have hlt : ((fe L h0 (e i) : Fin (L.S + L.K)) : ℕ) < L.S := by
      have := helt i
      rw [fe, toSel_fst h0 (by omega)]
      exact this
    obtain ⟨s, hs, -, hsq, hso⟩ := scalarOf_spec (hk.2.1 (fe L h0 (e i)) hlt)
    exact ⟨s, by simp [svOf, hs], hsq, hso⟩
  -- the slots
  have F0 : _root_.PQSB.RelaxedAccepts C (L.D 0) ((svOf L h0 k e 0 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 0).1 (a0Of L 0).2) (legDig wd (a1Of L xs 0).1 (a1Of L xs 0).2)
      (legDig wd (a0Of L 0).1 (a0Of L 0).2 1) (legDig wd (a1Of L xs 0).1 (a1Of L xs 0).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 0
    rw [hsv]
    have hSg : Script.Impl.fld w 4 = opening s := by rw [hSg0, e0, hso]
    have s8 := @of_decide_eq_true _ (Classical.propDecidable _) h8
    have s15 := @of_decide_eq_true _ (Classical.propDecidable _) h15
    have s17 := @of_decide_eq_true _ (Classical.propDecidable _) h17
    have s19 := @of_decide_eq_true _ (Classical.propDecidable _) h19
    have hp4 := pcRep_ge L h0 4
    have g8 : legacySeg L 8 = 0 := by
      unfold legacySeg
      simp
    have g15 : legacySeg L 15 = 0 := by
      unfold legacySeg
      simp
    have g17 : legacySeg L 17 = 1 := by
      unfold legacySeg
      split_ifs <;> first | rfl | (exfalso; omega)
    have g19 : legacySeg L 19 = 1 := by
      unfold legacySeg
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [g8] at s8
    rw [g15] at s15
    rw [g17] at s17
    rw [g19] at s19
    exact relaxed_of_ecdsa C hr key hsq (legDig wd 1 ∅) (legDig wd 0 ∅) hSg
      (le_of_eq hT0) s8 s19 s15 s17
  have F1 : _root_.PQSB.RelaxedAccepts C (L.D 1) ((svOf L h0 k e 1 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 1).1 (a0Of L 1).2) (legDig wd (a1Of L xs 1).1 (a1Of L xs 1).2)
      (legDig wd (a0Of L 1).1 (a0Of L 1).2 1) (legDig wd (a1Of L xs 1).1 (a1Of L xs 1).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 1
    rw [hsv]
    have hSg : Script.Impl.fld (L.grp w 1) (3 * L.ti 1 + 3) = opening s := by
      rw [hSg1, e1, hso]
    exact slot_relaxed C hr key L h0 J hJ wd H' (i := 1) (by norm_num) (by norm_num)
      hO1 (hcross 1 (by simp)) hsq hSg (a1Of L xs 1).2 hX1 (a0Of L 1).1 rfl rfl
  have F2 : _root_.PQSB.RelaxedAccepts C (L.D 2) ((svOf L h0 k e 2 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 2).1 (a0Of L 2).2) (legDig wd (a1Of L xs 2).1 (a1Of L xs 2).2)
      (legDig wd (a0Of L 2).1 (a0Of L 2).2 1) (legDig wd (a1Of L xs 2).1 (a1Of L xs 2).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 2
    rw [hsv]
    have hSg : Script.Impl.fld (L.grp w 2) (3 * L.ti 2 + 3) = opening s := by
      rw [hSg2, e2, hso]
    exact slot_relaxed C hr key L h0 J hJ wd H' (i := 2) (by norm_num) (by norm_num)
      hO2 (hcross 2 (by simp)) hsq hSg (a1Of L xs 2).2 hX2 (a0Of L 2).1 rfl rfl
  have F3 : _root_.PQSB.RelaxedAccepts C (L.D 3) ((svOf L h0 k e 3 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 3).1 (a0Of L 3).2) (legDig wd (a1Of L xs 3).1 (a1Of L xs 3).2)
      (legDig wd (a0Of L 3).1 (a0Of L 3).2 1) (legDig wd (a1Of L xs 3).1 (a1Of L xs 3).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 3
    rw [hsv]
    have hSg : Script.Impl.fld (L.grp w 3) (3 * L.ti 3 + 3) = opening s := by
      rw [hSg3, e3, hso]
    exact slot_relaxed C hr key L h0 J hJ wd H' (i := 3) (by norm_num) (by norm_num)
      hO3 (hcross 3 (by simp)) hsq hSg (a1Of L xs 3).2 hX3 (a0Of L 3).1 rfl rfl
  intro i
  fin_cases i
  · exact F0
  · exact F1
  · exact F2
  · exact F3

end LegacyForger
end Introspection.PQSB
