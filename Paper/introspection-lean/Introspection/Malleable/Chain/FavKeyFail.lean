import Introspection.Malleable.Chain.FavKeyBasic

/-! The Favilla KEY: the probability that a try is never accepted.

    * `fail_le`: on uniform scalar values, some entry accepts none of its `C + 1` tries with
      probability at most `E·ρ^(C + 1)`, for `ρ` the fraction of the tries that the decoding
      rejects.
    * `notOk_le`: under uniform item values, the vault is not `ok` with probability at most the
      failure `δ` of `okc` on uniform other values plus that of `fail_le`.

    Proof plan.
    * `fail_le`. `samples decode z = none ↔ ∃ i, firstTry decode (fun c => z (i, c)) = none`
      (`allSome_eq_none`), and `firstTry decode w = none ↔ ∀ c, (decode (w c)).isNone`
      (`List.findSome?_eq_none_iff`, `List.mem_finRange`). Union bound over `i`
      (`prEvent_exists_le_card_mul`, `Fintype.card_fin`). For one `i`, count
      (`SampleableType.prEvent_uniformSample`, `draw` is `$ᵗ`): the event is
      `Fintype.piFinset fun p => if p.1 = i then N else univ` for the rejected tries `N`, of
      size `|N|^(C + 1)·|Y|^((E - 1)·(C + 1))` (`Fintype.card_piFinset`, `Finset.prod_ite`,
      `Fintype.card_prod`), over `|Y|^(E·(C + 1))` (`Fintype.card_fun`); cancel in `ℝ≥0∞`
      (`ENNReal.div_pow`, `ENNReal.mul_div_mul_right`). Any shorter route that gives the same
      bound is fine.
    * `notOk_le`. Unfold `idealGen` and split the draw (`prEvent_draw_item`). Pointwise, a vault
      that is not `ok` has `¬ okc w` or `samples decode z = none` (`vaultOf_of_samples`,
      `not_ok_vaultOf`, by cases on `samples decode z`; `otherOf (Sum.elim w z) = w` and
      `scalOf (Sum.elim w z) = z` by `rfl`); `prEvent_mono`, `prEvent_or_le`; drop the unused
      draw of each term (`OracleComp.prEvent_bind_const`, `prEvent_bind_bind_swap`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace FavKey
open Fav Derive

variable {Mn I R B D Y : Type} {E C : ℕ} [Fintype Y] [SampleableType Y] (decode : Y → Option R)

/-- Some entry accepts none of its `C + 1` tries with probability at most `E·ρ^(C + 1)`. -/
theorem fail_le :
    Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[samples decode z = none] ≤
      (E : ℝ≥0∞) * (((Finset.univ.filter fun y => (decode y).isNone).card : ℝ≥0∞) /
        Fintype.card Y) ^ (C + 1) := by
  classical
  set N := Finset.univ.filter fun y => (decode y).isNone
  refine (prEvent_mono _ _ (fun z => ∃ i, ∀ c, z (i, c) ∈ N) fun z h => ?_).trans
    ((prEvent_exists_le_card_mul _ _ (ε := ((N.card : ℝ≥0∞) / Fintype.card Y) ^ (C + 1))
      fun i => le_of_eq ?_).trans (by simp))
  · obtain ⟨i, hi⟩ := allSome_eq_none.mp h
    refine ⟨i, fun c => ?_⟩
    simp [N, List.findSome?_eq_none_iff.mp hi c (List.mem_finRange c)]
  · let t : Fin E × Fin (C + 1) → Finset Y := fun p => if p.1 = i then N else Finset.univ
    have hS : (Finset.univ.filter fun z : Fin E × Fin (C + 1) → Y => ∀ c, z (i, c) ∈ N) =
        Fintype.piFinset t := by
      ext z
      simp only [Finset.mem_filter_univ, Fintype.mem_piFinset, t]
      refine ⟨fun h p => ?_, fun h c => by simpa using h (i, c)⟩
      split_ifs with hp
      · simpa [← hp] using h p.2
      · exact Finset.mem_univ _
    have ha : (Finset.univ.filter fun p : Fin E × Fin (C + 1) => p.1 = i).card = C + 1 := by
      rw [show (Finset.univ.filter fun p : Fin E × Fin (C + 1) => p.1 = i) = {i} ×ˢ Finset.univ
        by ext ⟨x, c⟩; simp [eq_comm]]
      simp
    have hcard : (Fintype.piFinset t).card = N.card ^ (C + 1) *
        Fintype.card Y ^ (Finset.univ.filter fun p : Fin E × Fin (C + 1) => ¬ p.1 = i).card := by
      rw [Fintype.card_piFinset, Finset.prod_congr rfl
        (g := fun p => if p.1 = i then N.card else Fintype.card Y)
        fun p _ => by simp only [t]; split_ifs <;> simp, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const, ha]
    have hY : Fintype.card (Fin E × Fin (C + 1) → Y) = Fintype.card Y ^ (C + 1) *
        Fintype.card Y ^ (Finset.univ.filter fun p : Fin E × Fin (C + 1) => ¬ p.1 = i).card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun p : Fin E × Fin (C + 1) => p.1 = i
      rw [ha, Finset.card_univ] at h
      rw [Fintype.card_fun, ← h, pow_add]
    unfold draw
    rw [@SampleableType.prEvent_uniformSample _ instSampleableTypePiFintype, hS, hcard, hY]
    have h0 : (Fintype.card Y : ℝ≥0∞) ^ (Finset.univ.filter
        fun p : Fin E × Fin (C + 1) => ¬ p.1 = i).card ≠ 0 := by simp
    push_cast
    rw [ENNReal.mul_div_mul_right _ _ h0 (by simp), div_eq_mul_inv, div_eq_mul_inv, mul_pow,
      ENNReal.inv_pow]

/-- The vault is not `ok` with probability at most the failure of `okc` plus the probability
    that some entry accepts no try. -/
theorem notOk_le [Inhabited R] [Fintype I] [DecidableEq I] (len : Fin E → ℕ)
    (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (sec : (I → Y) → Fin E → R → B)
    (okc : (I → Y) → Prop) (H : Pt D Mn Y (Item I E C) → Y) (δ : ℝ≥0∞)
    (hδ : Pr{let w ← draw I Y}[¬ okc w] ≤ δ) :
    Pr{let v ← idealGen (vaultOf len enc dec decode sec okc) H}[¬ v.ok] ≤
      δ + Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[samples decode z = none] := by
  have hmap : Pr{let v ← idealGen (vaultOf len enc dec decode sec okc) H}[¬ v.ok] =
      prEvent (draw (Item I E C) Y >>= fun u =>
        pure (¬ (vaultOf len enc dec decode sec okc u H).ok)) := by
    simp [idealGen]
  have hor : ∀ P₁ P₂ : (I → Y) → (Fin E × Fin (C + 1) → Y) → Prop,
      prEvent (draw I Y >>= fun w => draw (Fin E × Fin (C + 1)) Y >>= fun z =>
        pure (P₁ w z ∨ P₂ w z)) ≤
      prEvent (draw I Y >>= fun w => draw (Fin E × Fin (C + 1)) Y >>= fun z => pure (P₁ w z)) +
      prEvent (draw I Y >>= fun w => draw (Fin E × Fin (C + 1)) Y >>= fun z =>
        pure (P₂ w z)) := by
    intro P₁ P₂
    have h := prEvent_or_le (draw I Y >>= fun w => (fun z => (w, z)) <$>
      draw (Fin E × Fin (C + 1)) Y) (fun p => P₁ p.1 p.2) (fun p => P₂ p.1 p.2)
    simpa [map_bind, Functor.map_map] using h
  rw [hmap, prEvent_draw_item]
  refine le_trans (CommitReveal.prEvent_bind_mono _ _ (fun w => draw (Fin E × Fin (C + 1)) Y >>=
    fun z => pure (¬ okc w ∨ samples decode z = none)) fun w _ =>
      CommitReveal.prEvent_bind_mono _ _ _ fun z _ => prEvent_pure_mono fun h => ?_) ?_
  · cases hs : samples decode z with
    | none => exact Or.inr rfl
    | some o =>
      refine Or.inl ?_
      rwa [vaultOf_of_samples len enc dec decode sec okc (v := Sum.elim w z) hs H] at h
  · refine (hor (fun w _ => ¬ okc w) fun _ z => samples decode z = none).trans
      (add_le_add ?_ (le_of_eq ?_))
    · refine le_of_eq_of_le ?_ hδ
      rw [map_eq_bind_pure_comp]
      exact CommitReveal.prEvent_bind_congr' _ _ _ fun w => OracleComp.prEvent_bind_const _ _
    · rw [map_eq_bind_pure_comp]
      exact OracleComp.prEvent_bind_const _ _

end FavKey

end Introspection.Malleable.Chain
