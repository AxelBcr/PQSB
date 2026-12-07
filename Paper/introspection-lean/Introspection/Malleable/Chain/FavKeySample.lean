import Introspection.Malleable.Chain.FavKeyBasic

/-! The Favilla KEY: given that every scalar is accepted, the offsets are independent and
    uniform.

    * `sample_le`: for a `Symmetric` decoding, a continuation `F` of the offsets run only when
      every entry accepts a try has at most the probability of `F` on uniform offsets.
    * `ideal_le`: an event `G` of the vault that fails when the vault is not `ok` has, under
      `idealGen vaultOf` (uniform item values), at most its probability under `offGen` (uniform
      other values and uniform offsets).

    Proof plan.
    * `sample_le`. For `r : Fin E → R` let `p r = Pr[samples decode z = some r]`.
      1. `p` is constant: for `r`, `r'` take `σ i` from `hsym (r i) (r' i)` and the permutation
         `T z (i, c) = σ i (z (i, c))` of the scalar values (`Equiv.piCongrRight`). By induction
         on the list, `firstTry decode (fun c => σ (w c)) = (firstTry decode w).map τ` when
         `decode (σ y) = (decode y).map τ` (`List.findSome?`); with `allSome_eq_some`,
         `samples decode (T z) = some r' ↔ samples decode z = some r` (`Equiv.swap_apply_left`,
         injectivity of `Equiv.swap`). `draw` is `$ᵗ`, invariant under `T`
         (`Fav.prEvent_uniform_perm`).
      2. `∑ r, p r ≤ 1` (the events `samples = some r` are disjoint:
         `prEvent_exists_finset_eq_sum` or `CommitReveal.prEvent_bind_eq_sum`), so
         `p r ≤ 1/|R|^E = Pr[o = r]` for `o ← $ᵗ (Fin E → R)`
         (`SampleableType.prEvent_uniformSample_eq_singleton`, `Fintype.card_fun`).
      3. Write the left side as `∑ x : Option (Fin E → R), Pr[samples = x]·prEvent (x.elim ..)`
         (`CommitReveal.prEvent_bind_eq_sum` after `bind_map_left` on `samples decode <$> draw`),
         drop `x = none` (`prEvent (pure False) = 0`), and compare termwise with
         `prEvent ($ᵗ _ >>= F) = ∑ r, Pr[o = r]·prEvent (F r)`.
    * `ideal_le`. `idealGen vaultOf H >>= G` is `draw (Item I E C) Y >>= fun u => G (vaultOf u H)`
      (`idealGen`, `bind_assoc`, `pure_bind`); split the draw (`prEvent_draw_item`); for each `w`
      (`CommitReveal.prEvent_bind_mono`) rewrite the continuation pointwise in `z`
      (`CommitReveal.prEvent_bind_congr'`): when `samples decode z = some o`,
      `vaultOf (Sum.elim w z) H = offVault w o H` (`vaultOf_of_samples`; `scalOf (Sum.elim w z)`
      and `otherOf (Sum.elim w z)` are `z` and `w` by `rfl`); when it is `none` the vault is not
      `ok` (`not_ok_vaultOf`) and `hG` gives `0 = prEvent (pure False)`. Then `sample_le` with
      `F o = G (offVault w o H)`, and unfold `offGen`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace FavKey
open Fav Derive

variable {Mn I R B D Y : Type} {E C : ℕ} [Fintype Y] [SampleableType Y] [Fintype R]
  [SampleableType R] [DecidableEq R] (decode : Y → Option R)

omit [Fintype Y] [SampleableType Y] [Fintype R] [SampleableType R] [DecidableEq R] in
/-- A permutation of the tries that maps each decoded value by `τ` maps the first accepted
    one by `τ`. -/
private theorem firstTry_perm {C : ℕ} {σ : Y → Y} {τ : R → R}
    (h : ∀ y, decode (σ y) = (decode y).map τ) (w : Fin (C + 1) → Y) :
    firstTry decode (fun c => σ (w c)) = (firstTry decode w).map τ := by
  unfold firstTry
  simp only [h]
  generalize List.finRange (C + 1) = l
  induction l with
  | nil => rfl
  | cons a l ih => cases hd : decode (w a) <;> simp [hd, ih]

/-- Given that every entry accepts a try, the offsets are independent and uniform. -/
theorem sample_le (hsym : Symmetric decode) (F : (Fin E → R) → ProbComp Prop) :
    prEvent (draw (Fin E × Fin (C + 1)) Y >>= fun z => (samples decode z).elim (pure False) F) ≤
      prEvent ($ᵗ (Fin E → R) >>= F) := by
  -- Every vector of offsets has the same probability: permute the tries of each entry.
  have hconst : ∀ r r', Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[samples decode z = some r] =
      Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[samples decode z = some r'] := by
    intro r r'
    choose σ hσ using fun i => hsym (r i) (r' i)
    -- `draw` samples with the `Fintype` instance, so name it for the uniform law.
    refine (prEvent_congr _ _ (fun z => samples decode
      (Equiv.piCongrRight (fun p : Fin E × Fin (C + 1) => σ p.1) z) = some r') fun z => ?_).trans
      (@prEvent_uniform_perm _ _ instSampleableTypePiFintype
        (Equiv.piCongrRight fun p : Fin E × Fin (C + 1) => σ p.1)
        fun z => samples decode z = some r')
    simp only [samples, allSome_eq_some, Equiv.piCongrRight_apply, Pi.map_apply]
    refine forall_congr' fun i => ?_
    rw [firstTry_perm decode (hσ i)]
    simp only [Option.map_eq_some_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right,
      exists_eq_right]
  -- So each has probability at most `1/|R|^E`.
  have hle : ∀ r, Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[samples decode z = some r] ≤
      Pr{let o ← $ᵗ (Fin E → R)}[o = r] := by
    intro r
    have hsum : ∑ r', Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[samples decode z = some r'] ≤
        1 := by
      rw [← prEvent_exists_finset_eq_sum Finset.univ _ (fun r' z => samples decode z = some r')
        fun _ _ _ _ _ h h' => Option.some_injective _ (h.symm.trans h')]
      exact prEvent_le_one _
    rw [Finset.sum_congr rfl fun r' _ => hconst r' r, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    rwa [SampleableType.prEvent_uniformSample_eq_singleton, ENNReal.le_inv_iff_mul_le, mul_comm]
  have h0 : prEvent (pure False : ProbComp Prop) = 0 := by simp
  have hmap : (draw (Fin E × Fin (C + 1)) Y >>= fun z => (samples decode z).elim (pure False) F) =
      samples decode <$> draw (Fin E × Fin (C + 1)) Y >>= fun x => x.elim (pure False) F := by
    rw [bind_map_left]
  rw [hmap, CommitReveal.prEvent_bind_eq_sum, CommitReveal.prEvent_bind_eq_sum,
    Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, h0, mul_zero, zero_add, prEvent_map]
  exact Finset.sum_le_sum fun r _ => by gcongr; exact hle r

/-- An event of the vault that fails when the vault is not `ok` has, under uniform item
    values, at most its probability under uniform other values and uniform offsets. -/
theorem ideal_le [Inhabited R] [Fintype I] [DecidableEq I] (len : Fin E → ℕ)
    (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (sec : (I → Y) → Fin E → R → B)
    (okc : (I → Y) → Prop) (hsym : Symmetric decode) (H : Pt D Mn Y (Item I E C) → Y)
    (G : Vault E B (I → Y) → ProbComp Prop) (hG : ∀ v, ¬ v.ok → prEvent (G v) = 0) :
    prEvent (idealGen (vaultOf len enc dec decode sec okc) H >>= G) ≤
      prEvent (offGen len enc dec sec okc H >>= G) := by
  have hl : idealGen (vaultOf len enc dec decode sec okc) H >>= G =
      draw (Item I E C) Y >>= fun u => G (vaultOf len enc dec decode sec okc u H) := by
    simp only [idealGen, bind_assoc, pure_bind]
  have hr : offGen len enc dec sec okc H >>= G = draw I Y >>= fun w =>
      $ᵗ (Fin E → R) >>= fun o => G (offVault len enc dec sec okc w o H) := by
    simp only [offGen, bind_assoc, pure_bind]
  rw [hl, hr, prEvent_draw_item]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun w _ => Eq.trans_le ?_
    (sample_le (C := C) decode hsym fun o => G (offVault len enc dec sec okc w o H))
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun z => ?_
  -- The scalar values of `Sum.elim w z` are `z`, and its other values `w`.
  cases h : samples decode z with
  | none =>
    exact (hG _ (not_ok_vaultOf len enc dec decode sec okc (v := Sum.elim w z) h H)).trans
      (by simp)
  | some o => exact congrArg prEvent (congrArg G
      (vaultOf_of_samples len enc dec decode sec okc (v := Sum.elim w z) h H))

end FavKey

end Introspection.Malleable.Chain
