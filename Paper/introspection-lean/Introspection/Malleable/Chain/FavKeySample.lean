import Introspection.Malleable.Chain.FavKeyBasic

/-! The Favilla KEY: given that every scalar is accepted, the offsets are independent and
    uniform, also given a view of the tries that permuting them does not change.

    The general statements are those with a view `ψ` of the tries; they have the names that
    `PQSB/FavillaKeyView.lean`, `PQSB/FavillaKeyTiming.lean` and `PQSB/FavillaKeyCmp.lean` use,
    in `Introspection.PQSB`, so the middle block of this file is in that namespace. The plain
    statements are their cases for the trivial view, in `FavKey`.

    * `SymmetricFix`, `ViewInv`, `viewSamples_const`, `viewSamples_factor`, `sampleView_le`: for
      a decoding such that a permutation of the tries exchanges any two decoded values and fixes
      the rejected tries, and a view `ψ` of the tries that these permutations of the tries of
      each scalar do not change, the offsets are uniform and independent of `ψ` given that every
      scalar accepts a try (the factorization): a continuation of the view and of the offsets,
      run only when every entry accepts a try, has at most its probability on a view of its own
      and uniform offsets. `symmetricFix_of_symmetric`: a `Symmetric` decoding on a finite type
      is one.
    * `withView`, `viewOf`, `idealView_le`: the vault of the item values with a view `Φ` of the
      tries of its scalars among its other values, and an event `G` of it that fails when the
      vault is not `ok`: under `idealGen (viewOf ..)` (uniform item values) it has at most its
      probability under uniform other values, uniform offsets and a view of tries of its own.
    * `sample_le`: for a `Symmetric` decoding, a continuation `F` of the offsets run only when
      every entry accepts a try has at most the probability of `F` on uniform offsets.
    * `ideal_le`: an event `G` of the vault that fails when the vault is not `ok` has, under
      `idealGen vaultOf` (uniform item values), at most its probability under `offGen` (uniform
      other values and uniform offsets).

    Proof plan.
    * `viewSamples_const`: for `r`, `r'` take the permutations `σ i` of `SymmetricFix` and the
      permutation `z (i, c) ↦ σ i (z (i, c))` of the tries (`Equiv.piCongrRight`); it exchanges
      the vectors of offsets `r` and `r'` and keeps `ψ` (`ViewInv`): by induction on the list,
      `firstTry decode (fun c => σ (w c)) = (firstTry decode w).map τ` when
      `decode (σ y) = (decode y).map τ` (`firstTry_perm`, `List.findSome?`); with
      `allSome_eq_some`, `samples decode (T z) = some r' ↔ samples decode z = some r`
      (`Equiv.swap_apply_left`, injectivity of `Equiv.swap`). `draw` is `$ᵗ`, invariant under
      the permutation (`Fav.prEvent_uniform_perm`).
    * `viewSamples_factor`: the events `samples = some r'` are disjoint
      (`prEvent_exists_finset_eq_sum`) with equal probabilities, so each has `1/|R|^E` of their
      union.
    * `sampleView_le`: write the left side as `∑ (κ, x) : Θ × Option (Fin E → R)` of
      `Pr[(ψ z, samples z) = (κ, x)]·prEvent (x.elim ..)` (`CommitReveal.prEvent_bind_eq_sum`
      after `bind_map_left` on the pair `(ψ z, samples z)`), drop `x = none`
      (`prEvent (pure False) = 0`), and compare termwise with `prEvent ($ᵗ _ >>= F κ)`
      (`SampleableType.prEvent_uniformSample_eq_singleton`), by `viewSamples_factor`.
    * `symmetricFix_of_symmetric`: the permutation of `Symmetric` maps the accepted tries among
      themselves (`decode (σ y) = (decode y).map _`), so it keeps its action on them and the
      identity elsewhere is a permutation (injective on a finite type).
    * `idealView_le`. `idealGen (viewOf ..) H >>= G` is `draw (Item I E C) Y >>= fun u =>
      G (viewOf .. u H)` (`idealGen`, `bind_assoc`, `pure_bind`); split the draw
      (`prEvent_draw_item`); for each `w` (`CommitReveal.prEvent_bind_mono`) rewrite the
      continuation pointwise in `z` (`CommitReveal.prEvent_bind_congr'`): when
      `samples decode z = some o`, `vaultOf (Sum.elim w z) H = offVault w o H`
      (`vaultOf_of_samples`; `scalOf (Sum.elim w z)` and `otherOf (Sum.elim w z)` are `z` and
      `w` by `rfl`) and the view is `comb (ψ z) o`; when it is `none` the vault is not `ok`
      (`not_ok_vaultOf`) and `hG` gives `0 = prEvent (pure False)`. Then `sampleView_le` with
      `F κ o = G (withView (offVault w o H) (comb κ o))`.
    * `sample_le`, `ideal_le`: `sampleView_le` and `idealView_le` with the view `fun _ => ()`
      of the type `Unit`, which every permutation keeps, and `symmetricFix_of_symmetric`; the
      draw of tries that the continuation does not read is dropped
      (`OracleComp.prEvent_bind_const`), and a vault with the view `()` is the vault. -/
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
theorem firstTry_perm {C : ℕ} {σ : Y → Y} {τ : R → R}
    (h : ∀ y, decode (σ y) = (decode y).map τ) (w : Fin (C + 1) → Y) :
    firstTry decode (fun c => σ (w c)) = (firstTry decode w).map τ := by
  unfold firstTry
  simp only [h]
  generalize List.finRange (C + 1) = l
  induction l with
  | nil => rfl
  | cons a l ih => cases hd : decode (w a) <;> simp [hd, ih]

end FavKey

end Introspection.Malleable.Chain

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-- The vault with a further value `x` among its other values: the values that the adversary
    receives beside the commitments and the top bits. -/
def withView {E : ℕ} {B W X : Type} (v : Vault E B W) (x : X) : Vault E B (W × X) :=
  ⟨v.key, (v.other, x), v.ok⟩

/-! ## The factorization for a view of the tries -/

section factor
variable {Y R Θ : Type} {E C : ℕ} [Fintype Y] [SampleableType Y] [DecidableEq R]
  (decode : Y → Option R)

omit [Fintype Y] [SampleableType Y] in
/-- A permutation of the tries exchanges any two decoded values, keeps the others, and fixes
    every try that decode rejects. -/
def SymmetricFix : Prop :=
  ∀ r r' : R, ∃ σ : Equiv.Perm Y, (∀ y, decode (σ y) = (decode y).map (Equiv.swap r r')) ∧
    ∀ y, decode y = none → σ y = y

omit [Fintype Y] [SampleableType Y] [DecidableEq R] in
/-- A view `ψ` of the tries that is unchanged by every family of permutations of the tries of
    the scalars that fix the rejected tries and keep the accepted tries accepted. -/
def ViewInv (ψ : (Fin E × Fin (C + 1) → Y) → Θ) : Prop :=
  ∀ σ : Fin E → Equiv.Perm Y, (∀ i y, decode y = none → σ i y = y) →
    (∀ i y, (decode (σ i y)).isSome = (decode y).isSome) → ∀ z, ψ (fun p => σ p.1 (z p)) = ψ z

/-- Every vector of offsets has the same probability together with any event of the view:
    permute the tries of each scalar. -/
theorem viewSamples_const {ψ : (Fin E × Fin (C + 1) → Y) → Θ} (hsym : SymmetricFix decode)
    (hψ : ViewInv decode ψ) (P : Θ → Prop) (r r' : Fin E → R) :
    Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[P (ψ z) ∧ samples decode z = some r] =
      Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[P (ψ z) ∧ samples decode z = some r'] := by
  choose σ hσ using fun i => hsym (r i) (r' i)
  refine (prEvent_congr _ _ (fun z => P (ψ (Equiv.piCongrRight
      (fun p : Fin E × Fin (C + 1) => σ p.1) z)) ∧
      samples decode (Equiv.piCongrRight (fun p : Fin E × Fin (C + 1) => σ p.1) z) = some r')
      fun z => ?_).trans
    (@prEvent_uniform_perm _ _ instSampleableTypePiFintype
      (Equiv.piCongrRight fun p : Fin E × Fin (C + 1) => σ p.1)
      fun z => P (ψ z) ∧ samples decode z = some r')
  have hc : ψ (Equiv.piCongrRight (fun p : Fin E × Fin (C + 1) => σ p.1) z) = ψ z :=
    hψ σ (fun i => (hσ i).2) (fun i y => by rw [(hσ i).1, Option.isSome_map]) z
  rw [hc]
  refine and_congr_right fun _ => ?_
  simp only [samples, allSome_eq_some, Equiv.piCongrRight_apply, Pi.map_apply]
  refine forall_congr' fun i => ?_
  rw [firstTry_perm decode (hσ i).1]
  simp only [Option.map_eq_some_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right,
    exists_eq_right]

/-- The factorization: given that every scalar accepts a try, the vector of offsets is uniform
    whatever the event of the view. -/
theorem viewSamples_factor [Fintype R] {ψ : (Fin E × Fin (C + 1) → Y) → Θ}
    (hsym : SymmetricFix decode) (hψ : ViewInv decode ψ) (P : Θ → Prop) (r : Fin E → R) :
    Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[P (ψ z) ∧ samples decode z = some r] =
      Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[
        P (ψ z) ∧ (samples decode z).isSome] * (Fintype.card (Fin E → R) : ℝ≥0∞)⁻¹ := by
  classical
  have hsum : ∑ r' : Fin E → R, Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[
        P (ψ z) ∧ samples decode z = some r'] =
      Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[P (ψ z) ∧ (samples decode z).isSome] := by
    rw [← prEvent_exists_finset_eq_sum Finset.univ _
      (fun r' z => P (ψ z) ∧ samples decode z = some r')
      fun _ _ _ _ _ h h' => Option.some_injective _ (h.2.symm.trans h'.2)]
    refine prEvent_congr _ _ _ fun z => ?_
    simp [Option.isSome_iff_exists]
  rw [Finset.sum_congr rfl fun r' _ => viewSamples_const decode hsym hψ P r' r, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have h0 : (Fintype.card (Fin E → R) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨r⟩).ne'
  rw [← hsum, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel h0 (by simp), one_mul]

/-- Given that every scalar accepts a try, the offsets are uniform and independent of the view:
    a continuation of the view and the offsets has at most its probability on a view of its
    own and uniform offsets. -/
theorem sampleView_le [Fintype R] [SampleableType R] [Fintype Θ]
    {ψ : (Fin E × Fin (C + 1) → Y) → Θ} (hsym : SymmetricFix decode) (hψ : ViewInv decode ψ)
    (F : Θ → (Fin E → R) → ProbComp Prop) :
    prEvent (draw (Fin E × Fin (C + 1)) Y >>= fun z =>
        (samples decode z).elim (pure False) (F (ψ z))) ≤
      prEvent ($ᵗ (Fin E → R) >>= fun o => draw (Fin E × Fin (C + 1)) Y >>= fun z =>
        F (ψ z) o) := by
  have h0 : prEvent (pure False : ProbComp Prop) = 0 := by simp
  rw [prEvent_bind_bind_swap ($ᵗ (Fin E → R))]
  have hmapL : (draw (Fin E × Fin (C + 1)) Y >>= fun z =>
        (samples decode z).elim (pure False) (F (ψ z))) =
      ((fun z => (ψ z, samples decode z)) <$> draw (Fin E × Fin (C + 1)) Y) >>=
        fun q => q.2.elim (pure False) (F q.1) := by rw [bind_map_left]
  have hmapR : (draw (Fin E × Fin (C + 1)) Y >>= fun z => $ᵗ (Fin E → R) >>= F (ψ z)) =
      (ψ <$> draw (Fin E × Fin (C + 1)) Y) >>= fun κ => $ᵗ (Fin E → R) >>= F κ := by
    rw [bind_map_left]
  rw [hmapL, hmapR, CommitReveal.prEvent_bind_eq_sum, CommitReveal.prEvent_bind_eq_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun κ _ => ?_
  rw [Fintype.sum_option, CommitReveal.prEvent_bind_eq_sum ($ᵗ (Fin E → R)) (F κ)]
  simp only [Option.elim_none, Option.elim_some, h0, mul_zero, zero_add, prEvent_map,
    SampleableType.prEvent_uniformSample_eq_singleton, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_assoc]
  gcongr
  calc _ = Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[
          (fun θ => θ = κ) (ψ z) ∧ samples decode z = some r] :=
        prEvent_congr _ _ _ fun z => by simp
    _ = Pr{let z ← draw (Fin E × Fin (C + 1)) Y}[
          (fun θ => θ = κ) (ψ z) ∧ (samples decode z).isSome] *
          (Fintype.card (Fin E → R) : ℝ≥0∞)⁻¹ :=
        viewSamples_factor decode hsym hψ (fun θ => θ = κ) r
    _ ≤ _ := by
        gcongr
        exact prEvent_mono _ _ _ fun z h => h.1

end factor

/-- A symmetric decoding on a finite type has permutations that also fix every rejected try:
    keep the permutation on the accepted tries, which it maps among themselves, and fix the
    others. -/
theorem symmetricFix_of_symmetric {Y R : Type} [Finite Y] [DecidableEq R] {decode : Y → Option R}
    (h : Symmetric decode) : SymmetricFix decode := by
  intro r r'
  obtain ⟨σ, hσ⟩ := h r r'
  have hA : ∀ y, decode (σ y) = none ↔ decode y = none := fun y => by
    rw [hσ]
    cases decode y <;> simp
  classical
  let f : Y → Y := fun y => if decode y = none then y else σ y
  have hf : Function.Injective f := by
    intro y y' hyy
    by_cases hy : decode y = none <;> by_cases hy' : decode y' = none <;>
      simp only [f, hy, hy', ite_true, ite_false] at hyy
    · exact hyy
    · exact absurd (hyy ▸ hy) (mt (hA y').1 hy')
    · exact absurd (hyy ▸ hy') (mt (hA y).1 hy)
    · exact σ.injective hyy
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : decode y = none
    · simp [f, hy]
    · simp only [Equiv.ofBijective_apply, f, hy, ite_false]
      exact hσ y
  · simp [f, hy]

/-! ## The vault with a view -/

section viewvault
variable {Mn I R B D Y Θ : Type} {E C : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (decode : Y → Option R) (sec : (I → Y) → Fin E → R → B)
  (okc : (I → Y) → Prop) [Inhabited R] (Φ : (Fin E × Fin (C + 1) → Y) → Θ)

/-- The vault of the item values `v` (`vaultOf`), with the view `Φ` of the values of its scalar
    items among its other values. -/
def viewOf (v : Item I E C → Y) (H : Pt D Mn Y (Item I E C) → Y) :
    Vault E B ((I → Y) × Θ) :=
  withView (vaultOf len enc dec decode sec okc v H) (Φ (scalOf v))

end viewvault

/-! ## Uniform item values -/

section ideal
variable {Mn I R B D Y Θ Θψ : Type} {E C : ℕ} [Fintype Y] [SampleableType Y] [Fintype R]
  [SampleableType R] [DecidableEq R] [Inhabited R] [Fintype I] [DecidableEq I] [Fintype Θψ]
  (decode : Y → Option R) (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (sec : (I → Y) → Fin E → R → B) (okc : (I → Y) → Prop)

/-- An event of the vault with the view `Φ` that fails when the vault is not `ok` has, under
    uniform item values, at most its probability under uniform other values, uniform offsets
    and a view `ψ` of tries of their own, when `Φ` is `ψ` and a function of the offsets. -/
theorem idealView_le (hsym : SymmetricFix decode) {ψ : (Fin E × Fin (C + 1) → Y) → Θψ}
    (hψ : ViewInv decode ψ) (comb : Θψ → (Fin E → R) → Θ)
    (Φ : (Fin E × Fin (C + 1) → Y) → Θ)
    (hΦ : ∀ z o, samples decode z = some o → Φ z = comb (ψ z) o)
    (H : Pt D Mn Y (Item I E C) → Y) (G : Vault E B ((I → Y) × Θ) → ProbComp Prop)
    (hG : ∀ v, ¬ v.ok → prEvent (G v) = 0) :
    prEvent (idealGen (viewOf len enc dec decode sec okc Φ) H >>= G) ≤
      prEvent (draw I Y >>= fun w => $ᵗ (Fin E → R) >>= fun o =>
        draw (Fin E × Fin (C + 1)) Y >>= fun z =>
          G (withView (offVault len enc dec sec okc w o H) (comb (ψ z) o))) := by
  have hl : idealGen (viewOf len enc dec decode sec okc Φ) H >>= G =
      draw (Item I E C) Y >>= fun u => G (viewOf len enc dec decode sec okc Φ u H) := by
    simp only [idealGen, bind_assoc, pure_bind]
  rw [hl, prEvent_draw_item]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun w _ => Eq.trans_le ?_
    (sampleView_le decode hsym hψ fun κ o =>
      G (withView (offVault len enc dec sec okc w o H) (comb κ o)))
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun z => ?_
  cases h : samples decode z with
  | none =>
    exact (hG (viewOf len enc dec decode sec okc Φ (Sum.elim w z) H)
      (not_ok_vaultOf len enc dec decode sec okc (v := Sum.elim w z) h H)).trans (by simp)
  | some o =>
    refine congrArg prEvent (congrArg G ?_)
    unfold viewOf
    rw [vaultOf_of_samples len enc dec decode sec okc (v := Sum.elim w z) h H]
    have hz : scalOf (Sum.elim w z : Item I E C → Y) = z := rfl
    rw [hz, hΦ z o h]
    rfl

end ideal

end Introspection.PQSB

namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace FavKey
open Fav Derive

variable {Mn I R B D Y : Type} {E C : ℕ} [Fintype Y] [SampleableType Y] [Fintype R]
  [SampleableType R] [DecidableEq R] (decode : Y → Option R)

/-- Given that every entry accepts a try, the offsets are independent and uniform. -/
theorem sample_le (hsym : Symmetric decode) (F : (Fin E → R) → ProbComp Prop) :
    prEvent (draw (Fin E × Fin (C + 1)) Y >>= fun z => (samples decode z).elim (pure False) F) ≤
      prEvent ($ᵗ (Fin E → R) >>= F) :=
  (Introspection.PQSB.sampleView_le (ψ := fun _ : Fin E × Fin (C + 1) → Y => ()) decode
    (Introspection.PQSB.symmetricFix_of_symmetric hsym) (fun _ _ _ _ => rfl) fun _ => F).trans
    (le_of_eq (CommitReveal.prEvent_bind_congr' _ _ _ fun _ => OracleComp.prEvent_bind_const _ _))

/-- An event of the vault that fails when the vault is not `ok` has, under uniform item
    values, at most its probability under uniform other values and uniform offsets. -/
theorem ideal_le [Inhabited R] [Fintype I] [DecidableEq I] (len : Fin E → ℕ)
    (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (sec : (I → Y) → Fin E → R → B)
    (okc : (I → Y) → Prop) (hsym : Symmetric decode) (H : Pt D Mn Y (Item I E C) → Y)
    (G : Vault E B (I → Y) → ProbComp Prop) (hG : ∀ v, ¬ v.ok → prEvent (G v) = 0) :
    prEvent (idealGen (vaultOf len enc dec decode sec okc) H >>= G) ≤
      prEvent (offGen len enc dec sec okc H >>= G) := by
  have hl : idealGen (vaultOf len enc dec decode sec okc) H >>= G =
      idealGen (Introspection.PQSB.viewOf len enc dec decode sec okc fun _ => ()) H >>=
        fun v => G ⟨v.key, v.other.1, v.ok⟩ := by
    simp only [idealGen, bind_assoc, pure_bind]
    rfl
  have hr : offGen len enc dec sec okc H >>= G = draw I Y >>= fun w =>
      $ᵗ (Fin E → R) >>= fun o => G (offVault len enc dec sec okc w o H) := by
    simp only [offGen, bind_assoc, pure_bind]
  rw [hl, hr]
  refine (Introspection.PQSB.idealView_le decode len enc dec sec okc
    (Introspection.PQSB.symmetricFix_of_symmetric hsym)
    (ψ := fun _ : Fin E × Fin (C + 1) → Y => ()) (fun _ _ _ _ => rfl) (fun _ _ => ())
    (fun _ => ()) (fun _ _ _ => rfl) H _ fun v hv => hG _ hv).trans (le_of_eq ?_)
  exact CommitReveal.prEvent_bind_congr' _ _ _ fun w =>
    CommitReveal.prEvent_bind_congr' _ _ _ fun o => OracleComp.prEvent_bind_const _ _

end FavKey

end Introspection.Malleable.Chain
