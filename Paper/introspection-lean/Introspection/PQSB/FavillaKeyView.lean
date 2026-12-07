import Introspection.PQSB.FavillaKey

/-! The Favilla KEY when the adversary observes the run of its scalar sampler: the machinery
    that `PQSB/FavillaKeyTiming.lean` (the accepted counters) and `PQSB/FavillaKeyCmp.lean` (the
    counters and the comparison of every try with `spread`) share. Nothing here fixes what the
    adversary observes: a view `Φ` of the values `z (i, c)` of the scalar tries, held in the
    vault among its other values.

    * `withView`, `viewLeak`, `viewOf`, `viewRoot`, `viewSeed`, `viewGen`, `favillaKeyView`: the
      vault of the KEY (`vaultOf`) with the view `Φ` of its scalar values among its other values,
      and the KEY with that vault; the adversary of `viewLeak` receives, beside the commitments,
      `s >> 204` of every scalar and the other values of the vault: the values of the other
      items, and the view. `madeProb_view`: the view does not change `Pr[made]`;
      `advantageMade_view_forget`: an adversary that ignores the view has the advantage that it
      has against `favillaKey` (`keyLeak`).
    * `firstCtr`, `ctrsOf`: the accepted counter of every scalar, the first view.
    * `SymmetricFix`, `ViewInv`, `viewSamples_const`, `viewSamples_factor`, `sampleView_le`: for
      a view `ψ` of the tries that permutations of the tries of each scalar which exchange two
      accepted offsets and fix the rejected tries do not change, the offsets are uniform and
      independent of `ψ` given that every scalar accepts a try (the factorization).
      `sampleView_le` generalizes `sample_le` (`Chain/FavKeySample.lean`, the trivial view).
      `symmetricFix_of_symmetric`, `keyTry_symmetricFix`: the masked sampler of the KEY is
      such a decoding.
    * `idealView_le`: an event of the vault with a view that fails when the vault is not `ok`
      has, under uniform item values, at most its probability under uniform other values and
      offsets and a view of tries of its own (it generalizes `ideal_le`).
    * `favilla_view_kdf_le`: the three KDF steps (`Derive.swap_le`, `Derive.hit_le`) for the
      vault with a view, as for the vault of the KEY: the adversary's joint win is at most its
      joint win on uniform item values, plus `Q·(κ + 2^-255)`.

    Proof plan.
    * `viewSamples_const`: for `r`, `r'` take the permutations `σ i` of `SymmetricFix` and the
      permutation `z (i, c) ↦ σ i (z (i, c))` of the tries (`Equiv.piCongrRight`); it exchanges
      the vectors of offsets `r` and `r'` and keeps `ψ` (`ViewInv`), and `draw` is uniform.
      `viewSamples_factor`: the events `samples = some r'` are disjoint
      (`prEvent_exists_finset_eq_sum`) with equal probabilities, so each has `1/|R|^E` of their
      union.
    * `sampleView_le`: as `sample_le`, with the pair `(ψ z, samples z)` in place of `samples z`.
    * `symmetricFix_of_symmetric`: the permutation of `Symmetric` maps the accepted tries among
      themselves (`decode (σ y) = (decode y).map _`), so it keeps its action on them and the
      identity elsewhere is a permutation (injective on a finite type).
    * `favilla_view_kdf_le`: `Derive.swap_le` three times and `Derive.hit_le` three times, as in
      `PQSB/FavillaKey.lean`, with `viewSeed`, `viewRoot`, `viewOf` in place of `vaultSeed`,
      `vaultRoot`, `vaultOf` (`idealGen_viewSeed`, `idealGen_viewRoot`, `readsOff_view*`).

    Not covered: what the two files that use it do not cover; see them. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-- The vault with a further value `x` among its other values: the values that the adversary
    receives beside the commitments and the top bits. -/
def withView {E : ℕ} {B W X : Type} (v : Vault E B W) (x : X) : Vault E B (W × X) :=
  ⟨v.key, (v.other, x), v.ok⟩

/-- What the adversary receives beside the commitments: `s >> 204` of every scalar, read from
    its opening, and the other values of the vault (`keyLeak` for a vault whose other values
    are those of the items). -/
noncomputable def viewLeak {E : ℕ} {W : Type} (v : Vault E Bytes W) :
    (Fin E → Fin (2 ^ 52)) × W :=
  (fun i => leakOf (v.key.1 i), v.other)

/-! ## The accepted counters -/

section sampler
variable {Y R : Type} {E C : ℕ} (decode : Y → Option R)

/-- The counter at which the sampler of one scalar stops: the first `c ≤ C` whose try `decode`
    accepts, none when it accepts no try. -/
def firstCtr (w : Fin (C + 1) → Y) : Option (Fin (C + 1)) :=
  (List.finRange (C + 1)).find? fun c => (decode (w c)).isSome

/-- The accepted counter of every scalar of the vault, from the values `z (i, c)` of its tries. -/
def ctrsOf (z : Fin E × Fin (C + 1) → Y) : Fin E → Option (Fin (C + 1)) :=
  fun i => firstCtr decode fun c => z (i, c)

/-- A permutation of the tries that keeps the acceptance of every try keeps the accepted
    counter. -/
theorem firstCtr_perm {σ : Y → Y} (h : ∀ y, (decode (σ y)).isSome = (decode y).isSome)
    (w : Fin (C + 1) → Y) : firstCtr decode (fun c => σ (w c)) = firstCtr decode w := by
  simp only [firstCtr, h]

/-- A counter is accepted exactly when a try is. -/
theorem isSome_firstCtr (w : Fin (C + 1) → Y) :
    (firstCtr decode w).isSome = (firstTry decode w).isSome := by
  rw [Bool.eq_iff_iff, firstCtr, firstTry, List.find?_isSome, List.findSome?_isSome_iff]

/-- The accepted offset is the value of the try at the accepted counter. -/
theorem firstTry_eq_bind (w : Fin (C + 1) → Y) :
    firstTry decode w = (firstCtr decode w).bind fun c => decode (w c) := by
  unfold firstTry firstCtr
  generalize List.finRange (C + 1) = l
  induction l with
  | nil => rfl
  | cons a l ih => cases hd : decode (w a) <;> simp [hd, ih]

/-- Every scalar accepts a try exactly when every scalar has an accepted counter. -/
theorem isSome_samples (z : Fin E × Fin (C + 1) → Y) :
    (samples decode z).isSome ↔ ∀ i, (ctrsOf decode z i).isSome := by
  rw [Option.isSome_iff_ne_none, samples, Ne, allSome_eq_none]
  push Not
  refine forall_congr' fun i => ?_
  rw [Option.ne_none_iff_isSome, ctrsOf, isSome_firstCtr]

end sampler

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

omit [Fintype Y] [SampleableType Y] [DecidableEq R] in
/-- The counters are such a view. -/
theorem viewInv_ctrsOf : ViewInv decode (ctrsOf (E := E) (C := C) decode) :=
  fun _ _ h _ => funext fun i => firstCtr_perm decode (h i) _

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

/-! ## The sampler of the KEY -/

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

/-- The masked sampler is a symmetric decoding in the sense of `SymmetricFix`. -/
theorem keyTry_symmetricFix {k m : ℕ} (hk : k ≤ 256) (hm : m ≤ 2 ^ k) :
    SymmetricFix (keyTry k m) :=
  symmetricFix_of_symmetric (keyTry_symmetric hk hm)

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

/-- The vault under the root `k`. -/
def viewRoot (k : Y) (H : Pt D Mn Y (Item I E C) → Y) : Vault E B ((I → Y) × Θ) :=
  viewOf len enc dec decode sec okc Φ (fun j => H (itemPt k j)) H

/-- The vault under the seed `k`. -/
def viewSeed (k : Y) (H : Pt D Mn Y (Item I E C) → Y) : Vault E B ((I → Y) × Θ) :=
  viewRoot len enc dec decode sec okc Φ (H (rootPt k)) H

/-- The KEY with the view in its vault (`keyGen`). -/
def viewGen (mnemonic : ProbComp Mn) (H : Pt D Mn Y (Item I E C) → Y) :
    ProbComp (Vault E B ((I → Y) × Θ)) := do
  let m ← mnemonic
  return viewSeed len enc dec decode sec okc Φ (H (seedPt m)) H

/-- The KEY with the view is key generation through the points of a seed. -/
theorem viewGen_eq (mnemonic : ProbComp Mn) :
    (viewGen len enc dec decode sec okc Φ mnemonic : (Pt D Mn Y (Item I E C) → Y) → _) =
      realGen mnemonic (fun m (_ : Unit) => (seedPt m : Pt D Mn Y (Item I E C)))
        fun u => viewSeed len enc dec decode sec okc Φ (u ()) := rfl

/-- The first ideal key generation is the second real one (`idealGen_seed`, with the view). -/
theorem idealGen_viewSeed [Fintype I] [SampleableType Y] :
    idealGen (fun u : Unit → Y =>
        (viewSeed len enc dec decode sec okc Φ (u ()) : (Pt D Mn Y (Item I E C) → Y) → _)) =
      realGen unitDraw (fun k (_ : Unit) => (rootPt k : Pt D Mn Y (Item I E C)))
        fun u => viewRoot len enc dec decode sec okc Φ (u ()) := by
  funext H
  simp [idealGen, realGen, unitDraw, viewSeed]

/-- The second ideal key generation is the third real one (`idealGen_root`, with the view). -/
theorem idealGen_viewRoot [Fintype I] [SampleableType Y] :
    idealGen (fun u : Unit → Y =>
        (viewRoot len enc dec decode sec okc Φ (u ()) : (Pt D Mn Y (Item I E C) → Y) → _)) =
      realGen unitDraw (itemPt : Y → Item I E C → Pt D Mn Y (Item I E C))
        (viewOf len enc dec decode sec okc Φ) := by
  funext H
  simp [idealGen, realGen, unitDraw, viewRoot]

/-- The vault with the view reads the oracle only off the item points. -/
theorem readsOff_viewOf (v : Item I E C → Y) :
    ReadsOff (itemPt : Y → Item I E C → Pt D Mn Y (Item I E C))
      (viewOf len enc dec decode sec okc Φ v) :=
  fun H H' h => by
    unfold viewOf
    rw [readsOff_vaultOf len enc dec decode sec okc v H H' h]

/-- The same under the root. -/
theorem readsOff_viewRoot (u : Unit → Y) :
    ReadsOff (fun k (_ : Unit) => (rootPt k : Pt D Mn Y (Item I E C)))
      (viewRoot len enc dec decode sec okc Φ (u ())) := by
  intro H H' h
  have hi : (fun j => H (itemPt (u ()) j)) = fun j => H' (itemPt (u ()) j) :=
    funext fun j => h _ fun _ _ h => by cases h
  have hv := readsOff_vaultRoot len enc dec decode sec okc u H H' h
  unfold vaultRoot at hv
  unfold viewRoot viewOf
  rw [hv, hi]

/-- The same under the seed. -/
theorem readsOff_viewSeed (u : Unit → Y) :
    ReadsOff (fun m (_ : Unit) => (seedPt m : Pt D Mn Y (Item I E C)))
      (viewSeed len enc dec decode sec okc Φ (u ())) := by
  intro H H' h
  have hr : H (rootPt (u ())) = H' (rootPt (u ())) := h _ fun _ _ h => by cases h
  have hi : ∀ r, (fun j => H (itemPt r j)) = fun j => H' (itemPt r j) :=
    fun r => funext fun j => h _ fun _ _ h => by cases h
  have hv := readsOff_vaultSeed len enc dec decode sec okc u H H' h
  unfold vaultSeed vaultRoot at hv
  unfold viewSeed viewRoot viewOf
  rw [hv, hr, hi]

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

/-! ## The KEY with a view -/

section scheme
variable {Mn I Θ : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The Favilla KEY (`favillaKey`) whose vault also holds the view `Φ` of the values of its
    scalar tries. -/
noncomputable def favillaKeyView (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I E C) Answer (Vault E Bytes ((I → Answer) × Θ)) (Fin E → Bytes)
      (Sel E) Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (viewGen segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
      (keySec Lw cells) (ckeyOk ck) Φ mnemonic)

/-- The adversary's joint win against the KEY with a view on uniform item values (the last
    ideal key generation of the KDF steps). -/
noncomputable def idealViewAdv (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × Θ))) (Sel E) Bytes t) : ℝ≥0∞ :=
  Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key
      (idealGen (viewOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)))
      viewLeak adv}[
    wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key
      (idealGen (viewOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)))
      w.1 w.2.1 w.2.2 ∧ w.2.1.made]

/-- The KDF steps for the KEY with a view: the adversary's joint win is at most its joint win on
    uniform item values, plus `Q·(κ + 2^-255)` (the seed, the root and the items are queried
    with that probability). -/
theorem favilla_view_kdf_le (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × Θ))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) viewLeak adv ≤
      idealViewAdv Lw cells ck Φ allowed adm ht adv + (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) := by
  have e1 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun m _ e k b => seedPt_ne (enc segwitTag) m e k b)
    (fun u => viewSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    (readsOff_viewSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Vault.made
  have e2 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun r _ e k b => rootPt_ne (enc segwitTag) r e k b)
    (fun u => viewRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    (readsOff_viewRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Vault.made
  have e3 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (itemPt : Answer → Item I E C → FavPoint Mn I E C)
    allowed adm ht
    (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
    (fun r j e k b => itemPt_ne (enc segwitTag) r j e k b)
    (viewOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    (readsOff_viewOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Vault.made
  rw [idealGen_viewSeed] at e1
  rw [idealGen_viewRoot] at e2
  have h1 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    allowed adm ht seedPt_injective κ hκ
    (fun u => viewSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    Vault.key viewLeak adv Q hQ
  have h2 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    allowed adm ht rootPt_injective _ (fun c => (prEvent_unitDraw c).le)
    (fun u => viewRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    Vault.key viewLeak adv Q hQ
  have h3 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (itemPt : Answer → Item I E C → FavPoint Mn I E C)
    allowed adm ht itemPt_injective _ (fun c => (prEvent_unitDraw c).le)
    (viewOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Q hQ
  calc advantageMade (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) viewLeak adv
      ≤ idealViewAdv Lw cells ck Φ allowed adm ht adv +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add le_rfl h3)) h2)) h1)
    _ = idealViewAdv Lw cells ck Φ allowed adm ht adv +
          (Q : ℝ≥0∞) * (κ + ((2 ^ 256)⁻¹ + (2 ^ 256)⁻¹)) := by
        rw [card_answer, Nat.cast_pow, Nat.cast_ofNat]
        ring
    _ = _ := by rw [inv_two_pow_add]

omit [DecidableEq Mn] [DecidableEq I] in
/-- The KEY with a view returns the vault with the probability of the KEY. -/
theorem madeProb_view (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    madeProb (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) =
      madeProb (favillaKey Lw cells ck mnemonic allowed adm ht) := by
  unfold madeProb
  simp only [favillaKeyView, favillaKey, coreScheme_keygen, viewGen, keyGen, prEvent_norm]
  rfl

omit [DecidableEq Mn] [DecidableEq I] in
/-- An adversary that ignores the view plays the game of `favilla_key_at_rest_joint` with the
    same advantage: the game with the view extends it. -/
theorem advantageMade_view_forget (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    advantageMade (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) viewLeak
        (fun p => adv (p.1, (p.2.1, p.2.2.1))) =
      advantageMade (favillaKey Lw cells ck mnemonic allowed adm ht) keyLeak adv := by
  have hw : ∀ {W : Type} (kg : (FavPoint Mn I E C → Answer) → ProbComp (Vault E Bytes W)) H k a,
      wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
        allowed adm ht Vault.key kg) H k a ↔
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) H k.key a :=
    fun kg => wins_coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key kg (keySecrets Lw cells)
  simp only [advantageMade, experimentLeak, prEvent_norm, favillaKeyView, favillaKey,
    coreScheme_keygen, coreScheme_pk, viewGen, keyGen, hw]
  rfl

end scheme

end Introspection.PQSB
