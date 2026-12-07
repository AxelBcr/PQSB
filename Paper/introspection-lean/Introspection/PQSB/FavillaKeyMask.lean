import Introspection.PQSB.FavillaKeyBasic

/-! The Favilla KEY on PQSB-segwit: the masked tries and the co-signature key.

    * `freeWidth_lt_keyBits`, `keyBits_le`: the free width is below `2^keyBits`, and
      `keyBits ≤ 256`.
    * `keyTry_symmetric`: a permutation of the answers exchanges any two accepted offsets.
    * `keyTry_reject`: the fraction of the answers that a try rejects is `(2^k - m)/2^k`.
    * `ckey_le`: on uniform other values the co-signature key is never accepted with
      probability at most `2^-127`.

    Proof plan.
    * `freeWidth_lt_keyBits`: `Nat.lt_size_self`. `keyBits_le`: `Nat.size_le` and
      `freeWidth Lw E < 2^256` (`freeWidth ≤ width ≤ hi - lo + 1 ≤ (curveOrder - 1)/2 + 1`;
      `width Lw 0 = 0`; `norm_num [curveOrder]` for the last step).
    * A split of the answers. `aval` is a bijection `Answer ≃ Fin (2^256)`
      (`aval_injective`, `aval_lt`, `card_answer`; or `finFunctionFinEquiv` with `Fin.revPerm`),
      and `Fin (2^256) ≃ Fin (2^(256 - k)) × Fin (2^k)` (`finProdFinEquiv.symm` after
      `finCongr`, `pow_add`, `Nat.sub_add_cancel hk`), whose second part is `aval y % 2^k`
      (`finProdFinEquiv_symm_apply`, `Fin.modNat`). Call it `maskSplit k hk`.
    * `keyTry_symmetric`: for `r r' : Fin m` let `τ = Equiv.swap (Fin.castLE hm r)
      (Fin.castLE hm r')` on `Fin (2^k)` and `σ = (maskSplit k hk).trans ((Equiv.refl _).prodCongr
      τ) |>.trans (maskSplit k hk).symm`. Then `aval (σ y) % 2^k = τ (aval y % 2^k)`; `τ` maps the
      values below `m` to values below `m` and fixes the others, so
      `keyTry k m (σ y) = (keyTry k m y).map (Equiv.swap r r')` (cases on `aval y % 2^k < m`,
      `Equiv.swap_apply_def`, `Fin.ext_iff`).
    * `keyTry_reject`: through `maskSplit`, the rejected answers are `univ ×ˢ {x | m ≤ x}`, of
      size `2^(256 - k)·(2^k - m)` (`Fintype.card_congr`, `Finset.card_product`,
      `Fin.card_filter_le` or a count of `Finset.Ico`); `Fintype.card Answer = 2^256 =
      2^(256 - k)·2^k`; cancel `2^(256 - k)` (`ENNReal.mul_div_mul_left`).
    * `ckey_le`: `¬ ckeyOk ck w` implies `¬ keyValid (w (ck 0))` (`prEvent_mono`); the value at
      one item of uniform values is uniform (`CommitReveal.prEvent_resample (ck 0)`,
      `Function.update_self`, `OracleComp.prEvent_bind_const`; `draw` is `$ᵗ`); through
      `avalEquiv`, the invalid answers are the `x < 2^256` with `x < 1` or `curveOrder ≤ x`, at
      most `1 + (2^256 - curveOrder) ≤ 2^129` of them (`Fin.card_filter_val_lt`), and
      `2^129/2^256 = 2^-127`. The count never names a member of a set of answers: the linter
      reduces the type of such a hypothesis, which enumerates all answers. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
open scoped ENNReal

theorem freeWidth_lt_keyBits (Lw E : ℕ) : freeWidth Lw E < 2 ^ keyBits Lw E :=
  Nat.lt_size_self _

theorem keyBits_le (Lw E : ℕ) : keyBits Lw E ≤ 256 := by
  refine Nat.size_le.mpr ?_
  have h1 : freeWidth Lw E ≤ hi Lw - lo Lw + 1 :=
    (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
  have h2 : hi Lw ≤ (curveOrder - 1) / 2 := Nat.sub_le _ _
  have h3 : (curveOrder - 1) / 2 + 1 < 2 ^ 256 := by norm_num [curveOrder]
  omega

/-- The answers as the integers below `2^256`, through `aval`. -/
noncomputable def avalEquiv : Answer ≃ Fin (2 ^ 256) :=
  Equiv.ofBijective (fun y => ⟨aval y, aval_lt y⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => aval_injective (Fin.mk.inj_iff.mp h), by rw [card_answer, Fintype.card_fin]⟩)

/-- An answer split into its high `256 - k` bits and its low `k` bits. -/
noncomputable def maskSplit (k : ℕ) (hk : k ≤ 256) :
    Answer ≃ Fin (2 ^ (256 - k)) × Fin (2 ^ k) :=
  avalEquiv.trans ((finCongr (by rw [← pow_add, Nat.sub_add_cancel hk])).trans
    finProdFinEquiv.symm)

theorem maskSplit_snd (k : ℕ) (hk : k ≤ 256) (y : Answer) :
    ((maskSplit k hk y).2 : ℕ) = aval y % 2 ^ k := by
  simp [maskSplit, avalEquiv, Fin.coe_modNat]

/-- A permutation of the answers exchanges any two accepted offsets of a masked try. -/
theorem keyTry_symmetric {k m : ℕ} (hk : k ≤ 256) (hm : m ≤ 2 ^ k) : Symmetric (keyTry k m) := by
  intro r r'
  let τ := Equiv.swap (Fin.castLE hm r) (Fin.castLE hm r')
  have key : ∀ x : Fin (2 ^ k), (if h : (τ x : ℕ) < m then some (⟨τ x, h⟩ : Fin m) else none) =
      (if h : (x : ℕ) < m then some (⟨x, h⟩ : Fin m) else none).map (Equiv.swap r r') := by
    intro x
    rw [apply_dite (Option.map (Equiv.swap r r'))]
    simp only [Option.map_some, Option.map_none, τ, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff]
  refine ⟨((maskSplit k hk).trans ((Equiv.refl _).prodCongr τ)).trans (maskSplit k hk).symm,
    fun y => ?_⟩
  have hv : aval ((((maskSplit k hk).trans ((Equiv.refl _).prodCongr τ)).trans
      (maskSplit k hk).symm) y) % 2 ^ k = (τ (maskSplit k hk y).2 : ℕ) := by
    rw [← maskSplit_snd k hk]
    simp
  unfold keyTry
  rw [hv, ← maskSplit_snd k hk y]
  exact key _

/-- A masked try rejects the fraction `(2^k - m)/2^k` of the answers. -/
theorem keyTry_reject {k m : ℕ} (hk : k ≤ 256) (hm : m ≤ 2 ^ k) :
    ((Finset.univ.filter fun y => (keyTry k m y).isNone).card : ℝ≥0∞) /
        Fintype.card Answer = ((2 ^ k - m : ℕ) : ℝ≥0∞) / 2 ^ k := by
  have hc : (Finset.univ.filter fun y => (keyTry k m y).isNone).card =
      2 ^ (256 - k) * (2 ^ k - m) := by
    rw [Finset.card_equiv (maskSplit k hk)
      (t := Finset.univ ×ˢ Finset.univ.filter fun x : Fin (2 ^ k) => ¬ (x : ℕ) < m)
      fun y => by simp [keyTry, maskSplit_snd], Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Finset.filter_not, Finset.card_univ_sdiff, Fin.card_filter_val_lt,
      Fintype.card_fin, min_eq_right hm]
  rw [hc, card_answer, show 2 ^ 256 = 2 ^ (256 - k) * 2 ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk], Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

/-- On uniform other values, no try of the co-signature key is a secret key with probability
    at most `2^-127`. -/
theorem ckey_le {I : Type} [Fintype I] [DecidableEq I] {C : ℕ} (ck : Fin (C + 1) → I) :
    Pr{let w ← draw I Answer}[¬ ckeyOk ck w] ≤ (2 ^ 127)⁻¹ := by
  classical
  refine (prEvent_mono _ _ (fun w => ¬ keyValid (w (ck 0))) fun w h hv => h ⟨0, hv⟩).trans ?_
  have hu : Pr{let w ← draw I Answer}[¬ keyValid (w (ck 0))] =
      Pr{let u ← $ᵗ Answer}[¬ keyValid u] := by
    unfold draw
    rw [map_eq_bind_pure_comp, CommitReveal.prEvent_resample (ck 0)]
    simp only [Function.comp_apply, Function.update_self]
    rw [map_eq_bind_pure_comp]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun u => OracleComp.prEvent_bind_const _ _
  have hc : (Finset.univ.filter fun u => ¬ keyValid u).card ≤ 2 ^ 129 := by
    rw [Finset.card_equiv avalEquiv
      (t := (Finset.univ.filter fun x : Fin (2 ^ 256) => (x : ℕ) < 1) ∪
        Finset.univ.filter fun x : Fin (2 ^ 256) => ¬ (x : ℕ) < curveOrder)
      fun y => by simp [keyValid, avalEquiv]; omega]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Fin.card_filter_val_lt, Finset.filter_not, Finset.card_univ_sdiff,
      Fin.card_filter_val_lt, Fintype.card_fin]
    norm_num [curveOrder]
  rw [hu, SampleableType.prEvent_uniformSample, card_answer, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ (2 : ℝ≥0∞) ^ 129 / 2 ^ 256 := ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ = (2 ^ 127)⁻¹ := by
      rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 129 * 2 ^ 127 by rw [← pow_add], ← one_div,
        ← ENNReal.mul_div_mul_left 1 (2 ^ 127) (c := 2 ^ 129) (by simp) (by simp), mul_one]

end Introspection.PQSB
