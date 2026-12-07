import Introspection.PQSB.FavillaKeyMultiBasic

/-! The probability that the Favilla KEY returns every vault of several vaults of the same
    words.

    * `ckeyMulti_le`: on uniform other values, some vault has no accepted co-signature key with
      probability at most `V·2^-127` (a union over the vaults).
    * `favillaKeyMulti_okNotInj_le`: the KEY derives the vaults with two equal commitments (in a
      vault or in two vaults) with probability at most `collMulti N`.
    * `favilla_key_multi_notMade_le`: the KEY does not return the vaults with all `N`
      commitments pairwise distinct (`Vault.made`) with probability at most
      `V·2^-127 + N·ρ^(C + 1) + collMulti N`, for the fraction `ρ` of the tries that the
      sampler rejects.
    * `favilla_key_multi_made`: the KEY returns every vault (`madeAll`: every try succeeded, the
      commitments of each vault pairwise distinct) with probability at least
      `1 - (V·2^-127 + N·ρ^(C + 1) + collMulti N)`.

    Proof plan: that of `favilla_key_made` (`PQSB/FavillaKey.lean`), whose steps are the lemmas
    `favillaGen_notOk_le` and `favillaGen_okNotInj_le` of that file, for `N` entries and any
    acceptance `okc` of the other values: here `ckeyOkMulti ck`, with `ckeyMulti_le` for its
    failure, and `offGenMulti_not_injective` for equal commitments. `Vault.made` fails when a
    try fails or when two commitments are equal; the bound for the second case is
    `collMulti N`, the probability that any two of the `N` commitments are equal, those of two
    vaults included. `Vault.made` implies `madeAll`, not conversely: the bound on the failure
    of `Vault.made` covers the failure of `madeAll` (`favilla_key_multi_made`) and is not
    sharper for it. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

section made
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N V C t : ℕ}

omit [Fintype Mn] [DecidableEq Mn] in
/-- On uniform other values, some vault has no accepted co-signature key with probability at
    most `V·2^-127`. -/
theorem ckeyMulti_le (ck : Fin V → Fin (C + 1) → I) :
    Pr{let w ← draw I Answer}[¬ ckeyOkMulti ck w] ≤ (V : ℝ≥0∞) * (2 ^ 127)⁻¹ := by
  classical
  refine le_trans (prEvent_mono _ _ (fun w => ∃ a, ¬ ckeyOk (ck a) w)
    fun w hw => not_forall.mp hw) ?_
  have h := prEvent_exists_le_card_mul (draw I Answer) (fun a w => ¬ ckeyOk (ck a) w)
    (ε := (2 ^ 127 : ℝ≥0∞)⁻¹) fun a => ckey_le (ck a)
  rwa [Fintype.card_fin] at h

/-- The KEY derives the vaults but two commitments are equal: probability at most
    `collMulti N`. -/
theorem favillaKeyMulti_okNotInj_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin N → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t) :
    Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
        let v ← (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).keygen H}[
      v.ok ∧ ¬ Function.Injective v.key.2] ≤ collMulti N :=
  favillaGen_okNotInj_le Lw E₀ cells (ckeyOkMulti ck) mnemonic allowed adm ht _
    (offGenMulti_not_injective (Mn := Mn) (C := C) Lw E₀ hm cells (ckeyOkMulti ck))

/-- The KEY does not return the vaults with all `N` commitments pairwise distinct
    (`Vault.made`: some try failed, or two commitments, of a vault or of two vaults, are
    equal) with probability at most `V·2^-127 + N·ρ^(C + 1) + collMulti N`, for the fraction
    `ρ = (2^k - m)/2^k` of the tries that the sampler rejects. -/
theorem favilla_key_multi_notMade_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin N → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t) :
    Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
        let v ← (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).keygen H}[
      ¬ v.made] ≤
      (V : ℝ≥0∞) * (2 ^ 127)⁻¹ + (N : ℝ≥0∞) *
        (((2 ^ keyBits Lw E₀ - freeWidth Lw E₀ : ℕ) : ℝ≥0∞) / 2 ^ keyBits Lw E₀) ^ (C + 1) +
        collMulti N := by
  rw [prEvent_two]
  refine (prEvent_mono _ _ (fun v => ¬ v.ok ∨ (v.ok ∧ ¬ Function.Injective v.key.2))
    fun v h => ?_).trans ((prEvent_or_le _ _ _).trans ?_)
  · by_cases hv : v.ok
    exacts [Or.inr ⟨hv, fun hi => h ⟨hv, hi⟩⟩, Or.inl hv]
  · rw [← prEvent_two, ← prEvent_two]
    exact add_le_add (favillaGen_notOk_le Lw E₀ cells (ckeyOkMulti ck) mnemonic allowed adm ht _
      (ckeyMulti_le ck)) (favillaKeyMulti_okNotInj_le Lw E₀ hm cells ck mnemonic allowed adm ht)

/-- The KEY returns every vault (every try succeeded, the commitments of each vault pairwise
    distinct) with probability at least `1 - (V·2^-127 + N·ρ^(C + 1) + collMulti N)`, for the
    fraction `ρ = (2^k - m)/2^k` of the tries that the sampler rejects. -/
theorem favilla_key_multi_made (vault : Fin N → Fin V) (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin N → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t) :
    1 - ((V : ℝ≥0∞) * (2 ^ 127)⁻¹ + (N : ℝ≥0∞) *
        (((2 ^ keyBits Lw E₀ - freeWidth Lw E₀ : ℕ) : ℝ≥0∞) / 2 ^ keyBits Lw E₀) ^ (C + 1) +
        collMulti N) ≤
      madeAllProb vault (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) := by
  unfold madeAllProb
  rw [prEvent_two]
  refine one_sub_le_prEvent _ _ _ ?_
  refine (prEvent_mono _ _ (fun v => ¬ v.made) fun v h hv => h ⟨hv.1, fun a => hv.2.injOn⟩).trans ?_
  rw [← prEvent_two]
  exact favilla_key_multi_notMade_le Lw E₀ hm cells ck mnemonic allowed adm ht

end made

end Introspection.PQSB
