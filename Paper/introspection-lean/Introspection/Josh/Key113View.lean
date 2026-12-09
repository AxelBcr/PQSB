import Introspection.Josh.Key113
import Introspection.PQSB.FavillaKeyCmp
import Introspection.PQSB.FavillaKeyTiming

/-! The Favilla KEY at 113 commitments when the adversary also learns how long the sampler ran:
    the counters (`PQSB/FavillaKeyTiming.lean`) and where the comparison of each try with `spread`
    stopped (`PQSB/FavillaKeyCmp.lean`), for `E ≤ 126` resp. `E ≤ 120` and at `E = 113`. The proofs
    are those of the files above with `offGen_le_126` and `favilla_num_126` (`Josh/Key113.lean`);
    the old statements are untouched.

    * `favilla_key_timing_joint_126`, `favilla_key_timing_made_key_113`, `favilla_key_timing_113`:
      with the accepted counter of every scalar among what the adversary receives, the bound of
      `favilla_key_at_rest_113`: `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-125)`.
    * `obs_num_120`, `offGenObs_le_120`, `favilla_num_cmp_126`, `favilla_key_cmp_joint_120`,
      `favilla_key_cmp_made_key_113`, `favilla_key_cmp_113`: the same when the adversary also
      receives the comparison of every try that ran. The comparison takes at most 33 values, so
      the average guessing probability is `E·33·(2^-204 + 2·2^-200)`, below `2^-187` exactly when
      `E ≤ 120` (`120·33·2.0625 = 8167 < 2^13 < 121·33·2.0625`); `113` is within it.

    Scope: that of the files above (the number of tries, and the index of the first byte that
    differs in `memcmp`, as exact functions of the item values; no other side channel). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## The counters -/

section timing
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- `favilla_key_timing_joint` for `E ≤ 126`. -/
theorem favilla_key_timing_joint_126 (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × (Fin E → Option (Fin (C + 1)))))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyTiming Lw cells ck mnemonic allowed adm ht) viewLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have hQ' : ∀ p, ∀ a ∈ support (countersSim Lw adv p), a.Within Q := by
    intro p a ha
    simp only [countersSim, mem_support_bind_iff] at ha
    obtain ⟨z, _, ha⟩ := ha
    exact hQ _ a ha
  have h4 := (favillaKeyTiming_ideal_le Lw cells ck allowed adm ht adv).trans
    (offGen_le_126 hE Lw hm cells (ckeyOk ck) allowed adm ht (countersSim Lw adv) Q hQ')
  refine (favilla_view_kdf_le Lw cells ck mnemonic κ hκ allowed adm ht _ adv Q hQ).trans ?_
  rw [add_comm]
  gcongr
  exact h4.trans (favilla_num_126 hE Q)

end timing

section timingKey
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- With the counters in its vault, the KEY at 113 commitments returns it with probability at
    least `1 - 2^-126`. -/
theorem favilla_key_timing_made_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t) :
    1 - (2 ^ 126 : ℝ≥0∞)⁻¹ ≤
      madeProb (favillaKeyTiming (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) := by
  rw [madeProb_timing]
  exact favilla_key_made_key_113 cells ck mnemonic allowed adm ht

/-- The Favilla KEY at 113 commitments at rest, when the adversary also receives the accepted
    counter of every scalar, given that the KEY returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-125)`, the bound of
    `favilla_key_at_rest_113`. -/
theorem favilla_key_timing_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 113 65) Answer ((Fin 113 → Bytes) ×
      ((Fin 113 → Fin (2 ^ 52)) × ((I → Answer) × (Fin 113 → Option (Fin (65 + 1))))))
      (Sel 113) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKeyTiming (2 ^ 247 - 1) cells ck mnemonic allowed adm ht)
        viewLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 126 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key_timing_joint_126 (by norm_num) _ hm_tags_113 cells ck
          mnemonic κ hκ allowed adm ht adv Q hQ)
          (favilla_key_timing_made_key_113 cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key_113

end timingKey

/-! ## The comparisons -/

/-- `E·((m/2^204 + 2)·K)/m ≤ 2^-187` for `E ≤ 120`, `K ≤ 33` and `m ≥ 2^200` (`obs_num` for
    `E ≤ 110`). -/
theorem obs_num_120 {E K m : ℕ} (hE : E ≤ 120) (hK : K ≤ 33) (hm : 2 ^ 200 ≤ m) :
    (E : ℝ≥0∞) * ((((m / 2 ^ 204 + 2) * K : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) ≤ (2 ^ 187)⁻¹ := by
  calc _ = (E : ℝ≥0∞) * K * (((m / 2 ^ 204 + 2 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) := by
        rw [Nat.cast_mul]
        ring
    _ ≤ (120 : ℝ≥0∞) * 33 * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) :=
        mul_le_mul' (mul_le_mul' (by exact_mod_cast hE) (by exact_mod_cast hK)) (nIn_le hm)
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top]) (by simp)).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top]
        norm_num

section obs
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- `offGenObs_le` for `E ≤ 120`: with the observation `π` of each offset (at most `33` values)
    given to the adversary, it wins with pairwise distinct commitments with probability at most
    `favC0 E Q + favC1 E Q·2^-187`. -/
theorem offGenObs_le_120 (hE : E ≤ 120) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (okc : (I → Answer) → Prop) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (hΩ : Fintype.card Ω ≤ 33) (π : ℕ → Ω)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × ((I → Answer) × (Fin E → Option Ω))))
      (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGenObs π segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc))
        viewLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] ≤
      favC0 E Q + favC1 E Q * (2 ^ 187)⁻¹ := by
  let S : (I → Answer) → ProbComp (Fin E → Bytes) := fun w =>
    (fun o i => keySec Lw cells w i (o i)) <$> ($ᵗ (Fin E → Fin (freeWidth Lw E)))
  have hw : ∀ w : I → Answer,
      Pr{let z ← experimentLeak (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          (S w) allowed adm ht) (fun k => fun i => (leakOf (k.1 i),
            π (unopen (k.1 i) - scalar Lw E (cells w i) 0)))
          (fun p => adv (p.1, (fun i => (p.2 i).1, (w, fun i => some (p.2 i).2))))}[
        wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (S w) allowed adm
          ht) z.1 z.2.1 z.2.2 ∧ Function.Injective z.2.1.2] ≤
        favC0 E Q + favC1 E Q * (2 ^ 187)⁻¹ := by
    intro w
    refine (cellLeak_le Lw (cells w) (obsBlock (E := E) Lw π) (fun b => (b.1.1, b.2))
      (obsBlock_free Lw π) (keySec Lw cells w) (fun _ _ => rfl)
      (fun i x => (leakOf x, π (unopen x - scalar Lw E (cells w i) 0)))
      (fun i y hy => obsBlock_leak Lw π (cells w i) hy)
      ((freeWidth Lw E / 2 ^ 204 + 2) * Fintype.card Ω) (card_image_obsBlock_le Lw π)
      allowed adm ht (fun p => adv (p.1, (fun i => (p.2 i).1, (w, fun i => some (p.2 i).2)))) Q
      fun p a ha => hQ _ a ha).trans ?_
    have hnum := obs_num_120 hE hΩ hm
    gcongr
  have hk : ∀ (s : ProbComp (Fin E → Bytes)) (H : FavPoint Mn I E C → Answer),
      (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) s allowed adm ht).keygen
        H = (do let x ← s; return (x, pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          H x)) := fun _ _ => rfl
  have hpk : ∀ (s : ProbComp (Fin E → Bytes)) (k : (Fin E → Bytes) × (Fin E → Bytes)),
      (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) s allowed adm ht :
        Scheme (FavPoint Mn I E C) Answer _ _ (Sel E) Bytes t).pk k = k.2 := fun _ _ => rfl
  simp only [experimentLeak, prEvent_norm, coreScheme_keygen, coreScheme_pk, offGenObs, offVault,
    withView, viewLeak, hk, hpk, S, obs_keySec] at hw ⊢
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun w _ => le_of_eq_of_le ?_ (hw w)
  simp only [Kdf.wins_scheme_secrets segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed
    adm ht (keySecrets Lw cells)
    ((fun o i => keySec Lw cells w i (o i)) <$>
      ($ᵗ (Fin E → Fin (freeWidth Lw E))))]

end obs

/-- The terms of the game with the comparison of the accepted tries: at most `(Q + 1)·2^-152`
    for `E ≤ 126` and the average guessing probability `2^-187` (`favilla_num_cmp` for
    `E ≤ 110`). -/
theorem favilla_num_cmp_126 {E : ℕ} (hE : E ≤ 126) (Q : ℕ) :
    favC0 E Q + favC1 E Q * (2 ^ 187)⁻¹ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨hW, hA, hE', hC, -⟩ := favilla_sums_126 hE
  unfold favC0 favC1
  rw [card_answer]
  calc _ ≤ (Q : ℝ≥0∞) * ((126 * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((126 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((126 : ℕ) : ℝ≥0∞) * ((252 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((Q + 1 : ℕ) : ℝ≥0∞) * 126 + ((7875 : ℕ) : ℝ≥0∞)) * (2 ^ 187)⁻¹ := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by toReal_le

section cmp
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- `favilla_key_cmp_joint` for `E ≤ 120`: with the accepted counter of every scalar and the
    comparison of every try that ran among what the adversary receives, the adversary wins and
    the KEY returns the vault with probability at most `Q·(κ + 2^-255) + (Q + 1)·2^-152`. -/
theorem favilla_key_cmp_joint_120 (hE : E ≤ 120) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × RunView E C))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyCmp Lw cells ck mnemonic allowed adm ht) viewLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have hQ' : ∀ p, ∀ a ∈ support (cmpSim Lw adv p), a.Within Q := by
    intro p a ha
    simp only [cmpSim, mem_support_bind_iff] at ha
    obtain ⟨z, _, ha⟩ := ha
    exact hQ _ a ha
  have h4 := (favillaKeyCmp_ideal_le Lw cells ck allowed adm ht adv).trans
    (offGenObs_le_120 hE Lw hm cells (ckeyOk ck) allowed adm ht (Ω := Option (Fin 32))
      (by simp) (fun x => cmpFirst x (freeWidth Lw E)) (cmpSim Lw adv) Q hQ')
  refine (favilla_view_kdf_le Lw cells ck mnemonic κ hκ allowed adm ht _ adv Q hQ).trans ?_
  rw [add_comm]
  gcongr
  exact h4.trans (favilla_num_cmp_126 (hE.trans (by norm_num)) Q)

end cmp

section cmpKey
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- With the view of the run in its vault, the KEY at 113 commitments returns it with
    probability at least `1 - 2^-126`. -/
theorem favilla_key_cmp_made_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t) :
    1 - (2 ^ 126 : ℝ≥0∞)⁻¹ ≤
      madeProb (favillaKeyCmp (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) := by
  rw [madeProb_cmp]
  exact favilla_key_made_key_113 cells ck mnemonic allowed adm ht

/-- The Favilla KEY at 113 commitments at rest, when the adversary also receives the accepted
    counter of every scalar and the comparison of every try that ran, given that the KEY returns
    the vault: `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-125)`. -/
theorem favilla_key_cmp_113 (cells : (I → Answer) → Fin 113 → Fin 113) (ck : Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 113 65) Answer ((Fin 113 → Bytes) ×
      ((Fin 113 → Fin (2 ^ 52)) × ((I → Answer) × RunView 113 65))) (Sel 113) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKeyCmp (2 ^ 247 - 1) cells ck mnemonic allowed adm ht)
        viewLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 126 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key_cmp_joint_120 (by norm_num) _ hm_tags_113 cells ck
          mnemonic κ hκ allowed adm ht adv Q hQ)
          (favilla_key_cmp_made_key_113 cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key_113

end cmpKey

end Introspection.PQSB
