import Introspection.PQSB.FavillaKey
import Introspection.Compose.TagsNum

/-! The Favilla KEY at rest for 113 commitments, the lock with tags (V2 of favilla-key, `pqv.c`
    at 29e1a6f: `L->n = PQV_N_TAGS = 113`).

    `PQSB/FavillaKey.lean` states the KEY for `E ≤ 110` and instantiates it at the 79 commitments
    of the lock with pins (`favilla_key_at_rest`). The `110` is not in the model of the KEY: it
    enters only through four numerical lemmas (`favilla_sums`, `favilla_num`, `favilla_eps_le`,
    `favilla_num_coincide`, `PQSB/FavillaKeyBasic.lean`), which the proofs of `offGen_le`,
    `offGen_not_injective`, `favilla_key_at_rest_joint` and `favilla_key_made` thread through
    their hypothesis `hE : E ≤ 110`. This file states the same four lemmas and the four theorems
    for `E ≤ 126` (the bound of the generic chain and tags theorems, `PQSB/AtRest.lean`,
    `PQSB/TagsAtRest.lean`), by the same proofs, and instantiates them at `E = 113`. The old
    statements are untouched.

    The model applies to `pqv_derive` of V2 unchanged: the cells are cut for `N_ = 113` scalars
    (`width = (hi - lo + 1)/N_`, `spread = width - 2L - 1`, `L = 2^247 - 1`, the loosest position
    of every layout), the sampler keeps the low `u_bitlen(spread)` bits of each try, accepts
    below `spread`, gives up after 66 tries (`ctr > 64`), the commitments are refused when two are
    equal, and the co-signature key has 66 tries; the lines that differ from V1 only replace
    `PQV_N` by `N_`. The model reads `N = E = 113` and `freeWidth (2^247 - 1) 113`
    (`freeWidth_tags_113`, `PQSB/Compose/TagsNum.lean`).

    * `favilla_sums_126`, `favilla_num_126`, `favilla_eps_le_126`, `favilla_num_coincide_126`:
      the numbers for `E ≤ 126`: the leak game costs at most `(Q + 1)·2^-152`, the average
      guessing probability of the blocks is at most `2^-190`, two equal commitments have
      probability at most `2^-147` (`C(126, 2) = 7875`, and `7875·2^-160 < 2^-147`).
    * `offGen_le_126`, `offGen_not_injective_126`, `favilla_key_at_rest_joint_126`,
      `favilla_key_made_126`: `offGen_le`, `offGen_not_injective`, `favilla_key_at_rest_joint`
      and `favilla_key_made` for `E ≤ 126`.
    * At `E = 113`, `L = 2^247 - 1`: the sampler keeps `245` bits (`keyBits_tags_113`) and rejects
      the fraction `ρ ≤ 9/1000` of its tries (`key_rho_113`; `ρ ≈ 0.39` at 79); with 66 tries
      the KEY returns an error with probability at most `2^-126` (`key_num_113`: the term
      `113·ρ^66` is below `2^-430`, so what is left is the first try of the co-signature key,
      `2^-127`, and `2^-147`), `favilla_key_made_key_113`.
    * `favilla_key_at_rest_113`: the KEY at 113 commitments, `Pr[win | made] ≤
      (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-125)`, for every adversary that receives what
      `favilla_key_at_rest` gives it (the 113 commitments, `s >> 204` of every scalar and the
      values of all the other items), any `allowed` and `adm` and any cell order.

    Not changed: the model of `PQSB/FavillaKey.lean` (random oracle, classical queries, one
    vault, at rest, the code read by hand). What the lock with tags adds at a spend (its three
    tags, its openings) is a spend, not at rest. The lock script with tags against this KEY is
    `Josh/Key113Lock.lean`; the seed and root of 64 bytes are `Josh/Key113x64.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## The numbers for `E ≤ 126` -/

theorem favilla_sums_126 {E : ℕ} (hE : E ≤ 126) :
    ∑ e : Fin E, (segwitLen e - 1 + 2 ^ 96 * min (segwitLen e) 1) ≤ 126 * (1 + 2 ^ 96) ∧
      ∑ e : Fin E, (segwitLen e - 1) ≤ 126 ∧ ∑ e : Fin E, segwitLen e ≤ 252 ∧
      E.choose 2 ≤ 7875 ∧ E * (E - 1) / 2 ≤ 7875 := by
  have hρ : E * (E - 1) / 2 ≤ 7875 :=
    (Nat.div_le_div_right (Nat.mul_le_mul hE (Nat.sub_le_sub_right hE 1))).trans (by norm_num)
  refine ⟨?_, ?_, ?_, by rw [Nat.choose_two_right]; exact hρ, hρ⟩
  · simp only [segwitLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul hE (by norm_num)
  · simp [segwitLen]; omega
  · simp [segwitLen]; omega

/-- The terms of the leak game: at most `(Q + 1)·2^-152` for `E ≤ 126` and the average
    guessing probability `2^-190` (`favilla_num` for `E ≤ 110`). -/
theorem favilla_num_126 {E : ℕ} (hE : E ≤ 126) (Q : ℕ) :
    favC0 E Q + favC1 E Q * (2 ^ 190)⁻¹ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨hW, hA, hE', hC, -⟩ := favilla_sums_126 hE
  unfold favC0 favC1
  rw [card_answer]
  calc _ ≤ (Q : ℝ≥0∞) * ((126 * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((126 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((126 : ℕ) : ℝ≥0∞) * ((252 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((Q + 1 : ℕ) : ℝ≥0∞) * 126 + ((7875 : ℕ) : ℝ≥0∞)) * (2 ^ 190)⁻¹ := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by toReal_le

/-- `E·(2^-204 + 2·2^-200) ≤ 2^-190` for `E ≤ 126` (`favilla_eps_le` for `E ≤ 110`). -/
theorem favilla_eps_le_126 {E : ℕ} (hE : E ≤ 126) :
    (E : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) ≤ (2 ^ 190)⁻¹ := by
  calc _ ≤ 126 * ((2 ^ 204 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 200)⁻¹) := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top]) (by simp)).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top]
        norm_num

/-- Two equal commitments: at most `2^-147` for `E ≤ 126` (`favilla_num_coincide` for
    `E ≤ 110`). -/
theorem favilla_num_coincide_126 {E : ℕ} (hE : E ≤ 126) :
    ((E.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
      ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) * ((∑ e : Fin E, segwitLen e : ℕ) : ℝ≥0∞) /
        Fintype.card Answer +
      ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / Fintype.card Answer ≤
      (2 ^ 147)⁻¹ := by
  obtain ⟨-, hA, hE', hC, hρ⟩ := favilla_sums_126 hE
  rw [card_answer]
  calc _ ≤ ((7875 : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
        ((126 : ℕ) : ℝ≥0∞) * ((252 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((7875 : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ ≤ _ := by toReal_le

/-! ## The theorems for `E ≤ 126` -/

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N E C t : ℕ}

/-- `offGen_le` for `E ≤ 126`. -/
theorem offGen_le_126 (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (okc : (I → Answer) → Prop) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc)) keyLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] ≤
      favC0 E Q + favC1 E Q * (2 ^ 190)⁻¹ :=
  (offGenMulti_le Lw E hm cells okc allowed adm ht adv Q hQ).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (favilla_eps_le_126 hE)))

/-- `offGen_not_injective` for `E ≤ 126`. -/
theorem offGen_not_injective_126 (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (okc : (I → Answer) → Prop) :
    Pr{let H ← $ᵗ (FavPoint Mn I E C → Answer);
        let v ← offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc H}[
      ¬ Function.Injective v.key.2] ≤ (2 ^ 147)⁻¹ :=
  (offGenMulti_not_injective (Mn := Mn) (C := C) Lw E hm cells okc).trans
    (favilla_num_coincide_126 hE)

/-- `favilla_key_at_rest_joint` for `E ≤ 126`: the adversary wins and the KEY returns the vault
    with probability at most `Q·(κ + 2^-255) + (Q + 1)·2^-152`. -/
theorem favilla_key_at_rest_joint_126 (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKey Lw cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (favillaGen_joint_le Lw E cells (ckeyOk ck) mnemonic κ hκ allowed adm ht adv Q hQ _
    (offGen_le_126 hE Lw hm cells (ckeyOk ck) allowed adm ht adv Q hQ)).trans ?_
  gcongr
  exact favilla_num_126 hE Q

/-- `favilla_key_made` for `E ≤ 126`: the KEY returns the vault with probability at least
    `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147)`, for the fraction `ρ = (2^k - m)/2^k` of the tries
    that the sampler rejects. -/
theorem favilla_key_made_126 (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    1 - ((E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹) ≤
      madeProb (favillaKey Lw cells ck mnemonic allowed adm ht) := by
  unfold madeProb
  rw [prEvent_two]
  refine one_sub_le_prEvent _ _ _ ?_
  refine (prEvent_mono _ _ (fun v => ¬ v.ok ∨ (v.ok ∧ ¬ Function.Injective v.key.2))
    fun v h => ?_).trans ((prEvent_or_le _ _ _).trans ?_)
  · by_cases hv : v.ok
    exacts [Or.inr ⟨hv, fun hi => h ⟨hv, hi⟩⟩, Or.inl hv]
  · rw [← prEvent_two, ← prEvent_two]
    calc _ ≤ ((2 ^ 127)⁻¹ + (E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
            2 ^ keyBits Lw E) ^ (C + 1)) + (2 ^ 147)⁻¹ :=
          add_le_add (favillaGen_notOk_le Lw E cells (ckeyOk ck) mnemonic allowed adm ht _
            (ckey_le ck))
            (favillaGen_okNotInj_le Lw E cells (ckeyOk ck) mnemonic allowed adm ht _
              (offGen_not_injective_126 (Mn := Mn) (C := C) hE Lw hm cells (ckeyOk ck)))
      _ = _ := by ring

end main

/-! ## The KEY at 113 commitments -/

/-- The KEY keeps 245 bits of each try at 113 commitments. -/
theorem keyBits_tags_113 : keyBits (2 ^ 247 - 1) 113 = 245 := by
  unfold keyBits
  rw [freeWidth_tags_113]
  refine le_antisymm (Nat.size_le.mpr (by norm_num)) (Nat.lt_size.mpr (by norm_num))

/-- The fraction of the tries that the sampler rejects at 113 commitments is at most
    `9/1000` (`157/400` at 79). -/
theorem key_rho_113 :
    (((2 ^ keyBits (2 ^ 247 - 1) 113 - freeWidth (2 ^ 247 - 1) 113 : ℕ) : ℝ≥0∞) /
        2 ^ keyBits (2 ^ 247 - 1) 113) ≤ 9 / 1000 := by
  rw [keyBits_tags_113, freeWidth_tags_113]
  norm_num
  toReal_le

/-- With 66 tries per scalar, the KEY at 113 commitments returns an error with probability at
    most `2^-126`. -/
theorem key_num_113 :
    (113 : ℝ≥0∞) * (((2 ^ keyBits (2 ^ 247 - 1) 113 - freeWidth (2 ^ 247 - 1) 113 : ℕ) : ℝ≥0∞) /
        2 ^ keyBits (2 ^ 247 - 1) 113) ^ (65 + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ ≤
      (2 ^ 126)⁻¹ := by
  have hρ := key_rho_113
  calc _ ≤ (113 : ℝ≥0∞) * (9 / 1000) ^ (65 + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ := by gcongr
    _ ≤ _ := by toReal_le

/-- `(1 - 2^-126)^-1 ≤ 1 + 2^-125`. -/
theorem inv_one_sub_key_113 : (1 - (2 ^ 126 : ℝ≥0∞)⁻¹)⁻¹ ≤ 1 + (2 ^ 125)⁻¹ := by
  have hr : (2 ^ 126 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ one_le_two)
  have hr' : (2 ^ 126 : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by norm_num) : 1 < 2 ^ 126))
  have h0 : (1 - (2 ^ 126 : ℝ≥0∞)⁻¹) ≠ 0 := (tsub_pos_of_lt hr').ne'
  refine (ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr h0) (by simp)).mp ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hr ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top (by simp)]
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- The KEY at 113 commitments (`L = 2^247 - 1`, 66 tries) returns the vault with probability at
    least `1 - 2^-126`. -/
theorem favilla_key_made_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t) :
    1 - (2 ^ 126 : ℝ≥0∞)⁻¹ ≤ madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) :=
  le_trans (tsub_le_tsub_left key_num_113 1)
    (favilla_key_made_126 (by norm_num) _ hm_tags_113 cells ck mnemonic allowed adm ht)

/-- The Favilla KEY at 113 commitments (`L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest, given that it returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-125)`. -/
theorem favilla_key_at_rest_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 113 65) Answer
      ((Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer))) (Sel 113) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKey (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 126 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key_at_rest_joint_126 (by norm_num) _ hm_tags_113 cells ck
          mnemonic κ hκ allowed adm ht adv Q hQ)
          (favilla_key_made_key_113 cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key_113

end key

end Introspection.PQSB
