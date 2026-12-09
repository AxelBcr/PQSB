import Introspection.Josh.Key113
import Introspection.PQSB.FavillaKey64

/-! The Favilla KEY at rest for 113 commitments with the seed and the root of 64 bytes of its
    code (`pqv_derive`, `g0/src/pqv.c`): `PQSB/FavillaKey64.lean` for `E ≤ 125` and its instance
    at `E = 113`. As in `Josh/Key113.lean`, the old statements are untouched; the proofs are
    those of `favilla_key64_at_rest_joint`, `favilla_key64_made` and
    `favilla_key64_code_at_rest_joint`, with `offGen_le_126` and the numbers of `Key113.lean`.

    The range is `E ≤ 125`, not `126`. The leak game of an adversary that makes `2·Q` queries
    (both halves of a 64-byte value) costs at most `favC0 E (2Q) + favC1 E (2Q)·2^-190`, whose
    coefficient of `Q` is `(2E + 4)·2^-160` plus terms below `2^-188`: at most `2^-152 =
    256·2^-160` exactly when `2E + 4 < 256`, that is `E ≤ 125` (`E = 126` gives `256·2^-160` plus
    the extra terms, just above `2^-152`; `favilla_num64_125`). The 32-byte forms go to 126.

    * `favilla_num64_125`, `favilla_key64_at_rest_joint_125`, `favilla_key64_made_125`,
      `favilla_key64_code_at_rest_joint_125`: for `E ≤ 125`.
    * `favilla_key64_made_key_113`: the KEY returns the vault with probability at least
      `1 - 2^-126` (`key_num_113`).
    * `favilla_key64_at_rest_113`, `favilla_key64_code_at_rest_113`: the KEY at 113 commitments,
      `L = 2^247 - 1`, 66 tries, seed and root of 64 bytes, at rest, given that it returns the
      vault: `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-125)`, for adversaries of
      the model (at most `Q` values read, at most `2·Q` queries) and of the code (at most `Q`
      queries). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

theorem favilla_sums_125 {E : ℕ} (hE : E ≤ 125) :
    ∑ e : Fin E, (segwitLen e - 1 + 2 ^ 96 * min (segwitLen e) 1) ≤ 125 * (1 + 2 ^ 96) ∧
      ∑ e : Fin E, (segwitLen e - 1) ≤ 125 ∧ ∑ e : Fin E, segwitLen e ≤ 250 ∧
      E.choose 2 ≤ 7750 ∧ E * (E - 1) / 2 ≤ 7750 := by
  have hρ : E * (E - 1) / 2 ≤ 7750 :=
    (Nat.div_le_div_right (Nat.mul_le_mul hE (Nat.sub_le_sub_right hE 1))).trans (by norm_num)
  refine ⟨?_, ?_, ?_, by rw [Nat.choose_two_right]; exact hρ, hρ⟩
  · simp only [segwitLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul hE (by norm_num)
  · simp [segwitLen]; omega
  · simp [segwitLen]; omega

/-- The terms of the leak game for `2·Q` queries: at most `(Q + 1)·2^-152` for `E ≤ 125`
    (`favilla_num64` for `E ≤ 110`). -/
theorem favilla_num64_125 {E : ℕ} (hE : E ≤ 125) (Q : ℕ) :
    favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨hW, hA, hE', hC, -⟩ := favilla_sums_125 hE
  unfold favC0 favC1
  rw [card_answer]
  calc _ ≤ ((2 * Q : ℕ) : ℝ≥0∞) * ((125 * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((2 * Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((2 * Q + 1 : ℕ) : ℝ≥0∞) * (((125 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((125 : ℕ) : ℝ≥0∞) * ((250 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((2 * Q + 1 : ℕ) : ℝ≥0∞) * 125 + ((7750 : ℕ) : ℝ≥0∞)) * (2 ^ 190)⁻¹ := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by toReal_le

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- `favilla_key64_at_rest_joint` for `E ≤ 125`: the adversary wins and the KEY returns the
    vault with probability at most `Q·(κ + 2^-511) + (Q + 1)·2^-152`. -/
theorem favilla_key64_at_rest_joint_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageMade (favillaKey64 Lw cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have e1 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
    allowed adm ht seedPt64_injective (fun m b e k x => seedPt64_ne (enc segwitTag) m b e k x)
    (fun u => vaultSeed64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    (readsOff_vaultSeed64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  have e2 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
    allowed adm ht rootPt64_injective (fun s b e k x => rootPt64_ne (enc segwitTag) s b e k x)
    (fun u => vaultRoot64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    (readsOff_vaultRoot64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  have e3 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw
    (itemPt64 : Answer × Answer → Item I E C → FavPoint64 Mn I E C)
    allowed adm ht itemPt64_injective (fun r j e k x => itemPt64_ne (enc segwitTag) r j e k x)
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    (readsOff_vaultOf64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  rw [idealGen_seed64] at e1
  rw [idealGen_root64] at e2
  have h1 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
    allowed adm ht whole seedPt64_whole κ hκ
    (fun u => vaultSeed64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    Vault.key keyLeak adv Q hR
  have h2 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
    allowed adm ht whole rootPt64_whole _ (fun c => (prEvent_pairDraw c).le)
    (fun u => vaultRoot64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    Vault.key keyLeak adv Q hR
  have h3 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw
    (itemPt64 : Answer × Answer → Item I E C → FavPoint64 Mn I E C)
    allowed adm ht whole itemPt64_whole _ (fun c => (prEvent_pairDraw c).le)
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Q hR
  have h4 := (favillaKey_ideal_le (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck allowed adm ht
    adv).trans (offGen_le_126 (hE.trans (by norm_num)) Lw hm cells (ckeyOk ck) allowed adm ht adv
      (2 * Q) hQ)
  calc advantageMade (favillaKey64 Lw cells ck mnemonic allowed adm ht) keyLeak adv
      ≤ favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹ +
          (Q : ℝ≥0∞) * ((Fintype.card Answer : ℝ≥0∞) ^ 2)⁻¹ +
          (Q : ℝ≥0∞) * ((Fintype.card Answer : ℝ≥0∞) ^ 2)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add h4 h3)) h2)) h1)
    _ = (Q : ℝ≥0∞) * (κ + ((2 ^ 512)⁻¹ + (2 ^ 512)⁻¹)) +
          (favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹) := by
        rw [inv_card_answer_sq]
        ring
    _ ≤ _ := by
        rw [inv_two_pow_add512]
        gcongr
        exact favilla_num64_125 hE Q

/-- `favilla_key64_made` for `E ≤ 125`: the KEY with the seed and the root of 64 bytes returns
    the vault with probability at least `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147)`. -/
theorem favilla_key64_made_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    1 - ((E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹) ≤
      madeProb (favillaKey64 Lw cells ck mnemonic allowed adm ht) := by
  rw [madeProb_favillaKey64 Lw cells ck mnemonic allowed adm ht
    ((fun m => ((.inl m, false) : Kdf64 Mn Answer (Item I E C))) <$> mnemonic)]
  exact favilla_key_made_126 (hE.trans (by norm_num)) Lw hm cells ck _ allowed adm ht

/-- `favilla_key64_code_at_rest_joint` for `E ≤ 125`: every adversary that queries the code's
    functions at most `Q` times wins and the KEY returns the vault with probability at most
    `Q·(κ + 2^-511) + (Q + 1)·2^-152`. -/
theorem favilla_key64_code_at_rest_joint_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I E C)) (Answer × Answer) (Sel E) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMadePair (favillaKey64 Lw cells ck mnemonic allowed adm ht) keyLeak halves adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageMadePair_eq]
  exact favilla_key64_at_rest_joint_125 hE Lw hm cells ck mnemonic κ hκ allowed adm ht _ Q h2 hR

end main

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- The KEY at 113 commitments, with the seed and the root of 64 bytes, returns the vault with
    probability at least `1 - 2^-126`. -/
theorem favilla_key64_made_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t) :
    1 - (2 ^ 126 : ℝ≥0∞)⁻¹ ≤
      madeProb (favillaKey64 (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) :=
  le_trans (tsub_le_tsub_left key_num_113 1)
    (favilla_key64_made_125 (by norm_num) _ hm_tags_113 cells ck mnemonic allowed adm ht)

/-- The Favilla KEY at 113 commitments (`L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key), with the seed and the root of 64 bytes, at rest, given that it returns
    the vault: `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-125)`, for every
    adversary that reads at most `Q` values and makes at most `2·Q` queries. -/
theorem favilla_key64_at_rest_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I 113 65) Answer
      ((Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer))) (Sel 113) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageGivenMade (favillaKey64 (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) keyLeak
        adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 126 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key64_at_rest_joint_125 (by norm_num) _ hm_tags_113 cells ck
          mnemonic κ hκ allowed adm ht adv Q hQ hR)
          (favilla_key64_made_key_113 cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key_113

/-- The Favilla KEY at 113 commitments, with the seed and the root of 64 bytes, at rest, given
    that it returns the vault, for every adversary of the code that makes at most `Q` queries
    (one query returns both halves of a 64-byte value):
    `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-125)`. -/
theorem favilla_key64_code_at_rest_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : (Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I 113 65)) (Answer × Answer) (Sel 113) Bytes
        t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadePair (favillaKey64 (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) keyLeak
        halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageGivenMadePair_eq]
  exact favilla_key64_at_rest_113 cells ck mnemonic κ hκ allowed adm ht _ Q h2 hR

end key

end Introspection.PQSB
