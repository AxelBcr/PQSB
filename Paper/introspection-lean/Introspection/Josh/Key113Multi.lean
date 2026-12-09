import Introspection.Josh.Key113
import Introspection.PQSB.FavillaKeyMultiPerVault

/-! Several vaults of the Favilla KEY at 113 commitments each (the lock with tags), at rest:
    `PQSB/FavillaKeyMulti.lean` and `PQSB/FavillaKeyMultiPerVault.lean` for `E₀ ≤ 126` and at
    `E₀ = 113`. The vaults of one set of words share the seed term, which is paid once; the
    proofs are those of the files above with the numbers of `Josh/Key113.lean` (the lemmas about
    the probability that the KEY returns the vaults are already stated for any `E₀`); the old
    statements are untouched.

    * `favilla_multi_num_126`, `collMulti_le_126`: the leak terms for `N ≤ 126·V` entries and
      `1 ≤ V ≤ 2^12` are at most `V·(Q + 1)·2^-152`, and `collMulti N ≤ V²·2^-147`.
    * `key_multi_num_aux_113`, `inv_one_sub_key_multi_113`: for 113 commitments in each of
      `V ≤ 2^12` vaults, a vault is refused with probability at most `V·2^-126` (a try that never
      succeeds costs `113·ρ^66 < 2^-430` per vault; what is left is the co-signature key,
      `2^-127`, and the equal commitments), and `(1 - V·2^-126)⁻¹ ≤ 1 + V·2^-125`.
    * `favillaKeyMulti_distinct_le_num_126`, `favilla_key_multi_at_rest_joint_126`,
      `favilla_key_multi_made_key_113`, `favilla_key_multi_at_rest_113`: the KEY that returns
      every vault or none: `Pr[win some vault | every vault returned] ≤
      (Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V²·2^-147)·(1 + V·2^-125)`.
    * `favilla_key_multi_per_vault_at_rest_joint_126`, `favilla_key_multi_per_vault_at_rest_113`,
      `favilla_key_multi_refused_key_113`: the KEY that returns each vault on its own, with the
      forger that sees the refusal set: `Pr[win] ≤ Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V·2^-126`,
      and `Pr[some vault is refused] ≤ V·2^-126`.

    Not stated at 113: these vaults against the lock with tags (`PQSB/FavillaKeyMultiLock.lean`
    is for the lock with pins). The scope is that of the files above (fixed vaults, one
    derivation, random-oracle model). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## The numbers -/

/-- The terms of the leak game for `N ≤ 126·V` entries, `1 ≤ V ≤ 2^12`: at most
    `V·(Q + 1)·2^-152` (`favilla_multi_num` for `N ≤ 110·V`). -/
theorem favilla_multi_num_126 {N V : ℕ} (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12) (hN : N ≤ 126 * V)
    (Q : ℕ) :
    favC0 N Q + favC1 N Q * ((N : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹)) ≤
      (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := favilla_sums_multi N
  unfold favC0 favC1
  rw [h1, h2, h3, card_answer]
  have hc : (N.choose 2 : ℝ≥0∞) ≤ ((126 * V * (126 * V) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (choose_two_le N).trans (Nat.mul_le_mul hN hN)
  calc _ ≤ (Q : ℝ≥0∞) * ((126 * V * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((126 * V : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((126 * V : ℕ) : ℝ≥0∞) * ((2 * (126 * V) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((Q + 1 : ℕ) : ℝ≥0∞) * ((126 * V : ℕ) : ℝ≥0∞) + ((126 * V * (126 * V) : ℕ) : ℝ≥0∞)) *
          (((126 * V : ℕ) : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹)) := by
        have hN' : (N : ℝ≥0∞) ≤ ((126 * V : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
        gcongr
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
          (by simp [ENNReal.mul_eq_top])).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
        have hv0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
        have hq0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
        have hV' : (V : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hV
        have hV1' : (1 : ℝ) ≤ V := by exact_mod_cast hV1
        have e1 : (V : ℝ) * V ≤ 2 ^ 12 * V := mul_le_mul_of_nonneg_right hV' hv0
        have e2 : (Q : ℝ) * V * V ≤ 2 ^ 12 * (Q * V) := by
          have := mul_le_mul_of_nonneg_left e1 hq0
          linarith
        have e3 : (V : ℝ) * V * V ≤ 2 ^ 24 * V := by
          have := mul_le_mul_of_nonneg_left e1 hv0
          nlinarith
        have e4 : (Q : ℝ) ≤ Q * V := by nlinarith
        linarith

/-- `collMulti N ≤ V²·2^-147` for `N ≤ 126·V` entries (`collMulti_le` for `N ≤ 110·V`). -/
theorem collMulti_le_126 {N V : ℕ} (hN : N ≤ 126 * V) :
    collMulti N ≤ ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹ := by
  obtain ⟨-, h2, h3⟩ := favilla_sums_multi N
  unfold collMulti
  rw [h2, h3, card_answer]
  have hc : (N.choose 2 : ℝ≥0∞) ≤ ((126 * V * (126 * V) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (choose_two_le N).trans (Nat.mul_le_mul hN hN)
  have hd : (N * (N - 1) / 2 : ℕ) ≤ 7938 * (V * V) :=
    calc N * (N - 1) / 2 ≤ 126 * V * (126 * V) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hN ((Nat.sub_le _ _).trans hN))
      _ = 7938 * (V * V) := by
          rw [show 126 * V * (126 * V) = 2 * (7938 * (V * V)) by ring]
          exact Nat.mul_div_cancel_left _ (by norm_num)
  have hd' : ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) ≤ ((7938 * (V * V) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hd
  have hN' : (N : ℝ≥0∞) ≤ ((126 * V : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
  calc _ ≤ ((126 * V * (126 * V) : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
        ((126 * V : ℕ) : ℝ≥0∞) * ((2 * (126 * V) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((7938 * (V * V) : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
          (by simp [ENNReal.mul_eq_top])).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
        have hVV : (0 : ℝ) ≤ (V : ℝ) * V := mul_self_nonneg _
        nlinarith

/-- With 66 tries per scalar and per co-signature key, at most `V ≤ 2^12` vaults of 113
    commitments fail to be derived (or have two equal commitments, given `collV`) with
    probability at most `V·2^-126`. -/
theorem key_multi_num_aux_113 {V : ℕ} (hV : V ≤ 2 ^ 12) (ρ collV : ℝ≥0∞) (hρ : ρ ≤ 9 / 1000)
    (hcoll : collV ≤ ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) :
    (V : ℝ≥0∞) * (2 ^ 127)⁻¹ + ((V * 113 : ℕ) : ℝ≥0∞) * ρ ^ (65 + 1) + collV ≤
      (V : ℝ≥0∞) * (2 ^ 126)⁻¹ := by
  calc _ ≤ (V : ℝ≥0∞) * (2 ^ 127)⁻¹ + ((V * 113 : ℕ) : ℝ≥0∞) * (9 / 1000) ^ (65 + 1) +
        ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹ := by gcongr
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
          (by simp [ENNReal.mul_eq_top])).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
        have hv0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
        have hV' : (V : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hV
        have e1 : (V : ℝ) * V ≤ 2 ^ 12 * V := mul_le_mul_of_nonneg_right hV' hv0
        linarith

theorem two_pow_aux_113 : (2 : ℝ≥0∞) ^ 12 * (2 ^ 126)⁻¹ ≤ 2⁻¹ := by toReal_le

/-- `(1 - V·2^-126)⁻¹ ≤ 1 + V·2^-125` for `V ≤ 2^12`. -/
theorem inv_one_sub_key_multi_113 {V : ℕ} (hV : V ≤ 2 ^ 12) :
    (1 - (V : ℝ≥0∞) * (2 ^ 126)⁻¹)⁻¹ ≤ 1 + (V : ℝ≥0∞) * (2 ^ 125)⁻¹ := by
  have hx : (V : ℝ≥0∞) * (2 ^ 126)⁻¹ ≤ 2⁻¹ :=
    calc (V : ℝ≥0∞) * (2 ^ 126)⁻¹ ≤ 2 ^ 12 * (2 ^ 126)⁻¹ := by
          gcongr
          exact_mod_cast hV
      _ ≤ 2⁻¹ := two_pow_aux_113
  refine (inv_one_sub_le_aux hx).trans (le_of_eq ?_)
  have e : (2 : ℝ≥0∞) ^ 126 = 2 ^ 125 * 2 := pow_succ 2 125
  rw [e, ENNReal.mul_inv (by simp) (by simp)]
  calc 1 + 2 * ((V : ℝ≥0∞) * ((2 ^ 125)⁻¹ * 2⁻¹)) =
        1 + (V : ℝ≥0∞) * (2 ^ 125)⁻¹ * (2 * 2⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-! ## The KEY that returns every vault or none -/

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N V C t : ℕ}

/-- `favillaKeyMulti_distinct_le_num` for `V` vaults of `E₀ ≤ 126` entries each, at most `2^12`
    vaults: at most `Q·(κ + 2^-255) + V·(Q + 1)·2^-152`. -/
theorem favillaKeyMulti_distinct_le_num_126 {E₀ : ℕ} (hE₀ : E₀ ≤ 126) (hV1 : 1 ≤ V)
    (hV : V ≤ 2 ^ 12) (Lw : ℕ) [NeZero (freeWidth Lw E₀)] (hm : 2 ^ 200 ≤ freeWidth Lw E₀)
    (cells : (I → Answer) → Fin (V * E₀) → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * E₀))) → Fin t → Sel (V * E₀) → Bool)
    (adm : (Fin t → Sel (V * E₀)) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I (V * E₀) C) Answer
      ((Fin (V * E₀) → Bytes) × ((Fin (V * E₀) → Fin (2 ^ 52)) × (I → Answer))) (Sel (V * E₀))
      Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  (favillaKeyMulti_distinct_le Lw E₀ hm cells ck mnemonic κ hκ allowed adm ht adv Q hQ).trans
    (add_le_add le_rfl (favilla_multi_num_126 hV1 hV
      (by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀) Q))

/-- `favilla_key_multi_at_rest_joint` for `V` vaults of `E₀ ≤ 126` entries each, at most `2^12`
    vaults: the forger wins against some vault and the KEY returns every vault with probability
    at most `Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V²·2^-147`. -/
theorem favilla_key_multi_at_rest_joint_126 {E₀ : ℕ} (hE₀ : E₀ ≤ 126) (hV1 : 1 ≤ V)
    (hV : V ≤ 2 ^ 12) (vault : Fin (V * E₀) → Fin V) (Lw : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin (V * E₀) → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * E₀))) → Fin t → Sel (V * E₀) → Bool)
    (adm : (Fin t → Sel (V * E₀)) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I (V * E₀) C) Answer
      ((Fin (V * E₀) → Bytes) × ((Fin (V * E₀) → Fin (2 ^ 52)) × (I → Answer))) (Sel (V * E₀))
      Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMadeAll vault (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹ := by
  have hN : V * E₀ ≤ 126 * V := by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀
  refine (favilla_key_multi_at_rest_joint_exact vault Lw E₀ hm cells ck mnemonic κ hκ allowed adm
    ht adv Q hQ).trans ?_
  exact add_le_add (add_le_add le_rfl (favilla_multi_num_126 hV1 hV hN Q)) (collMulti_le_126 hN)

end key

section keyAt113
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {V t : ℕ}

/-- The KEY at 113 commitments returns every vault with probability at least `1 - V·2^-126`,
    for `V ≤ 2^12` vaults. -/
theorem favilla_key_multi_made_key_113 (hV : V ≤ 2 ^ 12) (vault : Fin (V * 113) → Fin V)
    (cells : (I → Answer) → Fin (V * 113) → Fin 113) (ck : Fin V → Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel (V * 113))) → Fin t → Sel (V * 113) → Bool)
    (adm : (Fin t → Sel (V * 113)) → Bool) (ht : 0 < t) :
    1 - (V : ℝ≥0∞) * (2 ^ 126)⁻¹ ≤
      madeAllProb vault (favillaKeyMulti (2 ^ 247 - 1) 113 cells ck mnemonic allowed adm ht) :=
  le_trans (tsub_le_tsub_left (key_multi_num_aux_113 hV _ _ key_rho_113
    (collMulti_le_126 (N := V * 113) (V := V) (by omega))) 1)
    (favilla_key_multi_made vault (2 ^ 247 - 1) 113 hm_tags_113 cells ck mnemonic allowed adm ht)

/-- The Favilla KEY at 113 commitments in each of `V ≤ 2^12` vaults (`L = 2^247 - 1`, 66 tries
    per scalar and per co-signature key) at rest, given that it returns every vault:
    `Pr[win some vault | every vault returned] ≤
    (Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V²·2^-147)·(1 + V·2^-125)`. -/
theorem favilla_key_multi_at_rest_113 (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12)
    (vault : Fin (V * 113) → Fin V) (cells : (I → Answer) → Fin (V * 113) → Fin 113)
    (ck : Fin V → Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * 113))) → Fin t → Sel (V * 113) → Bool)
    (adm : (Fin t → Sel (V * 113)) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I (V * 113) 65) Answer
      ((Fin (V * 113) → Bytes) × ((Fin (V * 113) → Fin (2 ^ 52)) × (I → Answer)))
      (Sel (V * 113)) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadeAll vault
        (favillaKeyMulti (2 ^ 247 - 1) 113 cells ck mnemonic allowed adm ht) keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) * (1 + (V : ℝ≥0∞) * (2 ^ 125)⁻¹) := by
  unfold advantageGivenMadeAll
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
          ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) / (1 - (V : ℝ≥0∞) * (2 ^ 126)⁻¹) :=
        ENNReal.div_le_div (favilla_key_multi_at_rest_joint_126 (by norm_num) hV1 hV vault
          (2 ^ 247 - 1) hm_tags_113 cells ck mnemonic κ hκ allowed adm ht adv Q hQ)
          (favilla_key_multi_made_key_113 hV vault cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key_multi_113 hV

end keyAt113

/-! ## The KEY that returns each vault on its own -/

section plain
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {V C t : ℕ}

/-- `favilla_key_multi_per_vault_at_rest_joint` for `1 ≤ V ≤ 2^12` vaults of `E₀ ≤ 126`
    commitments: the forger that sees the returned vaults and the refusal set wins with
    probability at most `Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + (V·2^-127 + N·ρ^(C + 1) +
    V²·2^-147)`. -/
theorem favilla_key_multi_per_vault_at_rest_joint_126 {E₀ : ℕ} (hE₀ : E₀ ≤ 126) (hV1 : 1 ≤ V)
    (hV : V ≤ 2 ^ 12) (vault : Fin (V * E₀) → Fin V) (Lw : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin (V * E₀) → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * E₀))) → Fin t → Sel (V * E₀) → Bool)
    (adm : (Fin t → Sel (V * E₀)) → Bool) (ht : 0 < t)
    (adv : PerVaultView (V * E₀) V I →
      ProbComp (Tree (FavPoint Mn I (V * E₀) C) Answer (Sel (V * E₀)) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantagePerVault vault (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht)
        (keyGenPerVault Lw E₀ cells ck vault mnemonic) adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((V : ℝ≥0∞) * (2 ^ 127)⁻¹ + ((V * E₀ : ℕ) : ℝ≥0∞) *
          (((2 ^ keyBits Lw E₀ - freeWidth Lw E₀ : ℕ) : ℝ≥0∞) / 2 ^ keyBits Lw E₀) ^ (C + 1) +
          ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) := by
  have hN : V * E₀ ≤ 126 * V := by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀
  refine (advantagePerVault_le Lw E₀ cells ck vault mnemonic allowed adm ht adv).trans
    (add_le_add ?_ ((favilla_key_multi_notMade_le Lw E₀ hm cells ck mnemonic allowed adm ht).trans
      (add_le_add le_rfl (collMulti_le_126 hN))))
  exact favillaKeyMulti_distinct_le_num_126 hE₀ hV1 hV Lw hm cells ck mnemonic κ hκ allowed adm ht
    _ Q fun p a ha => hQ _ a ha

/-- The Favilla KEY at 113 commitments in each of `V ≤ 2^12` vaults (`L = 2^247 - 1`, 66 tries
    per scalar and per co-signature key) at rest, when it returns each vault on its own: the
    forger that sees the returned vaults and the refusal set wins with probability at most
    `Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V·2^-126`. -/
theorem favilla_key_multi_per_vault_at_rest_113 (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12)
    (vault : Fin (V * 113) → Fin V) (cells : (I → Answer) → Fin (V * 113) → Fin 113)
    (ck : Fin V → Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * 113))) → Fin t → Sel (V * 113) → Bool)
    (adm : (Fin t → Sel (V * 113)) → Bool) (ht : 0 < t)
    (adv : PerVaultView (V * 113) V I →
      ProbComp (Tree (FavPoint Mn I (V * 113) 65) Answer (Sel (V * 113)) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantagePerVault vault (favillaKeyMulti (2 ^ 247 - 1) 113 cells ck mnemonic allowed adm ht)
        (keyGenPerVault (2 ^ 247 - 1) 113 cells ck vault mnemonic) adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        (V : ℝ≥0∞) * (2 ^ 126)⁻¹ :=
  (favilla_key_multi_per_vault_at_rest_joint_126 (by norm_num) hV1 hV vault (2 ^ 247 - 1)
    hm_tags_113 cells ck mnemonic κ hκ allowed adm ht adv Q hQ).trans
    (add_le_add le_rfl (key_multi_num_aux_113 hV _ _ key_rho_113 le_rfl))

/-- The KEY at 113 commitments refuses some vault with probability at most `V·2^-126`, for
    `V ≤ 2^12`. -/
theorem favilla_key_multi_refused_key_113 (hV : V ≤ 2 ^ 12) (vault : Fin (V * 113) → Fin V)
    (cells : (I → Answer) → Fin (V * 113) → Fin 113) (ck : Fin V → Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn) :
    Pr{let H ← $ᵗ (FavPoint Mn I (V * 113) 65 → Answer);
        let r ← keyGenPerVault (2 ^ 247 - 1) 113 cells ck vault mnemonic H}[r.2 ≠ ∅] ≤
      (V : ℝ≥0∞) * (2 ^ 126)⁻¹ := by
  refine le_trans (CommitReveal.prEvent_bind_mono _ _
    (fun H => (fun r => ¬ r.1.made) <$> keyGenPerVault (2 ^ 247 - 1) 113 cells ck vault mnemonic H)
    fun H _ => prEvent_mono_of_support _ _ _ fun r hr h hm =>
      h (keyGenPerVault_snd_eq_empty _ _ cells ck vault mnemonic H r hr hm)) ?_
  refine le_trans (prEvent_keyGenPerVault_fst (2 ^ 247 - 1) 113 cells ck vault mnemonic
    (fun _ _ _ => true) (fun _ => true) Nat.one_pos (fun v => ¬ v.made)).le ?_
  exact (favilla_key_multi_notMade_le (2 ^ 247 - 1) 113 hm_tags_113 cells ck mnemonic _ _
    Nat.one_pos).trans (key_multi_num_aux_113 hV _ _ key_rho_113 (collMulti_le_126 (by omega)))

end plain

end Introspection.PQSB
