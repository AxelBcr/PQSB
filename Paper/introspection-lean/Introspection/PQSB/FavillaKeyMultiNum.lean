import Introspection.PQSB.FavillaKeyMultiBasic

/-! The numbers of `PQSB/FavillaKeyMulti.lean`.

    * `favilla_multi_num`: `favC0 N Q + favC1 N Q·ε ≤ V·(Q + 1)·2^-152` for `N ≤ 110·V` entries
      and `1 ≤ V ≤ 2^12` (`favilla_sums_multi`: the sums of `favC0` are linear in `N`; the
      equal secrets are bounded by `N·N` pairs, the crude bound that the cubic term of the
      bound allows for `V ≤ 2^12`).
    * `collMulti_le`: `collMulti N ≤ V²·2^-147` for `N ≤ 110·V`.
    * The KEY as built, at most `2^12` vaults of 79 commitments: `key_rho` of
      `PQSB/FavillaKey.lean` (the fraction `ρ` of the rejected tries is at most `157/400`),
      `key_multi_num_aux` (`V·2^-127 + 79·V·ρ^66 + coll ≤ V·2^-82` for `coll ≤ V²·2^-147`),
      `inv_one_sub_key_multi` (`(1 - V·2^-82)⁻¹ ≤ 1 + V·2^-81`).

    The inequalities are read in `ℝ` (`ENNReal.toReal_le_toReal`) and closed by `linarith`, given
    the products `V·V ≤ 2^12·V`, `V·V·V ≤ 2^24·V`, `Q·V·V ≤ 2^12·Q·V`. With a hypothesis on
    `2^82` in the context, `linarith` and `positivity` reach the recursion limit, so
    `inv_one_sub_le_aux` is stated for an abstract `x`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## Several vaults -/

theorem favilla_sums_multi (N : ℕ) :
    ∑ e : Fin N, (segwitLen e - 1 + 2 ^ 96 * min (segwitLen e) 1) = N * (1 + 2 ^ 96) ∧
      ∑ e : Fin N, (segwitLen e - 1) = N ∧ ∑ e : Fin N, segwitLen e = 2 * N := by
  simp [segwitLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]

theorem choose_two_le (N : ℕ) : N.choose 2 ≤ N * N := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- The terms of the leak game for `N ≤ 110·V` entries, `1 ≤ V ≤ 2^12`: at most
    `V·(Q + 1)·2^-152`. -/
theorem favilla_multi_num {N V : ℕ} (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12) (hN : N ≤ 110 * V)
    (Q : ℕ) :
    favC0 N Q + favC1 N Q * ((N : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹)) ≤
      (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := favilla_sums_multi N
  unfold favC0 favC1
  rw [h1, h2, h3, card_answer]
  have hc : (N.choose 2 : ℝ≥0∞) ≤ ((110 * V * (110 * V) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (choose_two_le N).trans (Nat.mul_le_mul hN hN)
  calc _ ≤ (Q : ℝ≥0∞) * ((110 * V * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((110 * V : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((110 * V : ℕ) : ℝ≥0∞) * ((2 * (110 * V) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((Q + 1 : ℕ) : ℝ≥0∞) * ((110 * V : ℕ) : ℝ≥0∞) + ((110 * V * (110 * V) : ℕ) : ℝ≥0∞)) *
          (((110 * V : ℕ) : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹)) := by
        have hN' : (N : ℝ≥0∞) ≤ ((110 * V : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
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

/-- `collMulti N ≤ V²·2^-147` for `N ≤ 110·V` entries. -/
theorem collMulti_le {N V : ℕ} (hN : N ≤ 110 * V) :
    collMulti N ≤ ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹ := by
  obtain ⟨-, h2, h3⟩ := favilla_sums_multi N
  unfold collMulti
  rw [h2, h3, card_answer]
  have hc : (N.choose 2 : ℝ≥0∞) ≤ ((110 * V * (110 * V) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (choose_two_le N).trans (Nat.mul_le_mul hN hN)
  have hd : (N * (N - 1) / 2 : ℕ) ≤ 6050 * (V * V) :=
    calc N * (N - 1) / 2 ≤ 110 * V * (110 * V) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hN ((Nat.sub_le _ _).trans hN))
      _ = 6050 * (V * V) := by
          rw [show 110 * V * (110 * V) = 2 * (6050 * (V * V)) by ring]
          exact Nat.mul_div_cancel_left _ (by norm_num)
  have hd' : ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) ≤ ((6050 * (V * V) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hd
  have hN' : (N : ℝ≥0∞) ≤ ((110 * V : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
  calc _ ≤ ((110 * V * (110 * V) : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
        ((110 * V : ℕ) : ℝ≥0∞) * ((2 * (110 * V) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((6050 * (V * V) : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
          (by simp [ENNReal.mul_eq_top])).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
        have hVV : (0 : ℝ) ≤ (V : ℝ) * V := mul_self_nonneg _
        nlinarith

/-! ## The KEY as built: 79 commitments in each of `V` vaults -/

/-- With 66 tries per scalar and per co-signature key, at most `V ≤ 2^12` vaults fail to be
    derived (or have two equal commitments, given `collV`) with probability at most `V·2^-82`. -/
theorem key_multi_num_aux {V : ℕ} (hV : V ≤ 2 ^ 12) (ρ collV : ℝ≥0∞) (hρ : ρ ≤ 157 / 400)
    (hcoll : collV ≤ ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) :
    (V : ℝ≥0∞) * (2 ^ 127)⁻¹ + ((V * 79 : ℕ) : ℝ≥0∞) * ρ ^ (65 + 1) + collV ≤
      (V : ℝ≥0∞) * (2 ^ 82)⁻¹ := by
  calc _ ≤ (V : ℝ≥0∞) * (2 ^ 127)⁻¹ + ((V * 79 : ℕ) : ℝ≥0∞) * (157 / 400) ^ (65 + 1) +
        ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹ := by gcongr
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
          (by simp [ENNReal.mul_eq_top])).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
        have hv0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
        have hV' : (V : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hV
        have e1 : (V : ℝ) * V ≤ 2 ^ 12 * V := mul_le_mul_of_nonneg_right hV' hv0
        linarith

theorem two_pow_aux : (2 : ℝ≥0∞) ^ 12 * (2 ^ 82)⁻¹ ≤ 2⁻¹ := by toReal_le

/-- `(1 - x)⁻¹ ≤ 1 + 2x` for `x ≤ 1/2`. -/
theorem inv_one_sub_le_aux {x : ℝ≥0∞} (hx : x ≤ 2⁻¹) : (1 - x)⁻¹ ≤ 1 + 2 * x := by
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hx
  have hxr : x.toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by simp) hx
    simpa [ENNReal.toReal_inv] using this
  have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hx1 : x ≤ 1 := hx.trans (ENNReal.inv_le_one.mpr one_le_two)
  have h0 : (1 - x) ≠ 0 := by
    intro h
    have := tsub_eq_zero_iff_le.mp h
    have h2 : x.toReal ≥ 1 := by
      have := ENNReal.toReal_mono hxt this
      simpa using this
    linarith
  refine (ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr h0)
    (by simp [hxt, ENNReal.mul_eq_top])).mp ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hx1 ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top (by simp [hxt, ENNReal.mul_eq_top]),
    ENNReal.toReal_mul]
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hpos : 0 < 1 - x.toReal := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

/-- `(1 - V·2^-82)⁻¹ ≤ 1 + V·2^-81` for `V ≤ 2^12`. -/
theorem inv_one_sub_key_multi {V : ℕ} (hV : V ≤ 2 ^ 12) :
    (1 - (V : ℝ≥0∞) * (2 ^ 82)⁻¹)⁻¹ ≤ 1 + (V : ℝ≥0∞) * (2 ^ 81)⁻¹ := by
  have hx : (V : ℝ≥0∞) * (2 ^ 82)⁻¹ ≤ 2⁻¹ :=
    calc (V : ℝ≥0∞) * (2 ^ 82)⁻¹ ≤ 2 ^ 12 * (2 ^ 82)⁻¹ := by
          gcongr
          exact_mod_cast hV
      _ ≤ 2⁻¹ := two_pow_aux
  refine (inv_one_sub_le_aux hx).trans (le_of_eq ?_)
  have e : (2 : ℝ≥0∞) ^ 82 = 2 ^ 81 * 2 := pow_succ 2 81
  rw [e, ENNReal.mul_inv (by simp) (by simp)]
  calc 1 + 2 * ((V : ℝ≥0∞) * ((2 ^ 81)⁻¹ * 2⁻¹)) =
        1 + (V : ℝ≥0∞) * (2 ^ 81)⁻¹ * (2 * 2⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

end Introspection.PQSB
