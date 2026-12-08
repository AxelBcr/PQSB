import Introspection.Compose.GammaBasic
import Introspection.Compose.AlphaLegacyCount

/-! The 140-bit layout of PQSB-legacy: `Γ ≤ 1.3` and `α ≤ 2^-139.999` (slice GN).

    `legacy140`: `legacy_four.LEVELS[140]`, lengths `(56, 56, 55, 55)`, subset sizes `(3, 4, 5)`,
    vectors of `(28, 29, 30, 28)` scalars, `K = 230` list entries; `m = (1, C(230, 3), C(227, 4),
    C(223, 5))`. Computed outside Lean, `Γ` is about `1.1288` (per slot `1 + 2^-96`, `1.0131`,
    `1.0028`, `1.1111`; the paper's `Γ ≈ 1.13`); `legacy_gamma_140` proves `Γ ≤ 13/10`.

    Proof of `legacy_gamma_140`. With `M = 2^256`, `X = M^m - (q - a)^m` and
    `Y = M^m - (M - N a)^m`, the factor of a slot is `N X / Y` (the powers `M^m` cancel) and
    `N X · a M ≤ (M - q + a) (M + m N a) · Y` (`factor_nat`, `slot_le`): that is
    `Γ_i ≤ (1 + (M - q) / a) (1 + m N a / M)`. It comes from two Bernoulli bounds in `ℕ`, with
    `m` kept symbolic: `M (M^m - c^m) ≤ m (M - c) M^m` (`pow_sub_le`, for the numerator with
    `c = q - a`) and `b^m (M + m (M - b)) ≤ M^(m+1)` (`pow_mul_le`, for the denominator with
    `b = M - N a`). The product of the four bounds is about `1.2631`; it is below `13/10` by a
    comparison of numbers of about 1000 bits (`prod_le_of`, `decide +kernel`), once `legM` is
    written as the four numbers `1`, `C(230, 3)`, `C(227, 4)` and `C(223, 5)` (`legM_eq`, by
    `Nat.choose_eq_descFactorial_div_factorial`). The huge exponents `2^(256 |LegIdx|)` of
    `legNmax` never occur.

    Proof of `legacy_alpha_140`: as `legacy_alpha_124` (`AlphaLegacyCount.lean`): with
    `A_D = accNum D · 2^256 + 2 (2^256 - q) q^2` and `B = q^2 · 2^256`, each slot is `A_D / B`
    (`slot_eq`), so `α = (∏_i A_{D_i}) / B^4` (`prod_frac`), and
    `(∏_i A_{D_i})^1000 · 2^139999 < (B^4)^1000` by `decide +kernel` (the true value of
    `∏ A / B^4` is `2^-139.99999...`; `cert140`), cast to `ℝ≥0∞` and then the `1000`-th root
    (`cert_root_le`). -/
namespace Introspection.PQSB
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- The 140-bit layout (`legacy_four.LEVELS[140]`). -/
def legacy140 : Script.Legacy := ⟨![56, 56, 55, 55], ![3, 4, 5], ![28, 29, 30, 28], 230⟩

theorem legacy140_ok : legacy140.Ok :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## `Γ` -/

/-- Bernoulli: `M (M^m - c^m) ≤ m (M - c) M^m` for `c ≤ M`. -/
private theorem pow_sub_le (M c m : ℕ) (hc : c ≤ M) :
    M * (M ^ m - c ^ m) ≤ m * (M - c) * M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : c ^ m ≤ M ^ m := Nat.pow_le_pow_left hc m
    have h2 : c ^ (m + 1) ≤ M ^ (m + 1) := Nat.pow_le_pow_left hc _
    have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg _
    have hMc : (0 : ℤ) ≤ (M : ℤ) - c := sub_nonneg.mpr (Nat.cast_le.mpr hc)
    have h1z : (c : ℤ) ^ m ≤ (M : ℤ) ^ m := by exact_mod_cast h1
    zify [h1, h2, hc] at ih ⊢
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hM, mul_le_mul_of_nonneg_left h1z (mul_nonneg hM hMc)]

/-- Bernoulli, the other way: `b^m (M + m (M - b)) ≤ M^(m+1)` for `b ≤ M`. -/
private theorem pow_mul_le (M b m : ℕ) (hb : b ≤ M) :
    b ^ m * (M + m * (M - b)) ≤ M ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : b ^ (m + 1) ≤ M ^ (m + 1) := Nat.pow_le_pow_left hb _
    have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg _
    have hMb : (0 : ℤ) ≤ (M : ℤ) - b := sub_nonneg.mpr (Nat.cast_le.mpr hb)
    have h1z : (b : ℤ) ^ (m + 1) ≤ (M : ℤ) ^ (m + 1) := by exact_mod_cast h1
    zify [hb] at ih ⊢
    simp only [pow_succ] at h1z ih ⊢
    nlinarith [mul_le_mul_of_nonneg_left ih hb0, mul_le_mul_of_nonneg_right h1z hMb]

/-- One slot's factor over the common denominator, in `ℕ`:
    `N (M^m - (q - a)^m) · a M ≤ (M - q + a) (M + m N a) (M^m - (M - N a)^m)`. -/
private theorem factor_nat (M q a N m : ℕ) (hq : q ≤ M) (ha : a ≤ q) (hNa : N * a ≤ M) :
    N * (M ^ m - (q - a) ^ m) * (a * M) ≤
      (M - q + a) * (M + m * N * a) * (M ^ m - (M - N * a) ^ m) := by
  have h1 := pow_sub_le M (q - a) m (by omega)
  have h2 := pow_mul_le M (M - N * a) m (by omega)
  have e1 : M - (q - a) = M - q + a := by omega
  have e2 : M - (M - N * a) = N * a := by omega
  rw [e1] at h1
  rw [e2] at h2
  have hz1 : (q - a) ^ m ≤ M ^ m := Nat.pow_le_pow_left (by omega) m
  have hz2 : (M - N * a) ^ m ≤ M ^ m := Nat.pow_le_pow_left (by omega) m
  have hz3 : (0 : ℤ) ≤ (M : ℤ) - q + a := by omega
  zify [hz1, hz2, hq, ha, hNa] at h1 h2 ⊢
  rw [pow_succ] at h2
  have hNa0 : (0 : ℤ) ≤ (N : ℤ) * a := mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg a)
  nlinarith [mul_le_mul_of_nonneg_left h1 hNa0, mul_le_mul_of_nonneg_left h2 hz3]

/-- The common denominator of two fractions cancels. -/
private theorem div_div_div (X Y P : ℝ≥0∞) (hP0 : P ≠ 0) (hPt : P ≠ ⊤) :
    X / P / (Y / P) = X / Y := by
  rw [← ENNReal.mul_div_mul_right (X / P) (Y / P) hP0 hPt, ENNReal.div_mul_cancel hP0 hPt,
    ENNReal.div_mul_cancel hP0 hPt]

/-- The factor of a slot, `N θ' / θ`, times `a M` is at most `(M - q + a) (M + m N a)`. -/
private theorem slot_le (M q a N m : ℕ) (hq : q ≤ M) (ha : a ≤ q) (hNa : N * a ≤ M)
    (hN : 0 < N) (hA : 0 < a) (hm : 0 < m) (hM : 0 < M) :
    (N : ℝ≥0∞) * ((M ^ m - (q - a) ^ m : ℕ) : ℝ≥0∞) / ((M ^ m : ℕ) : ℝ≥0∞) /
        (((M ^ m - (M - N * a) ^ m : ℕ) : ℝ≥0∞) / ((M ^ m : ℕ) : ℝ≥0∞)) *
        ((a * M : ℕ) : ℝ≥0∞) ≤
      (((M - q + a) * (M + m * N * a) : ℕ) : ℝ≥0∞) := by
  have hP0 : ((M ^ m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pow_pos hM m).ne'
  have hPt : ((M ^ m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hY : 0 < M ^ m - (M - N * a) ^ m :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.sub_lt hM (Nat.mul_pos hN hA)) hm.ne')
  have hY0 : ((M ^ m - (M - N * a) ^ m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hY.ne'
  have hYt : ((M ^ m - (M - N * a) ^ m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [div_div_div _ _ _ hP0 hPt, ← ENNReal.mul_div_right_comm, ENNReal.div_le_iff hY0 hYt]
  exact_mod_cast factor_nat M q a N m hq ha hNa

/-- A product of factors `F i` with `F i · v i ≤ u i` is at most `13/10` when
    `10 ∏ u ≤ 13 ∏ v`. -/
private theorem prod_le_of {ι : Type} [Fintype ι] (F : ι → ℝ≥0∞) (u v : ι → ℕ)
    (hv : ∀ i, v i ≠ 0) (h : ∀ i, F i * (v i : ℝ≥0∞) ≤ (u i : ℝ≥0∞))
    (hc : 10 * ∏ i, u i ≤ 13 * ∏ i, v i) : ∏ i, F i ≤ 13 / 10 := by
  have hV0 : ((∏ i, v i : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => hv i
  have hVt : ((∏ i, v i : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : (∏ i, F i) * ((∏ i, v i : ℕ) : ℝ≥0∞) ≤ ((∏ i, u i : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    gcongr with i
    exact h i
  have h2 : (10 : ℝ≥0∞) * ((∏ i, u i : ℕ) : ℝ≥0∞) ≤ 13 * ((∏ i, v i : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hc
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  refine (ENNReal.mul_le_mul_iff_left hV0 hVt).mp ?_
  calc (∏ i, F i) * 10 * ((∏ i, v i : ℕ) : ℝ≥0∞)
      = 10 * ((∏ i, F i) * ((∏ i, v i : ℕ) : ℝ≥0∞)) := by ring
    _ ≤ 10 * ((∏ i, u i : ℕ) : ℝ≥0∞) := by gcongr
    _ ≤ 13 * ((∏ i, v i : ℕ) : ℝ≥0∞) := h2

/-- `m_i` of the 140-bit layout: `1`, `C(230, 3)`, `C(227, 4)`, `C(223, 5)`. -/
private theorem legM_eq (i : Fin 4) :
    legM legacy140 i = ![1, 2001460, 107734200, 4392741639] i := by
  fin_cases i
  · rfl
  · show Nat.choose 230 3 = 2001460
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  · show Nat.choose 227 4 = 107734200
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  · show Nat.choose 223 5 = 4392741639
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

/-- `Γ ≤ 1.3` at 140 bits. -/
theorem legacy_gamma_140 : legacyGamma legacy140 ≤ 13 / 10 := by
  have hq : qS ≤ 2 ^ 256 := _root_.PQSB.secpQ_range.2.le
  have hs : ∀ i : Fin 4, legA (legacy140.D i) ≤ qS ∧
      legacy140.N i * legA (legacy140.D i) ≤ 2 ^ 256 ∧
      0 < legacy140.N i ∧ 0 < legA (legacy140.D i) ∧
      0 < (![1, 2001460, 107734200, 4392741639] : Fin 4 → ℕ) i := by
    decide +kernel
  unfold legacyGamma
  refine prod_le_of _ (fun i => (2 ^ 256 - qS + legA (legacy140.D i)) *
      (2 ^ 256 + legM legacy140 i * legacy140.N i * legA (legacy140.D i)))
    (fun i => legA (legacy140.D i) * 2 ^ 256) (fun i => ?_) (fun i => ?_) ?_
  · exact (Nat.mul_pos (hs i).2.2.2.1 (by positivity)).ne'
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hs i
    rw [← legM_eq] at h5
    unfold legThetaSim legTheta
    exact slot_le (2 ^ 256) qS (legA (legacy140.D i)) (legacy140.N i) (legM legacy140 i) hq h1
      h2 h3 h4 h5 (by positivity)
  · simp only [legM_eq]
    decide +kernel

/-! ## `α` -/

/-- The product of four fractions over one denominator. -/
private theorem prod_frac (A : Fin 4 → ℕ) (B : ℕ) (hB : B ≠ 0) :
    ∏ i, (A i : ℝ≥0∞) / (B : ℝ≥0∞) = ((∏ i, A i : ℕ) : ℝ≥0∞) / ((B ^ 4 : ℕ) : ℝ≥0∞) := by
  have hB' : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB
  rw [ENNReal.prod_div_distrib_of_ne_zero (fun i _ => hB'), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_prod, Nat.cast_pow]

/-- The kernel certificate of the 140-bit layout, with the bias. -/
private theorem cert140 :
    (∏ i : Fin 4, (_root_.PQSB.accNum (legacy140.D i) * 2 ^ 256 +
        2 * (2 ^ 256 - qS) * qS ^ 2)) ^ 1000 * 2 ^ 139999 < ((qS ^ 2 * 2 ^ 256) ^ 4) ^ 1000 := by
  decide +kernel

/-- `α ≤ 2^-139.999` at 140 bits. -/
theorem legacy_alpha_140 : legacyAlpha legacy140 ≤ (2 : ℝ≥0∞) ^ (-(139999 / 1000 : ℝ)) := by
  have hb : qS ^ 2 * 2 ^ 256 ≠ 0 :=
    (Nat.mul_pos (pow_pos _root_.PQSB.secpQ_pos 2) (by positivity)).ne'
  unfold legacyAlpha
  simp only [slot_eq]
  rw [prod_frac _ _ hb]
  exact (cert_root_le _ _ _ cert140).trans_eq (by norm_num)

end Introspection.PQSB
