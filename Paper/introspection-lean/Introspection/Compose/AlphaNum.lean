import Introspection.Compose.AlphaBasic

/-! The 88-bit lock: `α < 2^-88.093`, and the signer's rule releases signatures (slice N).

    * `segwit_alpha_88`: `segwitAlpha 120 segwitD88 = arrNum 120 segwitD88 / q^10 + 10 modBias
      ≤ 2^-88.093` in `ℝ≥0∞`. `pqsb-lean`'s `segwit_target_88` gives the first term below
      `2^-88.093` with no margin stated (its docstring: `2^-88.0932 < 120 ∏ p_i < 2^-88.0931`);
      `modBias < 2^-127`.
    * `segwitRel_88_nonempty`: the rule of the 88-bit lock (79 commitments, 9 positions, 4 pins,
      at most 120 arrangements) releases `segwitExample` (`picks_segwitExample`,
      `arrangementCount_segwitExample`), so the signer is not the one that never signs.

    Proof. `segwit_alpha_88`: the kernel checks `(arrNum 120 segwitD88 * 2^256 + 10 * (2^256 -
    q) * q^10) ^ 1000 * 2^88093 ≤ (q^10 * 2^256) ^ 1000` by `decide +kernel`, as
    `segwit_target_88` does for the first term, and without raising any limit (the certificate is
    proved inline as the hypothesis of `pow_mul_le_one`: as a separate `have` it hits the
    recursion limit when unified). `pow_mul_le_one`: the product of `a / Q + m (b / T)` with
    `Q T` is `a T + m b Q` (`ENNReal.div_mul_cancel`), so the certificate gives
    `(a / Q + m (b / T)) ^ 1000 * 2^88093 ≤ 1` in `ℝ≥0∞` (`Nat.cast_pow`, cancel `(Q T)^1000`);
    `le_two_rpow_neg` takes the `1000`-th root (`ENNReal.rpow_le_rpow_iff`, `ENNReal.rpow_neg`).
    `segwitRel_88_nonempty`: `segwitExample ∈ segwitRel 79 4 9 120` by `Finset.mem_filter`:
    injective (`decide +kernel`), `picks_segwitExample` and `arrangementCount_segwitExample`
    (the same `Finset`s). -/
namespace Introspection.PQSB
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- `x ^ k * 2 ^ e ≤ 1` gives `x ≤ 2 ^ (-(e / k))`: the `k`-th root. -/
private theorem le_two_rpow_neg {x : ℝ≥0∞} {k e : ℕ} (hk : k ≠ 0) (h : x ^ k * 2 ^ e ≤ 1) :
    x ≤ (2 : ℝ≥0∞) ^ (-((e : ℝ) / k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have e1 : ((2 : ℝ≥0∞) ^ ((e : ℝ) / k)) ^ k = 2 ^ e := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hk'.ne',
      ENNReal.rpow_natCast]
  have h1 : (x * 2 ^ ((e : ℝ) / k)) ^ (k : ℝ) ≤ 1 ^ (k : ℝ) := by
    rw [ENNReal.rpow_natCast, mul_pow, e1, ENNReal.one_rpow]
    exact h
  rw [ENNReal.rpow_neg, ENNReal.le_inv_iff_mul_le]
  exact (ENNReal.rpow_le_rpow_iff hk').mp h1

/-- The kernel certificate for `a / Q + m (b / T)`: with `N = a T + m b Q` and `M = Q T`,
    `N ^ k 2 ^ e ≤ M ^ k` gives `(a / Q + m (b / T)) ^ k 2 ^ e ≤ 1`. -/
private theorem pow_mul_le_one (a b Q T m k e : ℕ) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (hc : (a * T + m * b * Q) ^ k * 2 ^ e ≤ (Q * T) ^ k) :
    ((a : ℝ≥0∞) / Q + m * ((b : ℝ≥0∞) / T)) ^ k * 2 ^ e ≤ 1 := by
  have hQ0 : (Q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hM0 : ((Q * T : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hQ hT)
  have hMt : ((Q * T : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hxM : ((a : ℝ≥0∞) / Q + m * ((b : ℝ≥0∞) / T)) * ((Q * T : ℕ) : ℝ≥0∞) =
      ((a * T + m * b * Q : ℕ) : ℝ≥0∞) := by
    push_cast
    calc ((a : ℝ≥0∞) / Q + m * ((b : ℝ≥0∞) / T)) * (Q * T)
        = ((a : ℝ≥0∞) / Q * Q) * T + m * ((b : ℝ≥0∞) / T * T) * Q := by ring
      _ = a * T + m * b * Q := by
        rw [ENNReal.div_mul_cancel hQ0 (ENNReal.natCast_ne_top _),
          ENNReal.div_mul_cancel hT0 (ENNReal.natCast_ne_top _)]
  have hc' : ((a * T + m * b * Q : ℕ) : ℝ≥0∞) ^ k * 2 ^ e ≤ ((Q * T : ℕ) : ℝ≥0∞) ^ k := by
    exact_mod_cast hc
  have h1 : (((a : ℝ≥0∞) / Q + m * ((b : ℝ≥0∞) / T)) ^ k * 2 ^ e) * ((Q * T : ℕ) : ℝ≥0∞) ^ k ≤
      1 * ((Q * T : ℕ) : ℝ≥0∞) ^ k := by
    calc (((a : ℝ≥0∞) / Q + m * ((b : ℝ≥0∞) / T)) ^ k * 2 ^ e) * ((Q * T : ℕ) : ℝ≥0∞) ^ k
        = (((a : ℝ≥0∞) / Q + m * ((b : ℝ≥0∞) / T)) * ((Q * T : ℕ) : ℝ≥0∞)) ^ k * 2 ^ e := by
          rw [mul_pow]; ring
      _ = ((a * T + m * b * Q : ℕ) : ℝ≥0∞) ^ k * 2 ^ e := by rw [hxM]
      _ ≤ ((Q * T : ℕ) : ℝ≥0∞) ^ k := hc'
      _ = 1 * ((Q * T : ℕ) : ℝ≥0∞) ^ k := (one_mul _).symm
  exact (ENNReal.mul_le_mul_iff_left (pow_ne_zero k hM0) (ENNReal.pow_ne_top hMt)).mp h1

/-- The forgery target of the 88-bit lock, `α ≤ 2^-88.093`. -/
theorem segwit_alpha_88 :
    segwitAlpha 120 _root_.PQSB.segwitD88 ≤ (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ)) := by
  have h := pow_mul_le_one (_root_.PQSB.arrNum 120 _root_.PQSB.segwitD88) (2 ^ 256 - qS)
    (qS ^ 10) (2 ^ 256) 10 1000 88093 (pow_ne_zero _ _root_.PQSB.secpQ_pos.ne')
    (pow_ne_zero _ two_ne_zero) (by decide +kernel)
  have eQ : ((qS ^ 10 : ℕ) : ℝ≥0∞) = (qS : ℝ≥0∞) ^ (9 + 1) := by rw [Nat.cast_pow]
  have eT : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hα : segwitAlpha 120 _root_.PQSB.segwitD88 =
      ((_root_.PQSB.arrNum 120 _root_.PQSB.segwitD88 : ℕ) : ℝ≥0∞) / ((qS ^ 10 : ℕ) : ℝ≥0∞) +
        ((10 : ℕ) : ℝ≥0∞) * (((2 ^ 256 - qS : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
    rw [eQ, eT]
    rfl
  rw [hα, show (-(88093 / 1000 : ℝ)) = -(((88093 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) by norm_num]
  exact le_two_rpow_neg (by norm_num) h

/-- The signer of the 88-bit lock has a released assignment. -/
theorem segwitRel_88_nonempty : (segwitRel 79 4 9 120).Nonempty := by
  refine ⟨_root_.PQSB.segwitExample, ?_⟩
  simp only [segwitRel, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, [1, 12, 23, 34], _root_.PQSB.picks_segwitExample, ?_⟩
  · decide +kernel
  · exact _root_.PQSB.arrangementCount_segwitExample.le

end Introspection.PQSB
