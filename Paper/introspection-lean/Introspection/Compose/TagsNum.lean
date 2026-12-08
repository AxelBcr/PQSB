import Introspection.Compose.AlphaNum

/-! The numbers of the levels of the lock with tags (`p2wsh_tags.LEVELS`): the lengths of `T`,
    the free width of the builder's cells, and `α` at each level.

    * `tagsD8 D1`, `tagsD9 D1`: position 0's `T` of `D1` bytes, the others 59 (a byte shorter
      for each 8 bits).
    * `freeWidth_tags_113`, `freeWidth_tags_82`: the free part of a cell of the builder at the
      longest length (`L = 2^247 - 1`, `Lmax 31`) for 113 and 82 commitments, about `2^244.99`
      and `2^247.1`; `hm_tags_113`, `hm_tags_82`: at least `2^200`.
    * `tags_alpha_<b>`: `segwitAlpha μ D ≤ 2^-(b - 0.001)` for the eleven `(μ, D)` of the levels
      (and of the paper's 96-bit row): 64, 72, 80, 88 (8 positions, cap 1), 79, 87, 95 (8
      positions, cap 2), 77, 85, 93 (9 positions, cap 4), 96 (8 positions, cap 1, the paper's
      Table `tab:segwit-levels`; no level of the code). The first term is `pqsb-lean`'s
      `arrNum μ D / q^(h+1)` (`2^-b` to within `10^-5` bits), the second the bias of the
      `h + 1` digests (`2^-124.48` for 8 positions, `2^-124.33` for 9). Proof as
      `segwit_alpha_88`, once for all in `segwitAlpha_le_of_cert`: the kernel checks the
      1000-th power certificate, inline at each use by `decide +kernel` (`pow_mul_le_one`,
      `le_two_rpow_neg`), with no limit raised. -/
namespace Introspection.PQSB
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- The lengths of `T` of a level with 8 positions. -/
def tagsD8 (D1 : ℕ) : Fin 8 → ℕ := ![D1, 59, 59, 59, 59, 59, 59, 59]

/-- The lengths of `T` of a level with 9 positions. -/
def tagsD9 (D1 : ℕ) : Fin 9 → ℕ := ![D1, 59, 59, 59, 59, 59, 59, 59, 59]

theorem tagsD8_le {D1 : ℕ} (h : D1 ≤ 59) : ∀ i, tagsD8 D1 i ≤ 59 := by
  intro i
  fin_cases i <;> simp [tagsD8, h]

theorem tagsD9_le {D1 : ℕ} (h : D1 ≤ 59) : ∀ i, tagsD9 D1 i ≤ 59 := by
  intro i
  fin_cases i <;> simp [tagsD9, h]

/-- The free width of the builder's cells at the longest length for 113 commitments. -/
theorem freeWidth_tags_113 :
    freeWidth (2 ^ 247 - 1) 113 =
      56038760001466632187845471174005486376190195514330871836120585771993497384 := by
  norm_num [freeWidth, width, hi, lo, curveOrder]

instance : NeZero (freeWidth (2 ^ 247 - 1) 113) := ⟨by rw [freeWidth_tags_113]; norm_num⟩

theorem hm_tags_113 : 2 ^ 200 ≤ freeWidth (2 ^ 247 - 1) 113 := by
  rw [freeWidth_tags_113]; norm_num

/-- The free width of the builder's cells at the longest length for 82 commitments. -/
theorem freeWidth_tags_82 :
    freeWidth (2 ^ 247 - 1) 82 =
      248220465685938871668287648884858796367273223155174397184569426898701167643 := by
  norm_num [freeWidth, width, hi, lo, curveOrder]

instance : NeZero (freeWidth (2 ^ 247 - 1) 82) := ⟨by rw [freeWidth_tags_82]; norm_num⟩

theorem hm_tags_82 : 2 ^ 200 ≤ freeWidth (2 ^ 247 - 1) 82 := by
  rw [freeWidth_tags_82]; norm_num

/-- `segwitAlpha μ D ≤ 2 ^ (-r)` for `r = e / k`, from the kernel certificate of
    `segwit_alpha_88`: `N ^ k * 2 ^ e ≤ M ^ k` with `M = q^(h+1) 2^256` and `N` the two terms of
    `segwitAlpha` over `M`, `arrNum μ D * 2^256 + (h + 1) (2^256 - q) q^(h+1)`. The certificate
    `hc` is proved inline by `decide +kernel` where this is used (as a separate `have` it hits
    the recursion limit when unified). -/
theorem segwitAlpha_le_of_cert {h : ℕ} (μ : ℕ) (D : Fin h → ℕ) (k e : ℕ) (r : ℝ) (hk : k ≠ 0)
    (hr : r = (e : ℝ) / k)
    (hc : (_root_.PQSB.arrNum μ D * 2 ^ 256 + (h + 1) * (2 ^ 256 - qS) * qS ^ (h + 1)) ^ k *
        2 ^ e ≤ (qS ^ (h + 1) * 2 ^ 256) ^ k) :
    segwitAlpha μ D ≤ (2 : ℝ≥0∞) ^ (-r) := by
  have h1 := pow_mul_le_one (_root_.PQSB.arrNum μ D) (2 ^ 256 - qS) (qS ^ (h + 1)) (2 ^ 256)
    (h + 1) k e (pow_ne_zero _ _root_.PQSB.secpQ_pos.ne') (pow_ne_zero _ two_ne_zero) hc
  have eQ : ((qS ^ (h + 1) : ℕ) : ℝ≥0∞) = (qS : ℝ≥0∞) ^ (h + 1) := by rw [Nat.cast_pow]
  have eT : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hα : segwitAlpha μ D =
      ((_root_.PQSB.arrNum μ D : ℕ) : ℝ≥0∞) / ((qS ^ (h + 1) : ℕ) : ℝ≥0∞) +
        ((h + 1 : ℕ) : ℝ≥0∞) * (((2 ^ 256 - qS : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
    rw [eQ, eT]
    rfl
  subst hr
  rw [hα]
  exact le_two_rpow_neg hk h1

theorem tags_alpha_64 : segwitAlpha 1 (tagsD8 58) ≤ (2 : ℝ≥0∞) ^ (-(63999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 1 (tagsD8 58) 1000 63999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_72 : segwitAlpha 1 (tagsD8 57) ≤ (2 : ℝ≥0∞) ^ (-(71999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 1 (tagsD8 57) 1000 71999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_80 : segwitAlpha 1 (tagsD8 56) ≤ (2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 1 (tagsD8 56) 1000 79999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_88 : segwitAlpha 1 (tagsD8 55) ≤ (2 : ℝ≥0∞) ^ (-(87999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 1 (tagsD8 55) 1000 87999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_96 : segwitAlpha 1 (tagsD8 54) ≤ (2 : ℝ≥0∞) ^ (-(95999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 1 (tagsD8 54) 1000 95999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_79 : segwitAlpha 2 (tagsD8 56) ≤ (2 : ℝ≥0∞) ^ (-(78999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 2 (tagsD8 56) 1000 78999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_87 : segwitAlpha 2 (tagsD8 55) ≤ (2 : ℝ≥0∞) ^ (-(86999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 2 (tagsD8 55) 1000 86999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_95 : segwitAlpha 2 (tagsD8 54) ≤ (2 : ℝ≥0∞) ^ (-(94999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 2 (tagsD8 54) 1000 94999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_77 : segwitAlpha 4 (tagsD9 57) ≤ (2 : ℝ≥0∞) ^ (-(76999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 4 (tagsD9 57) 1000 76999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_85 : segwitAlpha 4 (tagsD9 56) ≤ (2 : ℝ≥0∞) ^ (-(84999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 4 (tagsD9 56) 1000 84999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

theorem tags_alpha_93 : segwitAlpha 4 (tagsD9 55) ≤ (2 : ℝ≥0∞) ^ (-(92999 / 1000 : ℝ)) :=
  segwitAlpha_le_of_cert 4 (tagsD9 55) 1000 92999 _ (by norm_num) (by norm_num)
    (by decide +kernel)

end Introspection.PQSB
