import Introspection.PQSB.FavillaKeyBlock

/-! The leaked-scalar term of the Favilla KEY bound, in the units of the reply to issue 7
    (answer 5).

    The adversary of the leak game receives, besides the commitments, `s >> 204` of every scalar:
    what it does not know of a scalar is its low 204 bits. `offGenMulti_le` bounds its win by
    `favC0 N Q + favC1 N Q · ε` with `ε = N · (2^-204 + 2 · 2^-200)`, the average guessing
    probability of the `N` scalars. `favilla_eps_le` bounds `ε` by `2^-190` for `N ≤ 110`. Here
    the same `ε` is computed exactly and bounded in the reply's units:

    * `leak_term_scalar`: one scalar, `2^-204 + 2 · 2^-200 = 33 · 2^-204`.
    * `favilla_eps_le_192`: `E · (2^-204 + 2 · 2^-200) ≤ 2^-192` for `E ≤ 124` commitments, so
      for the 79 scalars of the lock with pins (`favilla_eps_79`: exactly `2607 · 2^-204`).
    * `offGen_le_192`: the leak game of `offGen_le` with `2^-192` in place of `2^-190`, for
      `E ≤ 124`.

    Where the term `2 · 2^-200` comes from: the free part of a cell is an interval of width
    `m = freeWidth Lw E`, which holds at most `m / 2^204 + 2` values of `s >> 204`
    (`card_image_div_le`: the whole blocks and the two partial ones at the ends), and
    `(m / 2^204 + 2) / m ≤ 2^-204 + 2 · 2^-200` once `m ≥ 2^200` (`nIn_le`). The `2 · 2^-200` is
    that weakening of the `2 / m`, not a separate leak. The KEY's `m` is far above `2^200`
    (`freeWidth_key`: about `2^247.3`), so its true term is about `79 · 2^-204 = 2^-197.7`; the
    bounds here keep the weakened form.

    Not done here: the quantum reading of the term (the reply's rule, `192 / 2 = 96`) is a rule
    of thumb, not a statement of this file. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-- The guessing term of one scalar in the leak game, `2^-204 + 2 · 2^-200`, is exactly
    `33 · 2^-204`. -/
theorem leak_term_scalar :
    ((2 : ℝ≥0∞) ^ 204)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 200)⁻¹ = 33 * ((2 : ℝ≥0∞) ^ 204)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top])
    (by simp [ENNReal.mul_eq_top])).mp ?_
  simp [ENNReal.toReal_add, ENNReal.mul_eq_top]
  norm_num

/-- `E · (2^-204 + 2 · 2^-200) ≤ 2^-192` for `E ≤ 124`: the average guessing probability of the
    leaked scalars is at most `2^-192`, two bits below `favilla_eps_le`. -/
theorem favilla_eps_le_192 {E : ℕ} (hE : E ≤ 124) :
    (E : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) ≤ (2 ^ 192)⁻¹ := by
  calc _ ≤ 124 * ((2 ^ 204 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 200)⁻¹) := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top]) (by simp)).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top]
        norm_num

/-- The 79 scalars of the lock with pins: the average guessing probability is exactly
    `2607 · 2^-204`, below `2^-192` (`log2 2607 = 11.35`, so about `2^-192.65`). -/
theorem favilla_eps_79 :
    (79 : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) = 2607 * (2 ^ 204)⁻¹ ∧
      (79 : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) ≤ (2 ^ 192)⁻¹ := by
  have h := favilla_eps_le_192 (E := 79) (by norm_num)
  refine ⟨?_, by simpa using h⟩
  rw [leak_term_scalar, ← mul_assoc]
  norm_num

variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- **The leak game with the guessing term `2^-192`**: `offGen_le` for `E ≤ 124` commitments
    (so for the 79 scalars of the lock with pins), with `favC1 E Q · 2^-192` in place of
    `favC1 E Q · 2^-190`. -/
theorem offGen_le_192 (hE : E ≤ 124) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
      favC0 E Q + favC1 E Q * (2 ^ 192)⁻¹ :=
  (offGenMulti_le Lw E hm cells okc allowed adm ht adv Q hQ).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (favilla_eps_le_192 hE)))

end Introspection.PQSB
