import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Linarith

/-! Numerics shared by the PQSB headline files.

    `toReal_le` proves an inequality between finite values of `ℝ≥0∞` built from numerals and
    casts of natural numbers, by reading it in `ℝ`. It is scoped to `Introspection.PQSB`:
    the files of that namespace get it by importing this one. -/
namespace Introspection.PQSB

/-- Proves an inequality between finite values of `ℝ≥0∞` built from numerals and casts
    of natural numbers by reading it in `ℝ`. Powers of 2 above `2^256` are not
    evaluated (`exponentiation.threshold`), so the bounds below use none. -/
scoped macro "toReal_le" : tactic => `(tactic| (
  refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])).mp ?_
  simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
  linarith))

end Introspection.PQSB
