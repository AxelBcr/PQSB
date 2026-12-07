/-
What secp256k1 gives the model, as far as it follows from the sizes of its two primes.

`FirstCoord` is the model of the first coordinate. This file does not construct it for secp256k1:
that needs the curve's group and that it has `n` points. It proves the parts that are arithmetic:
the size conditions that the theorems ask of a first number of 30 bytes, and that two points of
`y^2 = x^3 + 7` with the same first coordinate are equal or opposite. That `n` is prime is taken as
the hypothesis `[Fact (Nat.Prime secpN)]` and not proved.
-/
import GateProof.Curve

namespace Gate

open Finset
open scoped Classical

/-- The field prime of secp256k1. -/
def secpP : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- The group order of secp256k1. -/
def secpN : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- `p ≤ 2n`: a first number has at most two first coordinates, so at most four points
(`FirstCoord.lam_le_four`). -/
theorem secpP_le_two_mul : secpP ≤ 2 * secpN := by norm_num [secpP, secpN]

/-- `p - n` is below `2^129`. -/
theorem secpP_sub_lt : secpP < 2 ^ 129 + secpN := by norm_num [secpP, secpN]

/-- A number of 30 bytes is at least `p - n`. -/
theorem secp_large_of_len {v : ℕ} (h : derIntLen v = 30) : secpP ≤ v + secpN := by
  have h1 := ((derIntLen_eq_iff (by norm_num)).mp h).1
  have h2 := secpP_sub_lt
  have h3 : (2 : ℕ) ^ 129 ≤ 2 ^ (8 * 30 - 9) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

/-- For a number `v` of 30 bytes, `n - v` is at least `p - n` too. -/
theorem secp_neg_large_of_len {v : ℕ} (h : derIntLen v = 30) : secpP ≤ (secpN - v) + secpN := by
  have h1 := ((derIntLen_eq_iff (by norm_num)).mp h).2
  have h2 : secpP + 2 ^ (8 * 30 - 1) ≤ 2 * secpN := by norm_num [secpP, secpN]
  omega

/-- A number of 30 bytes is below `n`. -/
theorem secp_lt_of_len {v : ℕ} (h : derIntLen v = 30) : v < secpN := by
  have h1 := ((derIntLen_eq_iff (by norm_num)).mp h).2
  have h2 : (2 : ℕ) ^ (8 * 30 - 1) < secpN := by norm_num [secpN]
  omega

/-- **Same first coordinate, equal or opposite.** On `y^2 = x^3 + 7` over any field, two points
with the same first coordinate have second coordinates that are equal or opposite. This is the
property `x_inj` of `FirstCoord`, on coordinates. -/
theorem same_first_coordinate {F : Type*} [Field F] {x y1 y2 : F}
    (h1 : y1 ^ 2 = x ^ 3 + 7) (h2 : y2 ^ 2 = x ^ 3 + 7) : y2 = y1 ∨ y2 = -y1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (h2.trans h1.symm)

section

variable [Fact (Nat.Prime secpN)]

/-- **A first number of 30 bytes on secp256k1.** Given the model of the first coordinate with the
primes of secp256k1, a first number of 30 bytes has exactly one pair of points, and its negative
has at most two. These are the hypotheses on `r0` of S2, S5, S7 and S11, from the construction's
"`r0` encodes in exactly 30 bytes" alone. -/
theorem secp_onlyPair {fn : ZMod secpN → ZMod secpN} (c : FirstCoord secpN secpP fn)
    {k r0 : ZMod secpN} (hk : k ≠ 0) (hfk : fn k = r0) (hr : derIntLen r0.val = 30) :
    OnlyPair fn r0 k ∧ lam fn (-r0) ≤ 2 := by
  refine ⟨c.onlyPair hk hfk (secp_large_of_len hr), c.lam_le_two ?_⟩
  rw [ZMod.neg_val, if_neg (ne_zero_of_len hr)]
  exact secp_neg_large_of_len hr

/-- Every first number on secp256k1 has at most four points. -/
theorem secp_lam_le_four {fn : ZMod secpN → ZMod secpN} (c : FirstCoord secpN secpP fn)
    (r : ZMod secpN) : lam fn r ≤ 4 :=
  c.lam_le_four secpP_le_two_mul r

end

end Gate
