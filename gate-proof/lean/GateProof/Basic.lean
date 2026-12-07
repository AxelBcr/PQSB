/-
The setting of the gate, and verification as key recovery (S1).

Points are represented by their scalars: the scalar `q : ZMod n` stands for the point `q G`, and `0`
for the identity. `GateProof/Curve.lean` shows that this loses nothing against a group of points.
-/
import Mathlib

namespace Gate

variable {n : ℕ} [Fact n.Prime]

/-- `σ` is `+1` or `-1`. -/
def IsSign (σ : ZMod n) : Prop := σ = 1 ∨ σ = -1

/-- The nonce point of a check, `N = (z / s) G + (r / s) Q`, as a scalar. -/
def noncePoint (Q z r s : ZMod n) : ZMod n := z / s + r / s * Q

/-- ECDSA verification as Bitcoin does it, for the key `Q`, the digest `z` and the signature
`(r, s)`. `fn` is the first number of a point. Its value at the identity is never used. -/
def Verify (fn : ZMod n → ZMod n) (Q z r s : ZMod n) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧ noncePoint Q z r s ≠ 0 ∧ fn (noncePoint Q z r s) = r

/-- The points with first number `r0` are exactly `R0 = k G` and `-R0`. -/
def OnlyPair (fn : ZMod n → ZMod n) (r0 k : ZMod n) : Prop :=
  ∀ N, N ≠ 0 → (fn N = r0 ↔ N = k ∨ N = -k)

/-- The scalar of a key that the opening fits: `(σ s0 k - z) / r0`. -/
def keyScalar (σ s0 k z r0 : ZMod n) : ZMod n := (σ * s0 * k - z) / r0

/-- The four checks of a gate. `H = (r0, s0)` is checked under `A` for `X` and under `B` for `Y`.
`T = (r, s)` is checked under `B` for `X'` and under `A` for `Y'`. -/
def Checks (fn : ZMod n → ZMod n) (r0 s0 X Y X' Y' A B r s : ZMod n) : Prop :=
  Verify fn A X r0 s0 ∧ Verify fn B X' r s ∧ Verify fn B Y r0 s0 ∧ Verify fn A Y' r s

/-- The four checks when `T` has the type of `H`: both signatures see the digests `X` and `Y`. -/
def Passes (fn : ZMod n → ZMod n) (r0 s0 X Y A B r s : ZMod n) : Prop :=
  Checks fn r0 s0 X Y X Y A B r s

/-- If `n` is not 2, then 2 is not zero modulo `n`. -/
theorem two_ne_zero_of (hn : n ≠ 2) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hn ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h')

theorem IsSign.ne_zero {σ : ZMod n} (h : IsSign σ) : σ ≠ 0 := by
  rcases h with rfl | rfl <;> simp

theorem IsSign.neg {σ : ZMod n} (h : IsSign σ) : IsSign (-σ) := by
  rcases h with rfl | rfl <;> simp [IsSign]

theorem IsSign.mul_self {σ : ZMod n} (h : IsSign σ) : σ * σ = 1 := by
  rcases h with rfl | rfl <;> simp

/-- **S1. Verification as key recovery.** A signature verifies exactly when the key is
`(s N - z G) / r` for a point `N` with first number `r`. -/
theorem verify_iff_recover (fn : ZMod n → ZMod n) (Q z r s : ZMod n) :
    Verify fn Q z r s ↔ r ≠ 0 ∧ s ≠ 0 ∧ ∃ N, N ≠ 0 ∧ fn N = r ∧ Q = (s * N - z) / r := by
  constructor
  · rintro ⟨hr, hs, hN, hf⟩
    refine ⟨hr, hs, _, hN, hf, ?_⟩
    unfold noncePoint
    field_simp
    ring
  · rintro ⟨hr, hs, N, hN, hf, rfl⟩
    have h : noncePoint ((s * N - z) / r) z r s = N := by
      unfold noncePoint
      field_simp
      ring
    exact ⟨hr, hs, by rwa [h], by rwa [h]⟩

/-- A signature and the one with the second number `n - s` verify together, when a point and its
negative have the same first number. Bitcoin Core replaces `s` by `n - s` when `s > n / 2` before
it verifies. By this theorem that changes nothing about which signatures are accepted. -/
theorem verify_neg_s {fn : ZMod n → ZMod n} (hneg : ∀ N, fn (-N) = fn N) (Q z r s : ZMod n) :
    Verify fn Q z r (-s) ↔ Verify fn Q z r s := by
  have h : noncePoint Q z r (-s) = -noncePoint Q z r s := by unfold noncePoint; ring
  unfold Verify
  rw [h, hneg, neg_ne_zero, neg_ne_zero]

end Gate
