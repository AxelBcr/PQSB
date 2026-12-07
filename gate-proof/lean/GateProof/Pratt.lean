/-
A primality certificate that Lean's kernel can check.

Lucas's test: `p` is prime if some `a` has `a^(p-1) = 1` modulo `p` and `a^((p-1)/q) ≠ 1` for every
prime `q` that divides `p - 1`. The powers are computed by repeated squaring, which the kernel
evaluates on numbers of 256 bits in a moment. `SecpPrime.lean` applies it to the group order of
secp256k1 and to the primes that its certificate rests on.
-/
import Mathlib

namespace Gate

/-- `acc * a^b` modulo `m` by repeated squaring, in at most `fuel` steps. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, b, m, acc =>
    if b = 0 then acc
    else powModAux fuel (a * a % m) (b / 2) m (if b % 2 = 1 then acc * a % m else acc)

theorem powModAux_modEq : ∀ (fuel a b m acc : ℕ), b < 2 ^ fuel →
    powModAux fuel a b m acc ≡ acc * a ^ b [MOD m]
  | 0, a, b, m, acc, hb => by
    have h0 : b = 0 := by simpa using hb
    subst h0
    simp [powModAux, Nat.ModEq]
  | fuel + 1, a, b, m, acc, hb => by
    unfold powModAux
    have hb' : b / 2 < 2 ^ fuel := by rw [pow_succ] at hb; omega
    by_cases h0 : b = 0
    · subst h0; simp [Nat.ModEq]
    rw [if_neg h0]
    by_cases h1 : b % 2 = 1
    · rw [if_pos h1]
      refine (powModAux_modEq fuel _ _ m _ hb').trans ?_
      have hpow : a ^ b = (a * a) ^ (b / 2) * a := by
        conv_lhs => rw [← Nat.div_add_mod b 2, h1, pow_add, pow_mul, pow_one, sq]
      rw [hpow]
      calc acc * a % m * (a * a % m) ^ (b / 2) ≡ acc * a * (a * a) ^ (b / 2) [MOD m] :=
            Nat.ModEq.mul (Nat.mod_modEq _ _) ((Nat.mod_modEq _ _).pow _)
        _ = acc * ((a * a) ^ (b / 2) * a) := by ring
    · rw [if_neg h1]
      refine (powModAux_modEq fuel _ _ m _ hb').trans ?_
      have hpow : a ^ b = (a * a) ^ (b / 2) := by
        have h2 : b % 2 = 0 := by omega
        conv_lhs => rw [← Nat.div_add_mod b 2, h2, add_zero, pow_mul, sq]
      rw [hpow]
      exact Nat.ModEq.mul_left _ ((Nat.mod_modEq _ _).pow _)

/-- **Lucas's test, with a list of the prime factors of `p - 1`.** `fs` are primes whose product
is `p - 1`, and `a` is the witness. The two conditions on powers are stated with `powModAux`, so
that `decide +kernel` proves them. -/
theorem pratt (p a : ℕ) (fs : List ℕ) (hp : 1 < p) (hlt : p < 2 ^ 300)
    (hprod : fs.prod = p - 1) (hprime : ∀ q ∈ fs, q.Prime)
    (h1 : powModAux 300 a (p - 1) p 1 % p = 1)
    (h2 : ∀ q ∈ fs, powModAux 300 a ((p - 1) / q) p 1 % p ≠ 1) : p.Prime := by
  have key : ∀ e, e < p → (powModAux 300 a e p 1 % p = 1 ↔ (a : ZMod p) ^ e = 1) := by
    intro e he
    have hmod := powModAux_modEq 300 a e p 1 (lt_trans he hlt)
    rw [one_mul] at hmod
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp
    constructor
    · intro h
      have : a ^ e ≡ 1 [MOD p] := by
        unfold Nat.ModEq at hmod ⊢
        rw [← hmod, h, h1p]
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr this
      simpa using this
    · intro h
      have : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mp this
      unfold Nat.ModEq at hmod this
      rw [hmod, this, h1p]
  refine lucas_primality p (a : ZMod p) ((key _ (by omega)).mp h1) ?_
  intro q hq hdvd
  rw [← hprod] at hdvd
  obtain ⟨f, hf, hqf⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
  have hqf' : q = f := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf)).mp hqf
  subst hqf'
  intro hc
  exact h2 q hf ((key _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).mpr hc)

end Gate
