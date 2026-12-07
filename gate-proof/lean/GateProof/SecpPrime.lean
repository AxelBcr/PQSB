/-
The group order of secp256k1 is prime.

A Pratt certificate: for `n` and for every prime above a million that the certificate rests on, a
witness and the prime factors of the number below it, checked by `pratt`. Primes below a million
are checked by `norm_num`. The file was generated from the factorizations. Lean checks every
product and every power, so nothing rests on how they were found.

With this, `Fact (Nat.Prime secpN)` is an instance, and the theorems of this project can be
stated at the order of secp256k1 itself.
-/
import GateProof.Pratt
import GateProof.Secp

namespace Gate

private theorem prime_1627771 : Nat.Prime 1627771 := by
  refine pratt _ 3 [2, 3, 5, 29, 1871] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_4681609 : Nat.Prime 4681609 := by
  refine pratt _ 23 [2, 2, 2, 3, 97, 2011] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_44706919 : Nat.Prime 44706919 := by
  refine pratt _ 6 [2, 3, 797, 9349] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_545358713 : Nat.Prime 545358713 := by
  refine pratt _ 5 [2, 2, 2, 41, 59, 28181] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_297159362677 : Nat.Prime 297159362677 := by
  have := prime_1627771
  refine pratt _ 2 [2, 2, 3, 3, 11, 461, 1627771] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_107361793816595537 : Nat.Prime 107361793816595537 := by
  have := prime_4681609
  refine pratt _ 3 [2, 2, 2, 2, 16699, 85831, 4681609] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_174723607534414371449 : Nat.Prime 174723607534414371449 := by
  have := prime_44706919
  refine pratt _ 3 [2, 2, 2, 17, 59, 4051, 120233, 44706919] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_29047611873442575647497758179 : Nat.Prime 29047611873442575647497758179 := by
  have := prime_545358713
  have := prime_297159362677
  refine pratt _ 2 [2, 293, 305873, 545358713, 297159362677] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

private theorem prime_341948486974166000522343609283189 : Nat.Prime 341948486974166000522343609283189 := by
  have := prime_29047611873442575647497758179
  refine pratt _ 2 [2, 2, 3, 3, 3, 109, 29047611873442575647497758179] (by norm_num) (by decide +kernel) (by norm_num) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

/-- **The group order of secp256k1 is prime.** -/
theorem secpN_prime : Nat.Prime secpN := by
  have := prime_107361793816595537
  have := prime_174723607534414371449
  have := prime_341948486974166000522343609283189
  refine pratt _ 7 [2, 2, 2, 2, 2, 2, 3, 149, 631, 107361793816595537, 174723607534414371449, 341948486974166000522343609283189] (by norm_num [secpN]) (by decide +kernel) (by norm_num [secpN]) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | norm_num

/-- The order of secp256k1 is prime, as an instance. -/
instance : Fact (Nat.Prime secpN) := ⟨secpN_prime⟩

open Finset in
open scoped Classical in
/-- **S11 at the order of secp256k1.** No hypothesis on `n` is left: it is prime and not 2. What
remains assumed about the curve is `FirstCoord`, the model of the first coordinate. That `r0` is
at least `p - n` follows from its 30 bytes. -/
theorem secp_gate_count {fn : ZMod secpN → ZMod secpN} (c : FirstCoord secpN secpP fn)
    {k r0 s0 : ZMod secpN} {cap : ℕ} (hk : k ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0)
    (hr : derIntLen r0.val = 30) (hcap : 38 ≤ cap) (hrange : InRange (lenBound cap) s0) :
    secpN * (4 * lenBound cap) ≤
      (univ.filter (fun p : ZMod secpN × ZMod secpN =>
        GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod secpN × ZMod secpN =>
        GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ≤
      secpN * (4 * lenBound cap) +
        4 * ∑ w ∈ (shortSigs cap).filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 :=
  gate_count_curve c (by norm_num [secpN]) hk hs0 hfk (secp_large_of_len hr) hr hcap hrange

end Gate
