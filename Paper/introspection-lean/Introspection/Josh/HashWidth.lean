import Introspection.Malleable.HashChain

/-! The hash width of Proposition 1 for hash chains (answer 5 of the reply to issue 7).

    `HashChain.advantage_distinct_le` takes the type `V` of the link outputs as a parameter and
    reads its width only through `Fintype.card V`. Here it is instantiated at an output space of
    `2^256` values (`Fin (2 ^ 256)`, 32-byte links) and, for comparison with the paper's at-rest
    floor, of `2^160` values (`Fin (2 ^ 160)`, 20-byte links):

    * `advantage_distinct_le_pow`: for `|V| = 2^(b + 1)`, the bound is
      `(Q + 1) * E * ((2^b)⁻¹ + ε)` with `E = N (d + 1)` links.
    * `advantage_distinct_le_256`: `|V| = 2^256`, `(Q + 1) * E * (2 * (2^256)⁻¹ + ε)`: a floor of
      `(Q + 1) * E * 2^-255` for the hash part.
    * `advantage_distinct_le_160`: `|V| = 2^160`, `(Q + 1) * E * (2 * (2^160)⁻¹ + ε)`: the floor
      `(Q + 1) * E * 2^-159` of the paper's at-rest bound for the hash part.

    This is the hash-chain proposition only: the chain scheme with one oracle per link, all links
    in `V`, and secrets of guessing bound `ε` (`GuessBound`). It is not a theorem about a lock.
    The lock theorems (`PQSB.tags_lock_at_rest_real` and the in-flight ones) are stated for the
    layout of HASH160 commitments (20-byte last links, SHA-256 inner links) and use that layout
    in their disjointness argument; none of them is instantiated at 32-byte commitments here. -/
namespace Introspection.Malleable.HashChain
open OracleComp OracleSpec CommitReveal
open scoped ENNReal

/-- `2 * 2^-(b + 1) = 2^-b`. -/
theorem two_mul_inv_two_pow_succ (b : ℕ) :
    2 * ((2 : ℝ≥0∞) ^ (b + 1))⁻¹ = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  rw [pow_succ, ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inr two_ne_zero),
    mul_comm ((2 : ℝ≥0∞) ^ b)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero
      ENNReal.ofNat_ne_top, one_mul]

section width
variable {X V : Type} {N d t : ℕ} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [SampleableType V] (secrets : ProbComp (Fin N → X))
  (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
  (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)

/-- **Proposition 1 for hash chains at a hash width of `b + 1` bits** (`|V| = 2^(b + 1)`): on
    distinct secrets and distinct chains,
    `Pr[wins ∧ Injective x ∧ ChainDistinct H x] ≤ (Q + 1) * E * (2 * |V|⁻¹ + ε)`, with the
    hash term written over `2^(b + 1)`. -/
theorem advantage_distinct_le_pow (b : ℕ) (hV : Fintype.card V = 2 ^ (b + 1)) (ε : ℝ≥0∞)
    (hε : GuessBound secrets ε)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← game secrets adv}[
        wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
        Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1] ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ (b + 1))⁻¹ + ε) := by
  have h := advantage_distinct_le secrets allowed adm ht ε hε adv Q hQ
  rwa [hV, Nat.cast_pow, Nat.cast_ofNat] at h

end width

section fixed
variable {X : Type} {N d t : ℕ} [Fintype X] [DecidableEq X] (secrets : ProbComp (Fin N → X))
  (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
  (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)

/-- **Proposition 1 for hash chains with 32-byte links** (`V = Fin (2 ^ 256)`): on distinct
    secrets and distinct chains, `Pr[wins ∧ Injective x ∧ ChainDistinct H x] ≤
    (Q + 1) * E * (2 * 2^-256 + ε)` for `E = N (d + 1)` links. -/
theorem advantage_distinct_le_256 (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X (Fin (2 ^ 256)) d) (Fin (2 ^ 256)) (Fin N → Fin (2 ^ 256))
      (Sel N d) (Val X (Fin (2 ^ 256))) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← game secrets adv}[
        wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
        Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1] ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ε) :=
  advantage_distinct_le_pow secrets allowed adm ht 255 (Fintype.card_fin _) ε hε adv Q hQ

/-- **Proposition 1 for hash chains with 20-byte links** (`V = Fin (2 ^ 160)`), the width of the
    paper's at-rest bound: `Pr[wins ∧ Injective x ∧ ChainDistinct H x] ≤
    (Q + 1) * E * (2^-159 + ε)` for `E = N (d + 1)` links. -/
theorem advantage_distinct_le_160 (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X (Fin (2 ^ 160)) d) (Fin (2 ^ 160)) (Fin N → Fin (2 ^ 160))
      (Sel N d) (Val X (Fin (2 ^ 160))) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← game secrets adv}[
        wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
        Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1] ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ε) := by
  have h := advantage_distinct_le_pow secrets allowed adm ht 159 (Fintype.card_fin _) ε hε adv Q
    hQ
  rwa [two_mul_inv_two_pow_succ] at h

end fixed
end Introspection.Malleable.HashChain
