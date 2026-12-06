import Introspection.Malleable.Chain.KdfBasic

/-! Uniform answers split into a leaked part and an independent uniform remainder.

    * `uSecrets_eq_split`: when `derive i y` is `join i a r` for the parts `(a, r) = σ y`
      of an equivalence `σ : Y ≃ A × R`, the secrets `uSecrets derive` have the law of a
      uniform leak `l ← $ᵗ (Fin E → A)` followed by `splitSecrets join l`.

    PQSB with a phone that holds the top `b₀` bits of each 256-bit scalar: `Y` is the
    256-bit strings, `A` the top `b₀` bits, `R` the other `256 - b₀`, and `join` puts them
    back together; `splitSecrets join l` then has guessing probability `2^-(256 - b₀)`
    given the other secrets (`CommitReveal.uniformSecrets_guessBound`).

    Proof. Both sides are a uniform draw followed by `pure`: the left one draws
    `u : Fin E → Y`, the right one a pair `(l, r)` (`SampleableType.uniformSample_prod_eq_bind`).
    `σ` applied entrywise is an equivalence `(Fin E → Y) ≃ (Fin E → A) × (Fin E → R)`, and a
    bijection between uniform draws keeps the law (`evalDist_bind_bijective_uniform_cross`,
    through `evalDistEq_iff_evalDist_eq`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Kdf

variable {A R B Y : Type} {E : ℕ} [Fintype Y] [SampleableType Y] [Fintype A]
  [SampleableType A] [Fintype R] [SampleableType R]

/-- Uniform answers split into a leaked part and a uniform remainder are a mixture of
    `splitSecrets` over a uniform leak. -/
theorem uSecrets_eq_split (σ : Y ≃ A × R) (join : Fin E → A → R → B)
    (derive : Fin E → Y → B) (hder : ∀ i y, derive i y = join i (σ y).1 (σ y).2) :
    uSecrets derive =ᵈ ($ᵗ (Fin E → A) >>= splitSecrets join) := by
  let e : (Fin E → Y) ≃ (Fin E → A) × (Fin E → R) :=
    (Equiv.piCongrRight fun _ => σ).trans
      (Equiv.arrowProdEquivProdArrow (Fin E) (fun _ => A) fun _ => R)
  let g : (Fin E → A) × (Fin E → R) → Fin E → B := fun p i => join i (p.1 i) (p.2 i)
  have hl : uSecrets derive = ($ᵗ (Fin E → Y) >>= fun u => pure (g (e u))) := by
    rw [uSecrets, map_eq_bind_pure_comp]
    congr 1
    funext u
    exact congrArg pure (funext fun i => hder i (u i))
  have hr : ($ᵗ (Fin E → A) >>= splitSecrets join) =
      ($ᵗ ((Fin E → A) × (Fin E → R)) >>= fun p => pure (g p)) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext l
    rw [splitSecrets, CommitReveal.uniformSecrets, map_eq_bind_pure_comp]
    rfl
  rw [hl, hr, evalDistEq_iff_evalDist_eq]
  let : MeasurableSpace (Fin E → B) := ⊤
  let : MeasurableSpace (Fin E → Y) := ⊤
  let : MeasurableSpace ((Fin E → A) × (Fin E → R)) := ⊤
  exact evalDist_bind_bijective_uniform_cross ($ᵗ (Fin E → Y)) ($ᵗ ((Fin E → A) × (Fin E → R)))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample e e.bijective
    fun p => (pure (g p) : ProbComp (Fin E → B))

end Kdf

end Introspection.Malleable.Chain
