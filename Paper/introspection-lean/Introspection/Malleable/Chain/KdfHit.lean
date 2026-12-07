import Introspection.Malleable.Chain.KdfBasic
import Introspection.Malleable.Chain.Lemmas

/-! Secrets derived from a seed: a query at a KDF point of the seed.

    * `kdfHit_le`: in `kdfGame`, the adversary queries a KDF point of the seed with
      probability at most `Q·κ`, when the seed takes each value with probability at most
      `κ`.

    Proof plan. In `kdfGame` nothing but the event reads the seed `s`. Move its draw after
    the tree (`prEvent_bind_bind_swap` three times, or `CommitReveal.prEvent_bind_congr'`
    and one swap at each level). Fix `H`, `u` and a tree `a` in the support of the
    adversary (`CommitReveal.prEvent_bind_le`); the list
    `queries (Chain.scheme ...) H (secretsOf derive u, pkOf ...) a Requests.empty` has
    length at most `Q` (`Lemmas.queries_length`). The event is
    `∃ y ∈ list, ∃ i, kdfPt s i = y`; a union bound over the list
    (`Lemmas.prEvent_pt_mem_le`) leaves `Pr{let s ← seed}[∃ i, kdfPt s i = y] ≤ κ` for each
    `y` (`Lemmas.prEvent_pt_le`): two seeds with a KDF point at `y` are equal (`hkdf`), so the
    event is empty or `s = s₀` (`prEvent_mono`, `hκ`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Kdf

variable {S Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Each adversary query is a KDF point of at most one seed: the adversary queries a KDF
    point of the drawn seed with probability at most `Q·κ`. -/
theorem kdfHit_le (hkdf : Function.Injective (Function.uncurry kdfPt)) (κ : ℝ≥0∞)
    (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (lam : (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← kdfGame len enc dec seed derive lam adv}[
      KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * κ := by
  simp only [kdfGame, KdfHit, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun H _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun u _ => ?_
  rw [prEvent_bind_map_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
  refine (Lemmas.prEvent_pt_mem_le seed kdfPt hkdf κ hκ _).trans ?_
  gcongr
  exact_mod_cast Lemmas.queries_length _ _ _ _ _ _ (hQ _ a ha)

end Kdf

end Introspection.Malleable.Chain
