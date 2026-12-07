import Introspection.Malleable.Chain.DeriveBasic
import Introspection.Malleable.Chain.Lemmas

/-! Seed derivation: a query at a point of the seed, for keys of any type (the proof of
    `Fav.hit_le`, `Legacy/FavillaFirst/Step.lean`).

    * `hit_le`: in `swapGame`, the adversary queries a point `pt s j` of the seed with
      probability at most `Q·κ`, when the seed takes each value with probability at most `κ`.
      Instances: `Kdf.kdfHit_le` (`Chain/KdfDerive.lean`) and the three steps of the Favilla KEY
      (`PQSB/FavillaKey.lean`).

    Proof. Nothing but the event reads the seed: draw it last, fix the oracle, the values and a
    tree of the adversary; the run queries at most `Q` points (`Lemmas.queries_length`), and
    each point is a point of at most one seed (`Lemmas.prEvent_pt_mem_le`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive
open Fav

variable {S J Kt Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [Fintype J] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B)) (seed : ProbComp S) (pt : S → J → D)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The adversary queries a point of the seed with probability at most `Q·κ`. -/
theorem hit_le (hpt : Function.Injective (Function.uncurry pt)) (κ : ℝ≥0∞)
    (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (K : (J → Y) → (D → Y) → Kt)
    (core : Kt → (Fin E → B) × (Fin E → B)) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← swapGame seed K core leak adv}[
      SwapHit len enc dec secrets allowed adm ht core pt K w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * κ := by
  simp only [swapGame, SwapHit, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun H _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun u _ => ?_
  rw [prEvent_bind_map_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
  refine (Lemmas.prEvent_pt_mem_le seed pt hpt κ hκ _).trans ?_
  gcongr
  exact_mod_cast Lemmas.queries_length _ _ _ _ _ _ (hQ _ a ha)

end Derive

end Introspection.Malleable.Chain
