import Introspection.Malleable.Chain.KdfBasic

/-! Secrets with a leak: the leak game is a mixture of games without a leak.

    * `leak_le`: if the secrets have the law of a leak value `l ← Lam` followed by secrets
      `x ← G l` whose leak `lam x` is `l`, a bound `c` on the probability of a win with a
      key in `P` against the secrets `G l` and the adversary `fun p => adv (p, l)`, for
      every `l`, bounds it in the leak game.

    Proof plan. Unfold `experimentLeak` and the key generation of `Chain.scheme`
    (`prEvent_norm`, `bind_assoc`). Replace the draw of the secrets by `Lam >>= G`
    (`hmix`: `EvalDistEq.bind_left`, then `EvalDistEq.prEvent_eq`, or
    `prEvent_def` with `EvalDistEq.evalDist_eq`). Draw `l` before the oracle
    (`prEvent_bind_bind_swap`) and bound each `l` in the support
    (`CommitReveal.prEvent_bind_le`). For fixed `l`, the leak `lam x` is `l` on the
    support of `G l` (`hlam`, `prEvent_bind_congr_of_support`), so the adversary's input
    is `(pkOf H x, l)`, and the game is `experiment (Chain.scheme ... (G l) ...)` against
    `fun p => adv (p, l)`; the win events agree (`wins_scheme_secrets`). Conclude with
    `hc`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Kdf

variable {Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- A bound on the game for each leak value bounds the leak game. -/
theorem leak_le (secrets : ProbComp (Fin E → B)) (Lam : ProbComp Λ)
    (G : Λ → ProbComp (Fin E → B)) (hmix : secrets =ᵈ (Lam >>= G))
    (lam : (Fin E → B) → Λ) (hlam : ∀ l ∈ support Lam, ∀ x ∈ support (G l), lam x = l)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (P : (Fin E → B) × (Fin E → B) → Prop) (c : ℝ≥0∞)
    (hc : ∀ l ∈ support Lam,
      Pr{let w ← experiment (Chain.scheme len enc dec (G l) allowed adm ht)
          (fun p => adv (p, l))}[
        wins (Chain.scheme len enc dec (G l) allowed adm ht) w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤ c) :
    Pr{let w ← experimentLeak (Chain.scheme len enc dec secrets allowed adm ht)
        (fun k => lam k.1) adv}[
      wins (Chain.scheme len enc dec secrets allowed adm ht) w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤ c := by
  have hk : ∀ (s : ProbComp (Fin E → B)) (H : D → Y),
      (Chain.scheme len enc dec s allowed adm ht).keygen H =
        (do let x ← s; return (x, pkOf len enc dec H x)) := fun _ _ => rfl
  have hpk : ∀ (s : ProbComp (Fin E → B)) (k : (Fin E → B) × (Fin E → B)),
      (Chain.scheme len enc dec s allowed adm ht).pk k = k.2 := fun _ _ => rfl
  have hm : ∀ f : (Fin E → B) → ProbComp Prop,
      prEvent (secrets >>= f) = prEvent (Lam >>= G >>= f) :=
    fun f => by simpa only [id_map] using (hmix.bind_left f).prEvent_eq id
  simp only [experimentLeak, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap, hm, bind_assoc]
  refine CommitReveal.prEvent_bind_le _ _ fun l hl => ?_
  have hcl := hc l hl
  simp only [experiment, hk, hpk, prEvent_norm] at hcl
  refine le_of_eq_of_le ?_ hcl
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun x hx => ?_
  rw [hlam l hl x hx]
  simp only [wins_scheme_secrets len enc dec allowed adm ht secrets (G l)]

end Kdf

end Introspection.Malleable.Chain
