import Introspection.Malleable.Chain.FavBasic

/-! Favilla: the leak game as a mixture over a finite variable, with per-value bounds.

    * `leak_avg_le`: the secrets have the law of a variable `l ← Lam` (finite type) followed
      by secrets `x ← G l` whose leak `lam x` is `f l`. If the game against the secrets `G l`
      and the adversary `fun p => adv (p, f l)` is won with a key in `P` with probability at
      most `c₀ + c₁·ε l`, the leak game is won with a key in `P` with probability at most
      `c₀ + c₁·∑ l, Pr[Lam = l]·ε l`.
    * `not_injective_avg_le`: with `GuessBound (G l) (ε l)`, two secrets coincide with
      probability at most `(E choose 2)·∑ l, Pr[Lam = l]·ε l`.

    Proof plan. `leak_avg_le` as `Kdf.leak_le` (`Chain/KdfLeak.lean`), with
    `prEvent_bind_eq_sum` (`Malleable/Guess.lean`) over `l` in place of
    `CommitReveal.prEvent_bind_le`: the terms with `l ∉ support Lam` vanish
    (`probOutput_eq_zero_of_not_mem_support` or `prEvent_eq_zero`), the others are at most
    `Pr[Lam = l]·(c₀ + c₁·ε l)`; `Finset.sum_add_distrib`, `Finset.mul_sum`, and
    `∑ l, Pr[Lam = l] ≤ 1` (`prEvent_bind_eq_sum` with the event `True`, `prEvent_le_one`).
    `not_injective_avg_le`: `hmix` (`EvalDistEq.prEvent_eq`), `prEvent_bind_eq_sum`,
    `CommitReveal.not_injective_le` for each `l` in the support, `Finset.mul_sum`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

variable {Λ Λ' B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B] [Fintype Λ']
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The point masses of a law on a finite type sum to at most `1`. -/
private theorem sum_prEvent_le_one (Lam : ProbComp Λ') :
    ∑ l, Pr{let l' ← Lam}[l' = l] ≤ 1 := by
  have h := CommitReveal.prEvent_bind_eq_sum Lam fun _ => (pure True : ProbComp Prop)
  simp at h
  exact h.symm.le

/-- Bounds `c₀ + c₁·ε l` on the game for each value `l` of the mixture bound the leak game by
    their average. -/
theorem leak_avg_le (secrets : ProbComp (Fin E → B)) (Lam : ProbComp Λ')
    (G : Λ' → ProbComp (Fin E → B)) (hmix : secrets =ᵈ (Lam >>= G))
    (lam : (Fin E → B) → Λ) (f : Λ' → Λ)
    (hlam : ∀ l ∈ support Lam, ∀ x ∈ support (G l), lam x = f l)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (P : (Fin E → B) × (Fin E → B) → Prop) (c₀ c₁ : ℝ≥0∞) (ε : Λ' → ℝ≥0∞)
    (hc : ∀ l ∈ support Lam,
      Pr{let w ← experiment (Chain.scheme len enc dec (G l) allowed adm ht)
          (fun p => adv (p, f l))}[
        wins (Chain.scheme len enc dec (G l) allowed adm ht) w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤
        c₀ + c₁ * ε l) :
    Pr{let w ← experimentLeak (Chain.scheme len enc dec secrets allowed adm ht)
        (fun k => lam k.1) adv}[
      wins (Chain.scheme len enc dec secrets allowed adm ht) w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤
      c₀ + c₁ * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
  have hk : ∀ (s : ProbComp (Fin E → B)) (H : D → Y),
      (Chain.scheme len enc dec s allowed adm ht).keygen H =
        (do let x ← s; return (x, pkOf len enc dec H x)) := fun _ _ => rfl
  have hpk : ∀ (s : ProbComp (Fin E → B)) (k : (Fin E → B) × (Fin E → B)),
      (Chain.scheme len enc dec s allowed adm ht).pk k = k.2 := fun _ _ => rfl
  have hm : ∀ f : (Fin E → B) → ProbComp Prop,
      prEvent (secrets >>= f) = prEvent (Lam >>= G >>= f) :=
    fun f => by simpa only [id_map] using (hmix.bind_left f).prEvent_eq id
  simp only [experimentLeak, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap, hm, bind_assoc, CommitReveal.prEvent_bind_eq_sum]
  calc _ ≤ ∑ l, Pr{let l' ← Lam}[l' = l] * (c₀ + c₁ * ε l) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : l ∈ support Lam
        · gcongr _ * ?_
          have hcl := hc l hl
          simp only [experiment, hk, hpk, prEvent_norm] at hcl
          refine le_of_eq_of_le ?_ hcl
          rw [prEvent_bind_bind_swap]
          refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
          refine prEvent_bind_congr_of_support _ _ _ fun x hx => ?_
          rw [hlam l hl x hx]
          simp only [Kdf.wins_scheme_secrets len enc dec allowed adm ht secrets (G l)]
        · simp [prEvent_eq_zero_of_not_mem_support Lam hl]
    _ = c₀ * ∑ l, Pr{let l' ← Lam}[l' = l] + c₁ * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ c₀ * 1 + c₁ * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
        gcongr
        exact sum_prEvent_le_one Lam
    _ = _ := by rw [mul_one]

omit [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B] in
/-- Two secrets of a mixture coincide with probability at most `(E choose 2)` times the
    average guessing probability. -/
theorem not_injective_avg_le [Fintype B] (secrets : ProbComp (Fin E → B)) (Lam : ProbComp Λ')
    (G : Λ' → ProbComp (Fin E → B)) (hmix : secrets =ᵈ (Lam >>= G)) (ε : Λ' → ℝ≥0∞)
    (hε : ∀ l ∈ support Lam, CommitReveal.GuessBound (G l) (ε l)) :
    Pr{let x ← secrets}[¬ Function.Injective x] ≤
      ((E.choose 2 : ℕ) : ℝ≥0∞) * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
  have h := hmix.prEvent_eq fun x => ¬ Function.Injective x
  simp only [prEvent_norm] at h
  rw [h, CommitReveal.prEvent_bind_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : l ∈ support Lam
  · rw [mul_left_comm]
    gcongr _ * ?_
    exact CommitReveal.not_injective_le _ _ (hε l hl)
  · simp [prEvent_eq_zero_of_not_mem_support Lam hl]

end Fav

end Introspection.Malleable.Chain
