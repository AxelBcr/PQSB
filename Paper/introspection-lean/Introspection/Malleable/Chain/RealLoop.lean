import Introspection.Malleable.Chain.RealBasic

/-! The real builders: loops with fuel.

    * `untilOk_mono`: a win after `untilOk` with fuel `n` has at most the probability of a
      win after `untilOk` with fuel `n + 1`.
    * `untilOk_retry`: a win after `untilOk` with fuel `n` is a win with an accepted key
      after `retry n`, which keeps the last draw even if it is refused.
    * `untilOk_uniform`: `untilOk` of the uniform draws `g r` returns the first accepted
      entry `firstOk` of a uniform row of `n + 1` seeds drawn up front.

    Proofs. Induction on the fuel: both programs draw first and agree when the draw is
    accepted. For `untilOk_uniform`, a uniform row of `n + 2` seeds is a uniform seed
    followed by a uniform row of `n + 1` (`uniform_fin_succ`: `Program.resample_fin` at `0`,
    then `Redraw.prEvent_uniform_comp` through `Fin.succ`), and `firstOk` tries the head
    first (`firstOk_cons`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Unbounded

variable {α : Type}

theorem untilOk_zero (draw : ProbComp α) (ok : α → Bool) :
    untilOk draw ok 0 = draw >>= fun x => pure (if ok x then some x else none) := rfl

theorem untilOk_succ (draw : ProbComp α) (ok : α → Bool) (n : ℕ) :
    untilOk draw ok (n + 1) =
      draw >>= fun x => if ok x then pure (some x) else untilOk draw ok n := rfl

/-- More fuel, more wins. -/
theorem untilOk_mono (draw : ProbComp α) (ok : α → Bool) (G : α → ProbComp Prop) :
    ∀ n : ℕ, prEvent (untilOk draw ok n >>= fun o => o.elim (pure False) G) ≤
      prEvent (untilOk draw ok (n + 1) >>= fun o => o.elim (pure False) G)
  | 0 => by
    rw [untilOk_zero, untilOk_succ, untilOk_zero, bind_assoc, bind_assoc]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
    cases ok x <;> simp
  | n + 1 => by
    rw [untilOk_succ draw ok (n + 1), untilOk_succ draw ok n, bind_assoc, bind_assoc]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
    cases ok x
    · simpa [untilOk_succ] using untilOk_mono draw ok G n
    · simp

/-- A win after `untilOk` is a win with an accepted key after `retry`. -/
theorem untilOk_retry (draw : ProbComp α) (ok : α → Bool) (G : α → ProbComp Prop) :
    ∀ n : ℕ, prEvent (untilOk draw ok n >>= fun o => o.elim (pure False) G) =
      prEvent (retry n draw ok >>= fun x => if ok x then G x else pure False)
  | 0 => by
    rw [untilOk_zero, bind_assoc]
    simp only [retry]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
    cases ok x <;> simp
  | n + 1 => by
    rw [untilOk_succ, bind_assoc]
    simp only [retry, bind_assoc]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
    cases h : ok x
    · simpa using untilOk_retry draw ok G n
    · simp [h]

/-- `firstOk` tries the head first. -/
theorem firstOk_cons {n : ℕ} (ok : α → Bool) (x : α) (xs : Fin n → α) :
    firstOk ok (Fin.cons x xs : Fin (n + 1) → α) = if ok x then some x else firstOk ok xs := by
  unfold firstOk
  rw [List.finRange_succ, List.find?_cons]
  cases h : ok x
  · simp [h, List.find?_map, Function.comp_def, Option.map_map]
  · simp [h]

@[simp] theorem firstOk_zero (ok : α → Bool) (xs : Fin 0 → α) : firstOk ok xs = none := by
  simp [firstOk]

/-- A uniform row of `n + 1` seeds is a uniform seed, then a uniform row of `n` seeds. -/
theorem uniform_fin_succ {R : Type} [SampleableType R] (n : ℕ)
    (F : (Fin (n + 1) → R) → ProbComp Prop) :
    prEvent ($ᵗ (Fin (n + 1) → R) >>= F) =
      prEvent ($ᵗ R >>= fun r => $ᵗ (Fin n → R) >>= fun rs => F (Fin.cons r rs)) := by
  rw [Program.resample_fin 0 F]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun u => ?_
  have h : ∀ g : Fin (n + 1) → R,
      Function.update g 0 u = (Fin.cons u (g ∘ Fin.succ) : Fin (n + 1) → R) := fun g => by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp
  simp only [h]
  exact Redraw.prEvent_uniform_comp (Fin.succ_injective n) fun rs => F (Fin.cons u rs)

/-- `untilOk` of uniform draws is the first accepted entry of a uniform row drawn up front. -/
theorem untilOk_uniform {R : Type} [SampleableType R] (g : R → α) (ok : α → Bool) :
    ∀ (n : ℕ) (K : Option α → ProbComp Prop),
      prEvent (untilOk (g <$> ($ᵗ R)) ok n >>= K) =
        prEvent ($ᵗ (Fin (n + 1) → R) >>= fun rs => K (firstOk ok fun j => g (rs j)))
  | 0, K => by
    rw [uniform_fin_succ 0, untilOk_zero, bind_assoc, bind_map_left]
    simp only [pure_bind]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
    have hf : ∀ rs : Fin 0 → R, firstOk ok (fun j => g ((Fin.cons r rs : Fin 1 → R) j)) =
        if ok (g r) then some (g r) else none := fun rs => by
      have := firstOk_cons ok (g r) (fun j => g (rs j))
      simp only [firstOk_zero] at this
      rw [← this]
      congr 1
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
    simp only [hf]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | n + 1, K => by
    rw [uniform_fin_succ (n + 1), untilOk_succ, bind_assoc, bind_map_left]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
    have hf : ∀ rs : Fin (n + 1) → R,
        firstOk ok (fun j => g ((Fin.cons r rs : Fin (n + 2) → R) j)) =
          if ok (g r) then some (g r) else firstOk ok fun j => g (rs j) := fun rs => by
      rw [← firstOk_cons]
      congr 1
      funext j
      cases j using Fin.cases <;> rfl
    simp only [hf]
    cases h : ok (g r)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact untilOk_uniform g ok n K
    · simp only [↓reduceIte, pure_bind]
      exact (OracleComp.prEvent_bind_const _ _).symm

end Unbounded

end Introspection.Malleable.Chain
