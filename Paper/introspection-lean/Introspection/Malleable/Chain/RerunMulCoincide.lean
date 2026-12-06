import Introspection.Malleable.Chain.RerunMulBasic

/-! A whole key built again: coinciding chain values of the rounds.

    * `allSecrets_not_injective_le`: two different entries of the key of all rounds
      have the same secret with probability at most `(E·(T+1))²·ε`.
    * `rounds_not_dlb_le`: in the ideal game of all rounds, whatever the adversary's
      input, two chain values below the commitments coincide with probability at
      most `(E·(T+1))²·ε + ((T+1)·E'')·((T+1)·E')/M`, `E' = ∑ e, len e`,
      `E'' = ∑ e, (len e - 1)`, `M = |Y|`.

    Proof of `allSecrets_not_injective_le`. Union bound over the ordered pairs
    `(k, k')`, `k ≠ k'`, as in `Redraw.bigSecrets_not_injective_le`. Write
    `k = idx i j`, `k' = idx i' j'` (`exists_idx`); `allSecrets` is
    `flat <$> rounds secrets (T + 1)` and `flat xs (idx i j) = xs j i`.
    * `j = j'`, `i ≠ i'`: `rounds_apply` reduces the event to
      `Pr{let x ← secrets}[x i = x i'] ≤ ε` (`CommitReveal.collision_le`).
    * `j ≠ j'`: draw round `j` again (`rounds_resample`), swap the fresh round `u`
      after `xs` (`prEvent_bind_bind_swap`); for fixed `xs` the event is
      `u i = xs j' i'`, at most `ε` by `guess_le`.

    Proof of `rounds_not_dlb_le`. `allGame_le_marginal`, then `not_distinctLow_le
    (lenB len) (decB dec) (allSecrets secrets)` with `fun k => hL (ent k)` and `hinj`
    through `ent`, then `Redraw.sum_lenB` for both sums, exactly as
    `Redraw.not_dlb_le`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul
open Redraw

variable {B D Y : Type} {E T t L : ℕ}
  [Fintype B] [Fintype D] [Fintype Y] [SampleableType Y]
  (len : Fin E → ℕ) (dec : Fin E → ℕ → Y → B) (secrets : ProbComp (Fin E → B))

/-- Two different entries of the key of all rounds have the same secret with probability
    at most `ε`. -/
theorem allSecrets_eq_le (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    {k k' : Fin (E * (T + 1))} (hne : k ≠ k') :
    Pr{let x ← allSecrets (T := T) secrets}[x k = x k'] ≤ ε := by
  obtain ⟨i, j, rfl⟩ := exists_idx k
  obtain ⟨i', j', rfl⟩ := exists_idx k'
  have h : Pr{let x ← allSecrets (T := T) secrets}[x (idx i j) = x (idx i' j')] =
      prEvent (rounds secrets (T + 1) >>= fun xs => pure (xs j i = xs j' i')) := by
    simp only [allSecrets, prEvent_norm, Functor.map_map, flat_idx]
  rw [h]
  by_cases hj : j = j'
  · subst hj
    have hi : i ≠ i' := fun h => hne (h ▸ rfl)
    rw [rounds_apply secrets j fun x => pure (x i = x i')]
    simpa only [prEvent_norm] using CommitReveal.collision_le secrets ε hε i i' hi
  · rw [rounds_resample secrets (T + 1) j]
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hj)]
    rw [prEvent_bind_bind_swap]
    refine CommitReveal.prEvent_bind_le _ _ fun xs _ => ?_
    simpa only [prEvent_norm] using guess_le hε i (xs j' i')

/-- Some two different entries of the key of all rounds have the same secret with
    probability at most `(E·(T+1))²·ε`. -/
theorem allSecrets_not_injective_le (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε) :
    Pr{let x ← allSecrets (T := T) secrets}[¬ Function.Injective x] ≤
      (((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * ε := by
  classical
  refine (prEvent_mono _ _ (fun x => ∃ p ∈ (Finset.univ : Finset (Fin (E * (T + 1)) ×
    Fin (E * (T + 1)))), p.1 ≠ p.2 ∧ x p.1 = x p.2) fun x hx => ?_).trans ?_
  · simp only [Function.Injective, not_forall] at hx
    obtain ⟨k, k', h, hne⟩ := hx
    exact ⟨(k, k'), Finset.mem_univ _, hne, h⟩
  refine (prEvent_exists_finset_le_card_mul (ε := ε) _ _
    (fun (p : Fin (E * (T + 1)) × Fin (E * (T + 1))) (x : Fin (E * (T + 1)) → B) =>
      p.1 ≠ p.2 ∧ x p.1 = x p.2) fun p _ => ?_).trans (le_of_eq ?_)
  · by_cases hp : p.1 = p.2
    · simp [hp]
    · exact (prEvent_mono _ _ _ fun x hx => hx.2).trans (allSecrets_eq_le secrets ε hε hp)
  · simp [sq]

/-- The chain values of all rounds below the commitments are distinct except with
    probability `(E·(T+1))²·ε + ((T+1)·E'')·((T+1)·E')/M`. -/
theorem rounds_not_dlb_le (hL : ∀ e, len e ≤ L)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Fin E → B) :
    Pr{let w ← allGame (T := T) secrets adv inp}[¬ DLB len dec w.1 w.2.1] ≤
      (((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * ε +
        ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
          Fintype.card Y := by
  classical
  have h1 : ∑ k : Fin (E * (T + 1)), (lenB len k - 1) = (T + 1) * ∑ e, (len e - 1) :=
    sum_lenB len (· - 1)
  have h2 : ∑ k : Fin (E * (T + 1)), lenB len k = (T + 1) * ∑ e, len e := sum_lenB len id
  refine (allGame_le_marginal secrets adv inp fun x ℓ => ¬ DLB len dec x ℓ).trans
    ((not_distinctLow_le (lenB len) (decB dec) (allSecrets secrets)
      (fun k => hL (ent k)) fun k j h => hinj (ent k) j h).trans ?_)
  rw [h1, h2]
  exact add_le_add (allSecrets_not_injective_le secrets ε hε)
    (by simp only [Nat.cast_mul, le_refl])

end RerunMul

end Introspection.Malleable.Chain
