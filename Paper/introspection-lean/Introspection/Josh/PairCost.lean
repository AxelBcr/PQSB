import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The cost of a pair search, the algebra of answer 6 of the reply to issue 7.

    A searcher that may choose among `N` passing answers pays about `N / θ` tries for them on the
    owner's side (`1 / θ` honest tries per passing answer) and about `1 / (N * α)` tries on the
    other side (the success of one try is at most `N * α`, `ForgerBound.union`). The sum is
    `N / θ + 1 / (N * α)`.

    * `pair_cost_sub`: the exact gap of that sum to `2 / √(θ α)`, a square over `N θ`.
    * `pair_cost_ge`: the sum is at least `2 / √(θ α)` (AM-GM) for every `N > 0`.
    * `pair_cost_at_opt`: equality at `N = √(θ / α)`.
    * `pair_cost_isLeast`: so `2 / √(θ α)` is the least value of the sum over `N > 0`.
    * `pair_cost_cap`: a cap on `N` below that optimum costs strictly more than the optimum, and
      the best search under the cap uses all of it.

    The statements are about real numbers `θ`, `α`, `N`. That the search costs
    `N / θ + 1 / (N α)` is the draft's reading of the game, not proved here: `ForgerBound.union`
    proves the per-try bound `N α`, this file the algebra. -/
namespace Introspection.Josh

/-- With `θ = q² α`, the gap of the cost to `2 / (q α)` is a square. -/
private theorem pair_cost_sub_aux {q α N : ℝ} (hq : 0 < q) (hα : 0 < α) (hN : 0 < N) :
    N / (q ^ 2 * α) + 1 / (N * α) - 2 / (q * α) = (N - q) ^ 2 / (N * (q ^ 2 * α)) := by
  field_simp
  ring

/-- With `θ = q² α`, the cost at `M` is below the cost at `N` when `N ≤ M` and `N M < q²`. -/
private theorem pair_cost_anti_aux {q α N M : ℝ} (hq : 0 < q) (hα : 0 < α) (hN : 0 < N)
    (hNM : N ≤ M) (hM : 0 < M) (hprod : N * M < q ^ 2) :
    M / (q ^ 2 * α) + 1 / (M * α) ≤ N / (q ^ 2 * α) + 1 / (N * α) := by
  have h : N / (q ^ 2 * α) + 1 / (N * α) - (M / (q ^ 2 * α) + 1 / (M * α)) =
      (M - N) * (q ^ 2 - N * M) / (q ^ 2 * N * M * α) := by
    field_simp
    ring
  have h0 : 0 ≤ (M - N) * (q ^ 2 - N * M) / (q ^ 2 * N * M * α) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hNM) (sub_nonneg.mpr hprod.le))
      (by positivity)
  linarith

/-- The facts that `θ = q² α` and `√(θ α) = q α` for `q = √(θ / α)`. -/
private theorem sqrt_facts {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    0 < Real.sqrt (θ / α) ∧ θ = Real.sqrt (θ / α) ^ 2 * α ∧
      Real.sqrt (θ * α) = Real.sqrt (θ / α) * α := by
  have hq : 0 < Real.sqrt (θ / α) := Real.sqrt_pos.mpr (div_pos hθ hα)
  have hq2 : Real.sqrt (θ / α) ^ 2 = θ / α := Real.sq_sqrt (div_pos hθ hα).le
  have hθq : θ = Real.sqrt (θ / α) ^ 2 * α := by
    rw [hq2]
    field_simp
  refine ⟨hq, hθq, ?_⟩
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hq hα)]
  calc Real.sqrt (θ / α) * α * (Real.sqrt (θ / α) * α)
      = Real.sqrt (θ / α) ^ 2 * α * α := by ring
    _ = θ * α := by rw [← hθq]

/-- The gap of `N / θ + 1 / (N α)` to `2 / √(θ α)` is `(N - √(θ / α))² / (N θ)`. -/
theorem pair_cost_sub {θ α N : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hN : 0 < N) :
    N / θ + 1 / (N * α) - 2 / Real.sqrt (θ * α) =
      (N - Real.sqrt (θ / α)) ^ 2 / (N * θ) := by
  obtain ⟨hq, hθq, hs⟩ := sqrt_facts hθ hα
  have h := pair_cost_sub_aux hq hα hN
  rw [← hθq, ← hs] at h
  exact h

/-- **The pair search costs at least `2 / √(θ α)`**: for `θ`, `α`, `N` positive,
    `2 / √(θ α) ≤ N / θ + 1 / (N α)`. -/
theorem pair_cost_ge {θ α N : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hN : 0 < N) :
    2 / Real.sqrt (θ * α) ≤ N / θ + 1 / (N * α) := by
  have h := pair_cost_sub hθ hα hN
  have h0 : 0 ≤ (N - Real.sqrt (θ / α)) ^ 2 / (N * θ) := by positivity
  linarith

/-- Equality at `N = √(θ / α)`: the search at the best number of answers costs exactly
    `2 / √(θ α)`. -/
theorem pair_cost_at_opt {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    Real.sqrt (θ / α) / θ + 1 / (Real.sqrt (θ / α) * α) = 2 / Real.sqrt (θ * α) := by
  have hq : 0 < Real.sqrt (θ / α) := Real.sqrt_pos.mpr (div_pos hθ hα)
  have h := pair_cost_sub hθ hα hq
  rw [sub_self, sq, zero_mul, zero_div] at h
  linarith

/-- `2 / √(θ α)` is the least value of `N / θ + 1 / (N α)` over `N > 0`: the pair search costs,
    at best, `2 / √(θ α)`. -/
theorem pair_cost_isLeast {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    IsLeast ((fun N : ℝ => N / θ + 1 / (N * α)) '' Set.Ioi 0) (2 / Real.sqrt (θ * α)) :=
  ⟨⟨Real.sqrt (θ / α), Real.sqrt_pos.mpr (div_pos hθ hα), pair_cost_at_opt hθ hα⟩,
    by
      rintro _ ⟨N, hN, rfl⟩
      exact pair_cost_ge hθ hα hN⟩

/-- Away from `N = √(θ / α)` the cost is strictly above the minimum. -/
theorem pair_cost_gt {θ α N : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hN : 0 < N)
    (hne : N ≠ Real.sqrt (θ / α)) : 2 / Real.sqrt (θ * α) < N / θ + 1 / (N * α) := by
  have h := pair_cost_sub hθ hα hN
  have h0 : 0 < (N - Real.sqrt (θ / α)) ^ 2 / (N * θ) :=
    div_pos (by positivity [sub_ne_zero.mpr hne]) (mul_pos hN hθ)
  linarith

/-- **A cap on `N` helps.** With at most `Ncap < √(θ / α)` answers to choose among, a search
    with `N ≤ Ncap` answers costs at least the search with `Ncap` answers, and that costs
    strictly more than the best, `2 / √(θ α)`. -/
theorem pair_cost_cap {θ α N Ncap : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hN : 0 < N) (hNc : N ≤ Ncap)
    (hc : Ncap < Real.sqrt (θ / α)) :
    2 / Real.sqrt (θ * α) < Ncap / θ + 1 / (Ncap * α) ∧
      Ncap / θ + 1 / (Ncap * α) ≤ N / θ + 1 / (N * α) := by
  have hM : 0 < Ncap := lt_of_lt_of_le hN hNc
  refine ⟨pair_cost_gt hθ hα hM hc.ne, ?_⟩
  obtain ⟨hq, hθq, -⟩ := sqrt_facts hθ hα
  have hprod : N * Ncap < Real.sqrt (θ / α) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hNc hM.le]
  have h := pair_cost_anti_aux hq hα hN hNc hM hprod
  rwa [← hθq] at h

end Introspection.Josh
