import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: the selection and the sum over selections.

    * `accepts_sel`: if no entry is exhausted, `sel` refuses the candidates before
      the ones it keeps and keeps candidates that are not refused.
    * `sum_prod_pow_le`: `∑ J, ∏ i, ρ i ^ J i ≤ (∏ i, (1 - ρ i))⁻¹`, the sum over
      all selections `J : Fin E → Fin (T + 1)`.

    Proof of `accepts_sel`. Unfold `sel` once (its equation lemma): the list `prev`
    of the earlier kept commitments has `c ∈ prev ↔ ∃ i' < i, c = com i' (sel com i')`
    (`List.mem_filterMap`), so the predicate of `find?` is `¬ Rej`. An entry that is
    not exhausted has a candidate that is not refused, so `find?` returns some `j`;
    `List.find?_eq_some_iff_getElem` gives `¬ Rej` at `j` and `Rej` at every earlier
    candidate (`find_finRange`: the `k`-th element of `List.finRange` is `k`).

    Proof of `sum_prod_pow_le`. `Finset.prod_univ_sum` turns the sum of products
    into `∏ i, ∑ j : Fin (T + 1), ρ i ^ j`. Each factor is at most
    `∑' n, ρ i ^ n = (1 - ρ i)⁻¹` (`ENNReal.sum_le_tsum`, `ENNReal.tsum_geometric`),
    and the product of the inverses is the inverse of the product
    (`ENNReal.prod_inv_distrib`, the factors `1 - ρ i ≤ 1` are finite). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {B : Type} {E T : ℕ}

/-- The first `j` with `p j` in `List.finRange n`, when there is one: no earlier `j'`
    has `p j'`. -/
theorem find_finRange {n : ℕ} (p : Fin n → Bool) {j : Fin n} (hj : p j = true) :
    ∃ j0, (List.finRange n).find? p = some j0 ∧ p j0 = true ∧ ∀ j' < j0, p j' = false := by
  cases hf : (List.finRange n).find? p with
  | none => exact absurd hj (by simpa using List.find?_eq_none.mp hf j (List.mem_finRange j))
  | some j0 =>
    obtain ⟨hp, k, hk, rfl, hlt⟩ := List.find?_eq_some_iff_getElem.mp hf
    refine ⟨_, rfl, hp, fun j' hj' => ?_⟩
    have hj'k : j'.val < k := by simpa [Fin.lt_def] using hj'
    simpa using hlt j'.val hj'k

/-- `sel` keeps the first candidate whose commitment is neither in `Dset` nor kept
    for an earlier entry, or the last one. -/
theorem sel_eq [DecidableEq B] (Dset : Finset B) (com : Fin E → Fin (T + 1) → B) (i : Fin E) :
    sel Dset com i = ((List.finRange (T + 1)).find? fun j =>
      !decide (com i j ∈ Dset) && !decide (∃ i' < i, com i j = com i' (sel Dset com i'))).getD
        (Fin.last T) := by
  rw [sel]
  congr 2
  funext j
  simp [eq_comm]

/-- If no entry is exhausted, the selection is a run of the builder. -/
theorem accepts_sel [DecidableEq B] (Dset : Finset B) (com : Fin E → Fin (T + 1) → B)
    (h : ¬ Exhausted Dset com) : Accepts Dset com (sel Dset com) := by
  have key : ∀ i, (∀ j, j < sel Dset com i → Rej Dset com (sel Dset com) i j) ∧
      ¬ Rej Dset com (sel Dset com) i (sel Dset com i) := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, ¬ Rej Dset com (sel Dset com) i j := by
      by_contra hc
      push Not at hc
      exact h ⟨i, hc⟩
    obtain ⟨j0, hf, hp, hlt⟩ := find_finRange (fun j =>
      !decide (com i j ∈ Dset) && !decide (∃ i' < i, com i j = com i' (sel Dset com i')))
      (by simpa [Rej, not_or] using hj)
    have hs : sel Dset com i = j0 := by rw [sel_eq, hf, Option.getD_some]
    rw [hs]
    exact ⟨fun j' hj' => or_iff_not_imp_left.mpr (by simpa using hlt j' hj'),
      by simpa [Rej] using hp⟩
  exact ⟨fun i j hj => (key i).1 j hj, fun i => (key i).2⟩

/-- The reweighting factors summed over all selections. -/
theorem sum_prod_pow_le (ρ : Fin E → ℝ≥0∞) :
    ∑ J : Fin E → Fin (T + 1), ∏ i, ρ i ^ (J i : ℕ) ≤ (∏ i, (1 - ρ i))⁻¹ := by
  rw [← Fintype.prod_sum (fun i (j : Fin (T + 1)) => ρ i ^ (j : ℕ)),
    ENNReal.prod_inv_distrib fun i _ j _ _ =>
      Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [← ENNReal.tsum_geometric, Fin.sum_univ_eq_sum_range (fun n => ρ i ^ n)]
  exact sum_le_tsum _

end Redraw

end Introspection.Malleable.Chain
