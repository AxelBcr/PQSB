import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: coinciding chain values of the candidates.

    * `not_dlb_le`: in the ideal game of all candidates, whatever the adversary's
      input, two chain values below the commitments coincide with probability at
      most `(E·(T+1))²·c0 + ((T+1)·E'')·((T+1)·E')/M`, `E' = ∑ e, len e`,
      `E'' = ∑ e, (len e - 1)`, `M = |Y|`.

    Proof. The event reads only the candidates and the links: bound it by its
    probability over `x ← bigSecrets aux f` and `ℓ` (as `ideal_le_marginal`).
    `not_distinctLow_le` for the key of all candidates (`lenB len`, `decB dec`,
    `∀ k, lenB len k ≤ L` from `hL`, `hinj` through `ent`) gives
    `Pr[¬ Function.Injective x] + (∑ k, (lenB len k - 1))·(∑ k, lenB len k)/M`, and
    `∑ k, lenB len k = (T + 1)·∑ e, len e` (`finProdFinEquiv`,
    `Fintype.sum_prod_type`), the same for `len e - 1`. Two different candidates
    `k ≠ k'` have independent seeds: fix the auxiliary choices and every seed but
    `r k` (`Program.resample_fin`); then `f a (ent k) (r k) = x k'` has probability
    at most `c0` (`hguess`). The union bound over the at most `(E·(T+1))²` ordered
    pairs bounds `Pr[¬ Function.Injective x]`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [Fintype Y] [SampleableType Y] [SampleableType R]
  (len : Fin E → ℕ) (dec : Fin E → ℕ → Y → B) (aux : ProbComp A) (f : A → Fin E → R → B)

/-- A sum over the candidates of a function of their chain lengths is `T + 1` times the
    sum over the entries. -/
theorem sum_lenB (g : ℕ → ℕ) :
    ∑ k : Fin (E * (T + 1)), g (lenB len k) = (T + 1) * ∑ e, g (len e) := by
  rw [← Fintype.sum_equiv finProdFinEquiv (fun p => g (len p.1)) _ fun p => by simp [lenB, ent],
    Fintype.sum_prod_type]
  simp [Finset.mul_sum]

/-- Two different candidates coincide with probability at most `c0`. -/
theorem bigSecrets_eq_le (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    {k k' : Fin (E * (T + 1))} (hne : k ≠ k') :
    Pr{let x ← bigSecrets aux f}[x k = x k'] ≤ c0 := by
  simp only [bigSecrets, prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun a _ => ?_
  rw [← bind_pure_comp, Program.resample_fin k]
  simp only [Function.update_self, Function.update_of_ne hne.symm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun r _ => ?_
  simpa only [prEvent_norm] using hguess a (ent k) (f a (ent k') (r k'))

/-- Some two different candidates coincide with probability at most `(E·(T+1))²·c0`. -/
theorem bigSecrets_not_injective_le (c0 : ℝ≥0∞)
    (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0) :
    Pr{let x ← bigSecrets (T := T) aux f}[¬ Function.Injective x] ≤
      (((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 := by
  classical
  refine (prEvent_mono _ _ (fun x => ∃ p ∈ (Finset.univ : Finset (Fin (E * (T + 1)) ×
    Fin (E * (T + 1)))), p.1 ≠ p.2 ∧ x p.1 = x p.2) fun x hx => ?_).trans ?_
  · simp only [Function.Injective, not_forall] at hx
    obtain ⟨k, k', h, hne⟩ := hx
    exact ⟨(k, k'), Finset.mem_univ _, hne, h⟩
  refine (prEvent_exists_finset_le_card_mul (ε := c0) _ _
    (fun (p : Fin (E * (T + 1)) × Fin (E * (T + 1))) (x : Fin (E * (T + 1)) → B) =>
      p.1 ≠ p.2 ∧ x p.1 = x p.2) fun p _ => ?_).trans (le_of_eq ?_)
  · by_cases hp : p.1 = p.2
    · simp [hp]
    · exact (prEvent_mono _ _ _ fun x hx => hx.2).trans (bigSecrets_eq_le aux f c0 hguess hp)
  · simp [sq]

/-- The chain values of all candidates below the commitments are distinct except with
    probability `(E·(T+1))²·c0 + ((T+1)·E'')·((T+1)·E')/M`. -/
theorem not_dlb_le (hL : ∀ e, len e ≤ L)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Fin E → B) :
    Pr{let w ← bigGame aux f adv inp}[¬ DLB len dec w.1 w.2.1] ≤
      (((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
        ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
          Fintype.card Y := by
  classical
  have hm : Pr{let w ← bigGame aux f adv inp}[¬ DLB len dec w.1 w.2.1] ≤
      Pr{let x ← bigSecrets (T := T) aux f; let ℓ ← $ᵗ (Fin (E * (T + 1)) → Fin L → Y)}[
        ¬ DistinctLow (lenB len) (decB dec) x ℓ] := by
    simp only [bigGame, DLB, prEvent_norm]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
    conv_rhs => rw [← bind_pure_comp]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
    by_cases h : DistinctLow (lenB len) (decB dec) x ℓ
    · simp [h]
    · exact le_of_le_of_eq (prEvent_le_one _) (by simp [h])
  have h1 : ∑ k : Fin (E * (T + 1)), (lenB len k - 1) = (T + 1) * ∑ e, (len e - 1) :=
    sum_lenB len (· - 1)
  have h2 : ∑ k : Fin (E * (T + 1)), lenB len k = (T + 1) * ∑ e, len e := sum_lenB len id
  refine hm.trans ((not_distinctLow_le (lenB len) (decB dec) (bigSecrets aux f)
    (fun k => hL (ent k)) fun k j h => hinj (ent k) j h).trans ?_)
  rw [h1, h2]
  exact add_le_add (bigSecrets_not_injective_le aux f c0 hguess)
    (by simp only [Nat.cast_mul, le_refl])

end Redraw

end Introspection.Malleable.Chain
