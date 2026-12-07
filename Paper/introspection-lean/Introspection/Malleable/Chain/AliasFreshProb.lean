import Introspection.Malleable.Chain.AliasBasic

/-! Hash chains with alias openings: a redrawn cell is bad with small probability.

    `badVA_le` is `badV_le` (`Chain/Fresh.lean`) for `badVA`. Redrawing a cell `t'` that the
    run does not query leaves the run and the decisive component unchanged
    (`outcome_update_eq`), so the target chain values do not depend on the redrawn answer
    `u`. The cell is bad only if some link `k < len e` of the decisive chain reads `u` as its
    next chain value, which a uniform `u` does with probability at most `F/|Y|` per link
    (`hfib`, `prEvent_fibres_le`), `L·F/|Y|` in all. The bound does not use the alias: an
    alias opening is bad through the link `len e - 1` (`AliasOK.dec_last`), which is one
    of the links of the union. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fresh

section hyp
variable {B D Y : Type} {E t L : ℕ} [DecidableEq D] (len : Fin E → ℕ)
  (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (al : Alias E B D Y)
  (x : Fin E → B) (ℓ : Fin E → Fin L → Y) [DecidableEq B]
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (secrets : ProbComp (Fin E → B)) (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
  (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
  (hD : Distinct len dec x ℓ) (hL : ∀ e, len e ≤ L)
include henc hD hL

/-- Redrawing one cell: the cell is bad with probability at most `L·F/|Y|`. -/
theorem badVA_le [Fintype Y] [SampleableType Y] (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (a : Tree D Y (Sel E) B t) (t' : D) (g : D → Y) :
    Pr{let u ← $ᵗ Y}[badVA len enc dec al x ℓ allowed secrets adm ht a t'
      (Function.update g t' u)] ≤ ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  by_cases h : ∃ e d s, decRobA len enc dec al x ℓ allowed secrets adm ht g a = some ((e, d), s)
  · obtain ⟨e, d, s, hdec⟩ := h
    refine le_trans
      (prEvent_mono _ _
        (fun u => ∃ k ∈ Finset.range (len e), dec e k u = chainVal dec x ℓ e (k + 1)) ?_)
      (prEvent_fibres_le (Finset.range (len e)) (fun k => chainVal dec x ℓ e (k + 1))
        (fun k => dec e k) (fun _ => F) (L * F) ?_ ?_)
    · rintro u ⟨hnq, -, e', d', s', k, hdec', hkl, hval⟩
      have hrob : decRobA len enc dec al x ℓ allowed secrets adm ht (Function.update g t' u) a =
          decRobA len enc dec al x ℓ allowed secrets adm ht g a := by
        unfold decRobA
        rw [outcome_update_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g t' u a hnq]
      rw [hrob, hdec] at hdec'
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdec'
      simp only [Function.update_self] at hval
      exact ⟨k, Finset.mem_range.mpr hkl, hval⟩
    · intro k hk
      exact hfib e k _ (Finset.mem_range.mp hk)
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right F (hL e)
  · refine le_trans (prEvent_eq_zero_of_forall_not _ _ fun u hu => ?_).le zero_le
    obtain ⟨hnq, -, e', d', s', k, hdec', -⟩ := hu
    have hrob : decRobA len enc dec al x ℓ allowed secrets adm ht (Function.update g t' u) a =
        decRobA len enc dec al x ℓ allowed secrets adm ht g a := by
      unfold decRobA
      rw [outcome_update_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g t' u a hnq]
    exact h ⟨e', d', s', by rw [← hrob]; exact hdec'⟩

end hyp

end Fresh

end Introspection.Malleable.Chain
