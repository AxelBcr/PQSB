import Introspection.Malleable.Chain.Rerun
import Introspection.Malleable.Retry

/-! Legacy: Proposition 1 for hash chains when the key builder is run again, additive form.

    Superseded by `Chain.RerunMul.advantage_rerun_le_mul` and `advantage_rerun_le_mul_paper`
    (`Malleable/CommitRevealChainRerun.lean`), which `PQSB.segwit_at_rest` uses. Kept, with
    the same full names and statements, for traceability. The additive bound holds with no
    `(1 - ρ)⁻¹` factor on `advantageDistinct`, which is why the paper still cites it.

    The builder refuses a key with two equal commitments and the user runs it again under
    the same hash functions: `Scheme.withRetry` with `acc p = decide (Function.Injective p)`,
    at most `T + 1` runs, the last key kept even if it is refused. Write `M = |Y|`,
    `E' = ∑ e, len e` and `E'' = ∑ e, (len e - 1)`, as in `CommitRevealChain`.

    * `advantage_rerun_le`: the advantage against the builder run again is at most
      `advantageDistinct` plus the probability that one run gives two equal commitments
      (`advantage_withRetry_le`, `pk_not_injective_le` of `Chain/Rerun.lean`).
    * `advantage_rerun_le_paper`: with the hypotheses of `advantage_distinct_le_paper`,

        `advantage ≤ (Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M + E''·E'/M
                      + (E·(E-1)/2)·F/M`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

section bounds
variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

omit [Fintype B] in
/-- Proposition 1 for hash chains when the builder refuses a key with two equal
    commitments and is run again, at most `T + 1` times, under the same oracle:
    the advantage on keys with distinct commitments plus the probability that one
    run gives two equal commitments. -/
theorem advantage_rerun_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (T : ℕ) (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage ((scheme len enc dec secrets allowed adm ht).withRetry
        (fun p => decide (Function.Injective p)) T) adv ≤
      advantageDistinct (scheme len enc dec secrets allowed adm ht) adv +
        (Pr{let x ← secrets}[¬ Function.Injective x] +
          ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y +
          ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * F / Fintype.card Y) := by
  have hk : ∀ H : D → Y, (scheme len enc dec secrets allowed adm ht).keygen H =
      (do let x ← secrets; return (x, pkOf len enc dec H x)) := fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (scheme len enc dec secrets allowed adm ht).pk k = k.2 := fun _ => rfl
  refine (advantage_withRetry_le _ _ T adv).trans (add_le_add (le_of_eq ?_)
    ((le_of_eq ?_).trans (pk_not_injective_le len enc dec secrets hL hlen hcoh F hinj hfib)))
  · simp only [advantageDistinct, decide_eq_true_eq]
  · simp only [hk, hpk, prEvent_norm, decide_eq_false_iff_not]

/-- `advantage_rerun_le` with the bound of `advantage_distinct_le_paper`, for
    distinct secrets, chains with at least one link, `L ≤ E` and `L² ≤ E`:
    `(Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M + E''·E'/M + (E·(E-1)/2)·F/M`. -/
theorem advantage_rerun_le_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (hinjx : ∀ x ∈ support secrets, Function.Injective x) (T : ℕ)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage ((scheme len enc dec secrets allowed adm ht).withRetry
        (fun p => decide (Function.Injective p)) T) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + ε) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
          Fintype.card Y +
        ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * F / Fintype.card Y := by
  have hz : Pr{let x ← secrets}[¬ Function.Injective x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support secrets _ (fun x hx h => h (hinjx x hx))
  have h := advantage_rerun_le len enc dec secrets allowed adm ht hL hlen hcoh F hinj hfib T adv
  rw [hz, zero_add, ← add_assoc] at h
  exact h.trans (add_le_add (add_le_add (advantage_distinct_le_paper len enc dec secrets allowed
    adm ht hL hlen hLE hL2 hcoh F hinj hfib hdisj ε hε hinjx adv Q hQ) le_rfl) le_rfl)

end bounds

end Introspection.Malleable.Chain
