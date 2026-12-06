import Introspection.Malleable.Chain.RerunMulBasic

/-! A whole key built again: the cap on the runs.

    * `prEvent_retry_cap`: for `T ≤ N`, an event after `retry N` has at most the
      probability that the key kept by `retry T` is accepted and gives the event,
      plus the probability that it is refused.
    * `advantage_withRetry_cap`: the same for the advantage against
      `Scheme.withRetry`: the win counts only with an accepted key.

    Proof of `prEvent_retry_cap`. Induction on `T`, generalizing `N`. `T = 0` is
    `prEvent_retry_le`. For `T + 1 ≤ N' + 1`, both loops draw a first key: when it is
    accepted they agree, otherwise the induction hypothesis for `T ≤ N'` applies
    (`CommitReveal.prEvent_bind_mono`, then `cases acc k`). `advantage_withRetry_cap`
    follows as `advantage_withRetry_le` follows from `prEvent_retry_le`
    (`run_withRetry` makes the wins of the two schemes equal). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul

/-- With a cap of `N + 1` draws, an event has at most the probability that the key
    kept with a cap of `T + 1 ≤ N + 1` draws is accepted and gives the event, or is
    refused. -/
theorem prEvent_retry_cap {K : Type} (kg : ProbComp K) (acc : K → Bool)
    (g : K → ProbComp Prop) {T N : ℕ} (hTN : T ≤ N) :
    prEvent (retry N kg acc >>= g) ≤
      prEvent (retry T kg acc >>= fun k => if acc k then g k else pure True) := by
  induction T generalizing N with
  | zero => exact prEvent_retry_le N kg acc g
  | succ T ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    simp only [retry, bind_assoc]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun k _ => ?_
    cases h : acc k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)
    · simp only [h, ↓reduceIte, pure_bind, le_refl]

/-- The advantage against the builder with `N + 1` runs is at most the probability,
    against the builder with `T + 1 ≤ N + 1` runs, of a win with an accepted key or of
    a refused key. -/
theorem advantage_withRetry_cap {X V K P Nm S : Type} {t : ℕ} [Fintype X] [DecidableEq X]
    [SampleableType V] (sch : Scheme X V K P Nm S t) (acc : P → Bool) {T N : ℕ} (hTN : T ≤ N)
    (adv : Adversary X V P Nm S t) :
    advantage (sch.withRetry acc N) adv ≤
      Pr{let w ← experiment (sch.withRetry acc T) adv}[
        (wins sch w.1 w.2.1 w.2.2 ∧ acc (sch.pk w.2.1) = true) ∨ acc (sch.pk w.2.1) = false] := by
  have hk : ∀ (T : ℕ) H, (sch.withRetry acc T).keygen H =
      retry T (sch.keygen H) fun k => acc (sch.pk k) := fun _ _ => rfl
  have hpk : ∀ (T : ℕ) k, (sch.withRetry acc T).pk k = sch.pk k := fun _ _ => rfl
  have hw : ∀ (T : ℕ) H k a, wins (sch.withRetry acc T) H k a = wins sch H k a :=
    fun T H k a => by
      unfold wins
      rw [run_withRetry]
      rfl
  calc advantage (sch.withRetry acc N) adv
      = prEvent ($ᵗ (X → V) >>= fun H => retry N (sch.keygen H) (fun k => acc (sch.pk k)) >>=
          fun k => (fun a => wins sch H k a) <$> adv (sch.pk k)) := by
        simp only [advantage, experiment, prEvent_norm, hk, hpk, hw]
    _ ≤ prEvent ($ᵗ (X → V) >>= fun H => retry T (sch.keygen H) (fun k => acc (sch.pk k)) >>=
          fun k => if acc (sch.pk k) then (fun a => wins sch H k a) <$> adv (sch.pk k)
            else pure True) :=
        CommitReveal.prEvent_bind_mono _ _ _ fun H _ => prEvent_retry_cap _ _ _ hTN
    _ = _ := by
        simp only [experiment, prEvent_norm, hk, hpk]
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
        cases acc (sch.pk k) <;> simp

end RerunMul

end Introspection.Malleable.Chain
