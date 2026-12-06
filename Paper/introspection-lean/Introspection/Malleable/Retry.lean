import Introspection.Malleable.Basic
import Introspection.Malleable.Uniform

/-! A key builder that refuses some keys and is run again, under the same oracle.

    `retry T kg acc` draws a key with `kg` and keeps it when `acc` accepts it;
    otherwise it draws again, at most `T + 1` times in all, and returns the last
    key even if it is refused. `Scheme.withRetry` is the scheme whose key
    generation runs this loop on the public key, with the oracle `H` fixed.

    * `advantage_withRetry_le`: the advantage against the scheme with the loop
      is at most the probability of a win with an accepted key drawn once, plus
      the probability that one draw is refused, whatever `T`.

    Proof. Fix the oracle. The first draw is accepted and the adversary wins
    against it, or it is refused, and then the rest of the loop wins with
    probability at most one (`prEvent_retry_le`). -/
namespace Introspection.Malleable
open OracleComp OracleSpec
open scoped ENNReal

variable {X V K P N S : Type} {t : ℕ}

/-- Draw a key with `kg` until `acc` accepts it, at most `T + 1` times; the last
    draw is returned even if it is refused. -/
def retry : ℕ → ProbComp K → (K → Bool) → ProbComp K
  | 0, kg, _ => kg
  | T + 1, kg, acc => do
    let k ← kg
    if acc k then return k else retry T kg acc

/-- The scheme `sch` with a key builder that draws keys under the same oracle
    until `acc` accepts the public key, at most `T + 1` times. -/
def Scheme.withRetry (sch : Scheme X V K P N S t) (acc : P → Bool) (T : ℕ) :
    Scheme X V K P N S t :=
  { sch with keygen := fun H => retry T (sch.keygen H) fun k => acc (sch.pk k) }

/-- The loop changes only key generation: runs are those of `sch`. -/
theorem run_withRetry (sch : Scheme X V K P N S t) (acc : P → Bool) (T : ℕ) (H : X → V) (k : K)
    (a : Tree X V N S t) (τ : Requests N S t) :
    run (sch.withRetry acc T) H k a τ = run sch H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query x next ih => simp only [run, ih]
  | request i n next ih =>
    simp only [run, ih]
    rfl

/-- An event after the loop has at most the probability that the first draw is
    accepted and then gives the event, plus the probability that it is refused. -/
theorem prEvent_retry_le (T : ℕ) (kg : ProbComp K) (acc : K → Bool) (g : K → ProbComp Prop) :
    prEvent (retry T kg acc >>= g) ≤
      prEvent (kg >>= fun k => if acc k then g k else pure True) := by
  cases T with
  | zero =>
    refine CommitReveal.prEvent_bind_mono _ _ _ fun k _ => ?_
    cases acc k <;> simp
  | succ T =>
    simp only [retry, bind_assoc]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun k _ => ?_
    cases acc k <;> simp

/-- A builder that refuses the keys whose public key `acc` rejects, run at most
    `T + 1` times under the same oracle, adds to the advantage on accepted keys
    at most the probability that one draw is refused. -/
theorem advantage_withRetry_le [Fintype X] [DecidableEq X] [SampleableType V]
    (sch : Scheme X V K P N S t) (acc : P → Bool) (T : ℕ) (adv : Adversary X V P N S t) :
    advantage (sch.withRetry acc T) adv ≤
      Pr{let w ← experiment sch adv}[wins sch w.1 w.2.1 w.2.2 ∧ acc (sch.pk w.2.1) = true] +
        Pr{let H ← $ᵗ (X → V); let k ← sch.keygen H}[acc (sch.pk k) = false] := by
  have hk : ∀ H, (sch.withRetry acc T).keygen H =
      retry T (sch.keygen H) fun k => acc (sch.pk k) := fun _ => rfl
  have hpk : ∀ k, (sch.withRetry acc T).pk k = sch.pk k := fun _ => rfl
  have hw : ∀ H k a, wins (sch.withRetry acc T) H k a = wins sch H k a := fun H k a => by
    unfold wins
    rw [run_withRetry]
    rfl
  have hrej : Pr{let w ← experiment sch adv}[acc (sch.pk w.2.1) = false] =
      Pr{let H ← $ᵗ (X → V); let k ← sch.keygen H}[acc (sch.pk k) = false] := by
    simp only [experiment, prEvent_norm]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
    rw [← bind_pure_comp]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
    rw [map_eq_bind_pure_comp]
    exact OracleComp.prEvent_bind_const _ _
  calc advantage (sch.withRetry acc T) adv
      = prEvent ($ᵗ (X → V) >>= fun H => retry T (sch.keygen H) (fun k => acc (sch.pk k)) >>=
          fun k => (fun a => wins sch H k a) <$> adv (sch.pk k)) := by
        simp only [advantage, experiment, prEvent_norm, hk, hpk, hw]
    _ ≤ prEvent ($ᵗ (X → V) >>= fun H => sch.keygen H >>= fun k =>
          if acc (sch.pk k) then (fun a => wins sch H k a) <$> adv (sch.pk k) else pure True) :=
        CommitReveal.prEvent_bind_mono _ _ _ fun H _ => prEvent_retry_le T _ _ _
    _ = Pr{let w ← experiment sch adv}[(wins sch w.1 w.2.1 w.2.2 ∧ acc (sch.pk w.2.1) = true) ∨
          acc (sch.pk w.2.1) = false] := by
        simp only [experiment, prEvent_norm]
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
        cases acc (sch.pk k) <;> simp
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl hrej.le)

end Introspection.Malleable
