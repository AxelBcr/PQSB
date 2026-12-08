import Introspection.Compose.Generic

/-! Theorem 2 with a bad-oracle term: the forger's bound needed only at good oracles and keys.

    `ForgerBound α` quantifies over every oracle `H` and key `k`. Where it fails at a few
    `(H, k)` (PQSB-legacy: a list commitment `C_e` with `SHA1(C_e) = C_e` opens itself as an
    alias), Theorem 2 still holds for the signer `c`, with the probability of those `(H, k)`
    added: the signer that refuses them (`guard`) has the forger's bound, the two signers agree
    elsewhere, and the experiments draw `H` and `k` alike.

    * `guard`: `c` whose search fails at the oracles and keys outside `good`.
    * `simulatable_guard`: a simulator of `c` simulates `c.guard good` with the same loss.
    * `flightAdvantage_le_guard`: a win in flight against `c` is a joint win with `ev` against
      `c.guard good` (when `good` gives `ev`), or `(H, k)` outside `good`.
    * `flight_le_of_base_guard`: `flight_le_of_base_split` with `ForgerBound` for the guarded
      signer only: the bound gains `Pr[¬ good H k]` in place of `Pr[¬ ev k]`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- `c` whose search fails at the oracles and keys outside `good`. -/
noncomputable def guard (good : (X → V) → K → Prop) : Construction X V K P N S t W G where
  base := c.base
  search H k w := @ite _ (good H k) (Classical.propDecidable _) (c.search H k w) none
  baseOf := c.baseOf
  check := c.check
  search_sign H k w g h := by
    by_cases hg : good H k
    · rw [ite_eq_left hg] at h
      exact c.search_sign H k w g h
    · rw [ite_eq_right hg] at h
      cases h

theorem guard_search_of_good (good : (X → V) → K → Prop) {H : X → V} {k : K}
    (hg : good H k) : (c.guard good).search H k = c.search H k :=
  funext fun _ => ite_eq_left hg

theorem rounds_guard (good : (X → V) → K → Prop) {H : X → V} {k : K} (hg : good H k) :
    ∀ l : List (R × W), (c.guard good).rounds H k l = c.rounds H k l
  | [] => rfl
  | (_, _) :: rest => by
    simp only [rounds, c.guard_search_of_good good hg, rounds_guard good hg rest]

theorem sign_guard (good : (X → V) → K → Prop) {H : X → V} {k : K} (hg : good H k) {T : ℕ}
    (chal : M × R → W) (m : M) (ρs : Fin T → R) :
    (c.guard good).sign H chal k m ρs = c.sign H chal k m ρs := by
  simp only [sign, c.rounds_guard good hg]

theorem flightWins_guard (good : (X → V) → K → Prop) {T : ℕ}
    (Acc : (X → V) → P → W → G → Prop) (H : X → V) (chal : M × R → W) (k : K)
    (ρs : Fin T → R) (a : Tree X V M R W G) (hg : good H k) :
    (c.guard good).flightWins Acc H chal k ρs a ↔ c.flightWins Acc H chal k ρs a := by
  simp only [flightWins, c.sign_guard good hg]
  rfl

/-- A simulator of `c` simulates the guarded signer with the same loss. -/
theorem simulatable_guard [SampleableType W] (good : (X → V) → K → Prop)
    (sim : Simulator X V P N S t G W) (Γ : ℝ≥0∞) (h : c.Simulatable sim Γ) :
    (c.guard good).Simulatable sim Γ where
  requests := h.requests
  dominates H k E := by
    by_cases hg : good H k
    · have hd := h.dominates H k E
      rw [← c.guard_search_of_good good hg] at hd
      exact hd
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hs, _⟩ => ?_) zero_le
      rw [show (c.guard good).search H k w = none from ite_eq_right hg] at hs
      cases hs

variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- An event of the oracle and the key has the same probability in the experiment. -/
theorem prEvent_experiment_key (T : ℕ) (adv : Adversary X V P M R W G)
    (Q : (X → V) → K → Prop) :
    Pr{let w ← c.experiment T adv}[Q w.1 w.2.2.1] =
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[Q H k] := by
  simp only [experiment, prEvent_norm]
  refine Malleable.CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [OracleComp.prEvent_bind_const]
  refine Malleable.CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
  rw [OracleComp.prEvent_bind_const]
  exact OracleComp.prEvent_bind_const _ _

/-- A win in flight is a joint win with `ev` against the guarded signer, or an oracle and a
    key outside `good`. -/
theorem flightAdvantage_le_guard (good : (X → V) → K → Prop) (ev : K → Prop)
    (hge : ∀ H k, good H k → ev k) (T : ℕ) (Acc : (X → V) → P → W → G → Prop)
    (adv : Adversary X V P M R W G) :
    c.flightAdvantage T Acc adv ≤ (c.guard good).flightAdvantageJoint ev T Acc adv +
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ good H k] := by
  calc c.flightAdvantage T Acc adv
      ≤ Pr{let w ← c.experiment T adv}[
          ((c.guard good).flightWins Acc w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∧
            ev w.2.2.1) ∨ ¬ good w.1 w.2.2.1] :=
        prEvent_mono _ _ _ fun w h => by
          by_cases hg : good w.1 w.2.2.1
          · exact Or.inl ⟨(c.flightWins_guard good Acc _ _ _ _ _ hg).mpr h, hge _ _ hg⟩
          · exact Or.inr hg
    _ ≤ _ := (prEvent_or_le _ _ _).trans
        (add_le_add le_rfl (c.prEvent_experiment_key T adv fun H k => ¬ good H k).le)

/-- **Theorem 2 with a bad-oracle term**, in flight: `flight_le_of_base_split` with the
    forger's bound for the signer that refuses the oracles and keys outside `good`, and the
    probability of those in place of that of a key without `ev`. -/
theorem flight_le_of_base_guard (good : (X → V) → K → Prop) (ev : K → Prop)
    (hge : ∀ H k, good H k → ev k) (Acc : (X → V) → P → W → G → Prop)
    (hb : ∀ H, ∀ k ∈ support (c.base.keygen H), ev k → ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true)
    (f : ℕ → ℝ≥0∞)
    (hbase : ∀ (B : Malleable.Adversary X V P N S t) (Q : ℕ),
      (∀ p, ∀ b ∈ support (B p), b.Within Q) → Malleable.advantage c.base B ≤ f Q)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : (c.guard good).ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc Qh Qs : ℕ)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    c.flightAdvantage T Acc adv ≤ Γ * f (Qh + Qs) + f Qh +
      (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ good H k] := by
  refine (c.flightAdvantage_le_guard good ev hge T Acc adv).trans (add_le_add ?_ le_rfl)
  refine ((c.guard good).flight_joint_le_of_base ev Acc hb f
    (fun B Q hB => (advantageJoint_le _ ev B).trans (hbase B Q hB)) sim α Γ hα
    (c.simulatable_guard good sim Γ hΓ) T Qc Qh Qs hsim adv hadv).trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_right zero_le (prEvent_le_one _)

end Construction
end Introspection.Script
