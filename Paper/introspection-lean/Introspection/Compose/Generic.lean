import Introspection.Compose.Joint
import Introspection.Compose.Games

/-! Theorem 2 with a bound on the base scheme plugged in, in Theorem 2's game and in flight
    against a lock.

    * `unforgeable_le_of_base`: if every base adversary that makes at most `Q` queries to `H`
      wins `mUF` with probability at most `f Q`, then an adversary that makes at most `Qc`
      queries to the challenge oracle and `Qh` to `H`, against a signer of at most `T` rounds
      with uniform nonces in `R`, wins with probability at most
      `Γ·f(Qh + Qs) + f(Qh) + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α`, where `Qs` bounds the
      queries of the simulator. It is `Construction.unforgeable` with the budgets of `B₁` and
      `B₂` (`simReduction_within`, `botReduction_within`).
    * `flight_le_of_base`: the same bound in flight against the acceptance `Acc`, when an
      accepted payload verifies (`flightAdvantage_le`); `ofLock_accepts` gives that for
      `Construction.ofLock` from the validity of the base signature alone.
    * `flight_le_of_base_split`: the same when accepted payloads verify only for the keys with
      an event `ev`; the bound gains the probability of a key without `ev`.
    * `unforgeable_joint_le_of_base`, `flight_joint_le_of_base`: the joint forms, for a bound
      on the base scheme that is joint with an event of the key.

    One signing request: the adversary of Theorem 2 makes at most one. The nonces: the signer
    draws `T` nonces uniformly and independently from `R` (`Construction.experiment`), the
    signer of the paper's Appendix F with at most `T` rounds. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

namespace Construction

/-- For `ofLock`, an accepted payload whose base signature is valid passes the check, for the
    keys with `ev`. -/
theorem ofLock_accepts (base : Malleable.Scheme X V K P N S t)
    (Acc : (X → V) → P → W → G → Prop) (search : (X → V) → K → W → Option G)
    (baseOf : G → (Fin t → N) × (Fin t → S))
    (hs : ∀ H k w g, search H k w = some g →
      (baseOf g).2 = fun i => base.sign H k i ((baseOf g).1 i)) (ev : K → Prop)
    (hv : ∀ H, ∀ k ∈ support (base.keygen H), ev k → ∀ w g, Acc H (base.pk k) w g →
      base.verify H (base.pk k) (baseOf g).1 (baseOf g).2 = true) :
    ∀ H, ∀ k ∈ support ((ofLock base Acc search baseOf hs).base.keygen H), ev k → ∀ w g,
      Acc H ((ofLock base Acc search baseOf hs).base.pk k) w g →
      (ofLock base Acc search baseOf hs).base.verify H
          ((ofLock base Acc search baseOf hs).base.pk k)
          ((ofLock base Acc search baseOf hs).baseOf g).1
          ((ofLock base Acc search baseOf hs).baseOf g).2 = true ∧
        (ofLock base Acc search baseOf hs).check
          ((ofLock base Acc search baseOf hs).base.pk k) w g = true :=
  fun H k hk he w g h =>
    ⟨hv H k hk he w g h, @decide_eq_true _ (Classical.propDecidable _) ⟨H, h⟩⟩

variable (c : Construction X V K P N S t W G)
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- Theorem 2 with the bound `f` on the base scheme. -/
theorem unforgeable_le_of_base (f : ℕ → ℝ≥0∞)
    (hbase : ∀ (B : Malleable.Adversary X V P N S t) (Q : ℕ),
      (∀ p, ∀ b ∈ support (B p), b.Within Q) → Malleable.advantage c.base B ≤ f Q)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc Qh Qs : ℕ)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    c.advantage T adv ≤ Γ * f (Qh + Qs) + f Qh +
      ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  refine (c.unforgeable sim α Γ hα hΓ T Qc adv fun p a ha => (hadv p a ha).1).trans ?_
  gcongr
  · exact hbase _ _ (c.simReduction_within sim adv Qh Qs (fun p a ha => (hadv p a ha).2) hsim)
  · exact hbase _ _ (c.botReduction_within adv Qh fun p a ha => (hadv p a ha).2)

/-- Theorem 2 jointly with the event `ev` of the key, with a joint bound `f` on the base
    scheme. -/
theorem unforgeable_joint_le_of_base (ev : K → Prop) (f : ℕ → ℝ≥0∞)
    (hbase : ∀ (B : Malleable.Adversary X V P N S t) (Q : ℕ),
      (∀ p, ∀ b ∈ support (B p), b.Within Q) → Malleable.advantageJoint c.base ev B ≤ f Q)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc Qh Qs : ℕ)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    c.advantageJoint ev T adv ≤ Γ * f (Qh + Qs) + f Qh +
      (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) *
        Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[ev k] := by
  refine (c.unforgeable_joint ev sim α Γ hα hΓ T Qc adv fun p a ha => (hadv p a ha).1).trans ?_
  gcongr
  · exact hbase _ _ (c.simReduction_within sim adv Qh Qs (fun p a ha => (hadv p a ha).2) hsim)
  · exact hbase _ _ (c.botReduction_within adv Qh fun p a ha => (hadv p a ha).2)

/-- In flight against the lock `Acc`, with the bound `f` on the base scheme. -/
theorem flight_le_of_base (Acc : (X → V) → P → W → G → Prop)
    (hb : ∀ H, ∀ k ∈ support (c.base.keygen H), ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true)
    (f : ℕ → ℝ≥0∞)
    (hbase : ∀ (B : Malleable.Adversary X V P N S t) (Q : ℕ),
      (∀ p, ∀ b ∈ support (B p), b.Within Q) → Malleable.advantage c.base B ≤ f Q)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc Qh Qs : ℕ)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    c.flightAdvantage T Acc adv ≤ Γ * f (Qh + Qs) + f Qh +
      ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  (c.flightAdvantage_le T Acc hb adv).trans
    (c.unforgeable_le_of_base f hbase sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv)

/-- In flight against the lock `Acc`, jointly with the event `ev` of the key. -/
theorem flight_joint_le_of_base (ev : K → Prop) (Acc : (X → V) → P → W → G → Prop)
    (hb : ∀ H, ∀ k ∈ support (c.base.keygen H), ev k → ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true)
    (f : ℕ → ℝ≥0∞)
    (hbase : ∀ (B : Malleable.Adversary X V P N S t) (Q : ℕ),
      (∀ p, ∀ b ∈ support (B p), b.Within Q) → Malleable.advantageJoint c.base ev B ≤ f Q)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc Qh Qs : ℕ)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    c.flightAdvantageJoint ev T Acc adv ≤ Γ * f (Qh + Qs) + f Qh +
      (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) *
        Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[ev k] :=
  (c.flightAdvantageJoint_le ev T Acc hb adv).trans
    (c.unforgeable_joint_le_of_base ev f hbase sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv)

/-- In flight against the lock `Acc`, when accepted payloads verify only for the keys with
    `ev`: the bound of `flight_le_of_base` plus the probability of a key without `ev`. -/
theorem flight_le_of_base_split (ev : K → Prop) (Acc : (X → V) → P → W → G → Prop)
    (hb : ∀ H, ∀ k ∈ support (c.base.keygen H), ev k → ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true)
    (f : ℕ → ℝ≥0∞)
    (hbase : ∀ (B : Malleable.Adversary X V P N S t) (Q : ℕ),
      (∀ p, ∀ b ∈ support (B p), b.Within Q) → Malleable.advantage c.base B ≤ f Q)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc Qh Qs : ℕ)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    c.flightAdvantage T Acc adv ≤ Γ * f (Qh + Qs) + f Qh +
      (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ ev k] := by
  refine (c.flightAdvantage_le_joint ev T Acc adv).trans (add_le_add ?_ le_rfl)
  refine (c.flight_joint_le_of_base ev Acc hb f
    (fun B Q hB => (advantageJoint_le _ ev B).trans (hbase B Q hB)) sim α Γ hα hΓ T Qc Qh Qs
    hsim adv hadv).trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_right zero_le (prEvent_le_one _)

end Construction
end Introspection.Script
