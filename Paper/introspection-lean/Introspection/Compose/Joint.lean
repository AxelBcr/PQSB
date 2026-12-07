import Introspection.Compose.Basic

/-! Theorem 2 won jointly with an event of the key.

    `unforgeable_joint`: for any event `ev` of the key, the probability that the adversary wins
    the game of `Construction.advantage` and that the key satisfies `ev` is at most `Γ` times
    the probability that `B₁` wins `mUF` with a key satisfying `ev`, plus the same for `B₂`,
    plus the two error terms of `unforgeable` times the probability of `ev`. With `ev` always
    true it is `unforgeable`. It serves the Favilla KEY, whose bound at rest is joint with the
    event that the KEY returns its vault (`favilla_key_at_rest_joint`).

    Proof. As `Construction.unforgeable`, the three games are rewritten first (`hreal`, `hsim`,
    `hbot` there, each with `∧ ev k`), here as a draw of the pair of the oracle and the key
    followed by the adversary's tree. `prEvent_bind_le_combo_ind`, the combination lemma whose
    constant is weighted by an event of the draw, is applied to that pair. For a key with `ev k`
    the inner bound is `prEvent_bind_le_combo` over the tree with `fixed_bound`; for a key
    without it the left side is `0`. The constant term, which `fixed_bound` adds for every key,
    is then weighted by the probability of `ev`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

open MeasureTheory in
/-- A bound of the form `Γ * p₁ + p₂ + ε` on every continuation, whose constant `ε` is present
    only where an event `p` of the draw holds, survives the draw with `ε` weighted by the
    probability of `p`. -/
theorem prEvent_bind_le_combo_ind {α : Type} (mx : ProbComp α) (f g₁ g₂ : α → ProbComp Prop)
    (Γ ε : ℝ≥0∞) (p : α → Prop)
    (h₁ : ∀ a, p a → prEvent (f a) ≤ Γ * prEvent (g₁ a) + prEvent (g₂ a) + ε)
    (h₂ : ∀ a, ¬ p a → prEvent (f a) ≤ Γ * prEvent (g₁ a) + prEvent (g₂ a)) :
    prEvent (mx >>= f) ≤ Γ * prEvent (mx >>= g₁) + prEvent (mx >>= g₂) +
      ε * Pr{let a ← mx}[p a] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    prEvent_eq_evalDist_of_discrete]
  calc
    _ ≤ ∫⁻ a, (Γ * prEvent (g₁ a) + prEvent (g₂ a) +
          ({a | p a} : Set α).indicator (fun _ => ε) a) ∂𝒟[mx] :=
      lintegral_mono fun a => by
        by_cases hp : p a
        · rw [Set.indicator_of_mem (show a ∈ {a | p a} from hp)]
          exact h₁ a hp
        · rw [Set.indicator_of_notMem (show a ∉ {a | p a} from hp), add_zero]
          exact h₂ a hp
    _ = Γ * ∫⁻ a, prEvent (g₁ a) ∂𝒟[mx] + ∫⁻ a, prEvent (g₂ a) ∂𝒟[mx] +
        ε * 𝒟[mx] {a | p a} := by
      rw [lintegral_add_right _ Measurable.of_discrete,
        lintegral_add_right _ Measurable.of_discrete,
        lintegral_const_mul _ Measurable.of_discrete,
        lintegral_indicator_const MeasurableSet.of_discrete]
    _ = _ := rfl

namespace Construction
variable (c : Construction X V K P N S t W G)
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- Theorem 2 jointly with the event `ev` of the key. -/
theorem unforgeable_joint (ev : K → Prop) (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ) (T Qc : ℕ)
    (adv : Adversary X V P M R W G) (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.advantageJoint ev T adv ≤
      Γ * Malleable.advantageJoint c.base ev (c.simReduction sim adv) +
      Malleable.advantageJoint c.base ev (c.botReduction adv) +
      (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) *
        Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[ev k] := by
  let kg : ProbComp ((X → V) × K) := do
    let H ← $ᵗ (X → V)
    let k ← c.base.keygen H
    pure (H, k)
  have hreal : c.advantageJoint ev T adv = prEvent (kg >>= fun z => do
      let a ← adv (c.base.pk z.2)
      let chal ← $ᵗ (M × R → W)
      let ρs ← $ᵗ (Fin T → R)
      pure (c.wins z.1 chal z.2 ρs a ∧ ev z.2)) := by
    simp only [kg, advantageJoint, experiment, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.wins H chal ka.1 ρs ka.2 ∧ ev ka.1) <$> ($ᵗ (Fin T → R)))
    simpa only [prEvent_norm] using h
  have hsim : Malleable.advantageJoint c.base ev (c.simReduction sim adv) =
      prEvent (kg >>= fun z => do
      let a ← adv (c.base.pk z.2)
      let chal ← $ᵗ (M × R → W)
      let ρ ← $ᵗ R
      let s ← sim (c.base.pk z.2)
      pure (Malleable.wins c.base z.1 z.2 (c.simTree chal ρ s a) ∧ ev z.2)) := by
    simp only [kg, Malleable.advantageJoint, Malleable.experiment, simReduction, prEvent_norm]
  have hbot : Malleable.advantageJoint c.base ev (c.botReduction adv) =
      prEvent (kg >>= fun z => do
      let a ← adv (c.base.pk z.2)
      let chal ← $ᵗ (M × R → W)
      pure (Malleable.wins c.base z.1 z.2 (c.botTree chal a) ∧ ev z.2)) := by
    simp only [kg, Malleable.advantageJoint, Malleable.experiment, botReduction, prEvent_norm]
  have hev : Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[ev k] =
      Pr{let z ← kg}[ev z.2] := by
    simp only [kg, prEvent_norm]
  rw [hreal, hsim, hbot, hev]
  refine prEvent_bind_le_combo_ind _ _ _ _ _ _ _ (fun ⟨H, k⟩ hz => ?_) (fun ⟨H, k⟩ hz => ?_)
  · have hk : ev k := hz
    simp only [hk, and_true]
    refine prEvent_bind_le_combo _ _ _ _ _ _ fun a ha => ?_
    have h := c.fixed_bound sim α Γ hα hΓ T Qc H k a (hadv _ a ha)
    simpa only [prEvent_norm] using h
  · have hk : ¬ ev k := hz
    simp [hk]

end Construction
end Introspection.Script
