import Introspection.Compose.GammaBasic

/-! A pointwise bound gives `Simulatable` (slice GD). Scheme-free.

    `simulatable_of_pointwise`: if the simulator's answered requests are the components of its
    payload (`hreq`), and every outcome `(g, w)` of a successful round is output by the
    simulator with probability at least `Pr[w] / (Γ Pr[success])`, then the search is
    `Γ`-simulatable. The outcome of a round contains its challenge, so the events
    `simOut = some (g, w)` for distinct `w` are disjoint.

    Proof plan. `requests` is `hreq`. `dominates`: `W` is finite (`SampleableType.finite`,
    `Fintype.ofFinite`); write the left side as `∑_w Pr[w' = w] · [∃ g, search w = some g ∧
    (g, w) ∈ E]` (`SampleableType.prEvent_uniformSample`, or `prEvent_bind_eq_sum` of
    `Malleable/Guess.lean`), bound each term with `hpt`, pull out
    `Γ · Pr[success]` (`Finset.mul_sum`), and bound
    `∑_{w ∈ A} Pr_s[simOut s = some (g_w, w)] ≤ Pr_s[∃ o ∈ simOut s, o ∈ E]`: the events are
    disjoint (the second component of the output is `w`), so their sum is the probability of
    their union (`prEvent_exists_finset_eq_sum`-style, or a `tsum` over the support of the
    simulator's distribution), which implies the event of `E`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S W G : Type} {t : ℕ}

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- **Pointwise simulation**: a lower bound on the simulator's probability of every successful
    outcome gives `Simulatable`. -/
theorem simulatable_of_pointwise [SampleableType W] (sim : Simulator X V P N S t G W)
    (Γ : ℝ≥0∞)
    (hreq : ∀ H k, ∀ s ∈ support (sim (c.base.pk k)),
      ∃ g w, s.run c.base H k Requests.empty = some ((g, w), c.full g))
    (hpt : ∀ H k w g, c.search H k w = some g →
      Pr{let w' ← $ᵗ W}[w' = w] ≤ Γ * Pr{let w' ← $ᵗ W}[(c.search H k w').isSome] *
        Pr{let s ← sim (c.base.pk k)}[c.simOut H k s = some (g, w)]) :
    c.Simulatable sim Γ := by
  classical
  refine ⟨hreq, fun H k E => ?_⟩
  let : Fintype W := Fintype.ofFinite W
  let B : SimTree X V N S t (G × W) → Prop := fun s => ∃ o ∈ c.simOut H k s, o ∈ E
  -- the output's challenge, when the output lies in `E`
  let χ : SimTree X V N S t (G × W) → Option W := fun s =>
    if B s then (c.simOut H k s).map Prod.snd else none
  have hmono : ∀ w g, c.search H k w = some g → (g, w) ∈ E →
      Pr{let s ← sim (c.base.pk k)}[c.simOut H k s = some (g, w)] ≤
        Pr{let s ← sim (c.base.pk k)}[χ s = some w] := by
    intro w g _ hE
    refine prEvent_mono _ _ _ fun s hs => ?_
    have hs : c.simOut H k s = some (g, w) := hs
    have hB : B s := ⟨(g, w), hs, hE⟩
    simp [χ, hB, hs]
  -- the events `χ = some w` are disjoint, so their probabilities add up inside `B`
  have hsum : ∑ w, Pr{let s ← sim (c.base.pk k)}[χ s = some w] ≤
      Pr{let s ← sim (c.base.pk k)}[B s] := by
    have h1 : Pr{let s ← sim (c.base.pk k)}[χ s ≠ none] =
        ∑ w, Pr{let s ← sim (c.base.pk k)}[χ s = some w] := by
      have := Malleable.Chain.Fav.prEvent_eq_sum (χ <$> sim (c.base.pk k)) (fun a => a ≠ none)
      simpa [prEvent_map, Fintype.sum_option] using this
    rw [← h1]
    refine prEvent_mono _ _ _ fun s hs => ?_
    by_contra hB
    exact hs (by simp [χ, hB])
  calc Pr{let w ← $ᵗ W}[∃ g, c.search H k w = some g ∧ (g, w) ∈ E]
      = ∑ w, Pr{let w' ← $ᵗ W}[w' = w] *
          if (∃ g, c.search H k w = some g ∧ (g, w) ∈ E) then 1 else 0 :=
        Malleable.Chain.Fav.prEvent_eq_sum _ _
    _ ≤ ∑ w, (Γ * Pr{let w' ← $ᵗ W}[(c.search H k w').isSome]) *
          Pr{let s ← sim (c.base.pk k)}[χ s = some w] := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hp : ∃ g, c.search H k w = some g ∧ (g, w) ∈ E
        · obtain ⟨g, hg, hE⟩ := hp
          have hp : ∃ g, c.search H k w = some g ∧ (g, w) ∈ E := ⟨g, hg, hE⟩
          simp only [hp, ↓reduceIte, mul_one]
          exact (hpt H k w g hg).trans (mul_le_mul' le_rfl (hmono w g hg hE))
        · simp only [hp, ↓reduceIte, mul_zero, zero_le]
    _ = Γ * Pr{let w' ← $ᵗ W}[(c.search H k w').isSome] *
          ∑ w, Pr{let s ← sim (c.base.pk k)}[χ s = some w] := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul' le_rfl hsum

end Construction
end Introspection.Script
