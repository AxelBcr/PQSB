import Introspection.Compose.FavillaAbortLabel

/-! The Favilla KEY's signer that stops, step 3: the joint flight game with the stop
    (`flightAdvantageJointAbort_le`). Used by `FavillaAbort.lean`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G L α β : Type} {t : ℕ}

namespace Construction
variable (c : Construction X V K P N S t W G)
variable [DecidableEq M] [DecidableEq R]

section games
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R]
  [SampleableType W] [SampleableType R]

/-- `flightAdvantageJoint` with the signer that stops (`signAbort`): the adversary sees the
    stop, and wins on a message other than the one it had asked for. A stop counts as a
    forgery: the event is a win jointly with `ev`, or a stop. -/
noncomputable def flightAdvantageJointAbort (ab : K → W → G → Bool) (ev : K → Prop) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : P → ProbComp (AbortTree X V M R W G)) :
    ℝ≥0∞ :=
  prEvent (do
    let H ← $ᵗ (X → V)
    let chal ← $ᵗ (M × R → W)
    let k ← c.base.keygen H
    let a ← adv (c.base.pk k)
    let ρs ← $ᵗ (Fin T → R)
    pure ((c.flightWinsAbort ab Acc H chal k ρs a ∧ ev k) ∨ c.aborted ab H chal k ρs a.toTree))

/-- **The signer that stops.** A win against it, or a stop, has probability at most that of a
    win of the same adversary against the signer that never stops, plus `T·(β + Qc/|R|)`. -/
theorem flightAdvantageJointAbort_le (ab : K → W → G → Bool) (ev : K → Prop) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : P → ProbComp (AbortTree X V M R W G))
    (β : ℝ≥0∞) (hβ : ∀ H k, Pr{let w ← $ᵗ W}[c.abortsAt ab H k w] ≤ β) (Qc : ℕ)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.flightAdvantageJointAbort ab ev T Acc adv ≤
      c.flightAdvantageJoint ev T Acc (fun p => AbortTree.toTree <$> adv p) +
        T * (β + (Qc : ℝ≥0∞) / Fintype.card R) := by
  have hj : c.flightAdvantageJoint ev T Acc (fun p => AbortTree.toTree <$> adv p) =
      prEvent (do
        let H ← $ᵗ (X → V)
        let chal ← $ᵗ (M × R → W)
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let ρs ← $ᵗ (Fin T → R)
        pure (c.flightWins Acc H chal k ρs a.toTree ∧ ev k)) := by
    simp only [flightAdvantageJoint, experiment, prEvent_norm]
  have hab : prEvent (do
        let H ← $ᵗ (X → V)
        let chal ← $ᵗ (M × R → W)
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let ρs ← $ᵗ (Fin T → R)
        pure (c.aborted ab H chal k ρs a.toTree)) ≤
      T * (β + (Qc : ℝ≥0∞) / Fintype.card R) := by
    simp only [prEvent_norm]
    refine prEvent_bind_le' _ _ _ fun H _ => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.aborted ab H chal ka.1 ρs ka.2.toTree) <$>
        ($ᵗ (Fin T → R)))
    simp only [prEvent_norm] at h
    rw [h]
    refine prEvent_bind_le' _ _ _ fun k _ => prEvent_bind_le' _ _ _ fun a ha => ?_
    simpa only [prEvent_norm] using
      c.aborted_le ab H k a.toTree Qc (AbortTree.toTree_within (hadv _ a ha)) β (hβ H k) T
  have hor := prEvent_or_le
    (do
      let H ← $ᵗ (X → V)
      let chal ← $ᵗ (M × R → W)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let ρs ← $ᵗ (Fin T → R)
      pure (H, chal, k, ρs, a) : ProbComp _)
    (fun z => c.flightWins Acc z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.toTree ∧ ev z.2.2.1)
    (fun z => c.aborted ab z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.toTree)
  simp only [prEvent_norm] at hor hab
  rw [hj]
  simp only [prEvent_norm]
  refine le_trans ?_ (hor.trans (add_le_add le_rfl hab))
  unfold flightAdvantageJointAbort
  simp only [prEvent_norm]
  refine prEvent_bind_mono' _ _ _ fun H _ => prEvent_bind_mono' _ _ _ fun chal _ =>
    prEvent_bind_mono' _ _ _ fun k _ => prEvent_bind_mono' _ _ _ fun a _ =>
      prEvent_mono _ _ _ fun ρs h => ?_
  rcases h with ⟨hw, he⟩ | hs
  · rcases c.flightWinsAbort_cover ab Acc H chal k ρs a hw with hw | hs
    · exact Or.inl ⟨hw, he⟩
    · exact Or.inr hs
  · exact Or.inr hs

end games

end Construction
end Introspection.Script
