import Introspection.Compose.FavillaAbortStrategy

/-! The Favilla KEY's signer that stops, step 2: identical until the stop
    (`flightWinsAbort_cover`) and the probability of a stop at a fresh label (`abortsFresh_le`,
    `aborted_le`). Used by `FavillaAbort.lean`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G L α β : Type} {t : ℕ}

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- **Identical until the stop.** A win against the signer that stops is a win of the same
    adversary against the signer that never stops, or the stop. -/
theorem flightWinsAbort_cover (ab : K → W → G → Bool) (Acc : (X → V) → P → W → G → Prop)
    (H : X → V) (chal : M × R → W) (k : K) {T : ℕ} (ρs : Fin T → R)
    (a : AbortTree X V M R W G) (h : c.flightWinsAbort ab Acc H chal k ρs a) :
    c.flightWins Acc H chal k ρs a.toTree ∨ c.aborted ab H chal k ρs a.toTree := by
  unfold flightWinsAbort at h
  unfold flightWins aborted AbortTree.toTree
  rw [Strategy.run_mapOut]
  cases hp : a.run H chal with
  | output m ρ g =>
    rw [hp] at h
    exact Or.inl h
  | request m next =>
    rw [hp] at h
    simp only [AbortMove.toMove, sign]
    cases hr : c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j))) with
    | none =>
      simp only [signAbort, hr] at h
      exact Or.inl h
    | some x =>
      obtain ⟨ρ, g, w⟩ := x
      by_cases hab : ab k w g = true
      · exact Or.inr ⟨ρ, g, w, rfl, hab⟩
      · simp only [signAbort, hr, hab, Bool.false_eq_true, ↓reduceIte] at h
        exact Or.inl h

/-- The released round is one of the rounds: a stop is a stop at the label of some round. -/
theorem aborted_label (ab : K → W → G → Bool) (H : X → V) (chal : M × R → W) (k : K) {T : ℕ}
    (ρs : Fin T → R) (a : Tree X V M R W G) (h : c.aborted ab H chal k ρs a) :
    ∃ j, c.abortsLabel ab H k a chal (ρs j) := by
  unfold aborted at h
  unfold abortsLabel
  cases hp : a.run H chal with
  | output m ρ g => rw [hp] at h; exact h.elim
  | request m next =>
    rw [hp] at h
    obtain ⟨ρ, g, w, hr, hab⟩ := h
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (c.rounds_mem H k _ ρ g w hr)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    exact ⟨j, g, c.rounds_search H k _ _ g _ hr, hab⟩

/-- For a fixed table, the first phase queried the label of a uniform nonce with probability
    at most `Qc/|R|`. -/
theorem labelHit_le [Fintype R] [SampleableType R] (H : X → V) (a : Tree X V M R W G)
    (chal : M × R → W) (Qc : ℕ) (ha : a.Within Qc) :
    Pr{let ρ ← $ᵗ R}[labelHit H a chal ρ] ≤ (Qc : ℝ≥0∞) / Fintype.card R := by
  obtain ⟨q', hq, -⟩ := Strategy.within_run Move.Within H chal a Qc ha
  refine le_trans (prEvent_mono _ _ (fun ρ => ρ ∈ (a.labels H chal).map Prod.snd)
    fun ρ h => ?_) ((SampleableType.prEvent_uniformSample_mem_le _).trans ?_)
  · unfold labelHit at h
    cases hp : a.run H chal with
    | output m ρ' g => rw [hp] at h; exact h.elim
    | request m next =>
      rw [hp] at h
      obtain ⟨l, hl, rfl⟩ := h
      exact List.mem_map.mpr ⟨_, hl, rfl⟩
  · gcongr
    simp only [List.length_map]
    exact_mod_cast (show (a.labels H chal).length ≤ Qc by omega)

variable [DecidableEq M] [DecidableEq R]

/-- At a fixed nonce `ρ`, the signer stops at a label that the first phase did not query
    with probability at most that of a uniform challenge: exchange the table at that label
    with a fresh challenge (`exchange` with one round). -/
theorem abortsFresh_le [Fintype M] [Fintype R] [SampleableType W] (ab : K → W → G → Bool)
    (H : X → V) (k : K) (a : Tree X V M R W G) (ρ : R) :
    Pr{let chal ← $ᵗ (M × R → W)}[c.abortsFresh ab H k a chal ρ] ≤
      Pr{let w ← $ᵗ W}[c.abortsAt ab H k w] := by
  classical
  let ρs : Fin 1 → R := fun _ => ρ
  have hinj : Function.Injective ρs := fun i j _ => Subsingleton.elim i j
  have hb : Function.Bijective (Function.uncurry fun (chal : M × R → W) (ws : Fin 1 → W) =>
      exchange H a ρs (chal, ws)) := exchange_bijective H a ρs
  rw [← SampleableType.prEvent_uniformSample_fst (β := Fin 1 → W)
    (fun chal => c.abortsFresh ab H k a chal ρ),
    ← SampleableType.prEvent_uniformSample_pair_of_bijective hb
      (fun z => c.abortsFresh ab H k a z.1 ρ)]
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin 1 → W)}[c.abortsAt ab H k (ws 0)] := by
      refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ws hF => ?_
      unfold abortsFresh at hF
      cases hp : a.run H chal with
      | output m ρ' g =>
        have e : exchange H a ρs (chal, ws) = (chal, ws) := by simp only [exchange, hp]
        rw [e, hp] at hF
        exact hF.elim
      | request m next =>
        by_cases hg : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j)
        · have e : exchange H a ρs (chal, ws) =
              (Function.extend (fun j => (m, ρs j)) ws chal, fun j => chal (m, ρs j)) := by
            simp only [exchange, hp, ite_eq_left hg]
          set chal' := Function.extend (fun j => (m, ρs j)) ws chal with hchal'
          have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
            Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hg.2 l hl j hj.symm)
          obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
          rw [e] at hF
          simp only [hrun, hp] at hF
          have hw : chal' (m, ρ) = ws 0 :=
            (show Function.Injective fun j : Fin 1 => (m, ρs j) from
              fun i j _ => Subsingleton.elim i j).extend_apply ws chal 0
          rw [← hw]
          exact hF.2
        · have e : exchange H a ρs (chal, ws) = (chal, ws) := by
            simp only [exchange, hp, ite_eq_right hg]
          rw [e, hp] at hF
          exact absurd ⟨hinj, fun l hl j => hF.1 l hl⟩ hg
    _ ≤ Pr{let ws ← $ᵗ (Fin 1 → W)}[c.abortsAt ab H k (ws 0)] := by
      rw [pr_swap]
      exact pr_drop_le _ _ _
    _ ≤ _ := prEvent_uniformTable_cell_le 0 _ _ fun ws => by simp

/-- **The stop.** For a fixed oracle, key and adversary tree with at most `Qc` queries to
    `chal`, the signer stops with probability at most `T·(β + Qc/|R|)`, when the search
    succeeds at a uniform challenge with a payload at which it stops with probability at most
    `β`. -/
theorem aborted_le [Fintype M] [Fintype R] [SampleableType W] [SampleableType R]
    (ab : K → W → G → Bool) (H : X → V) (k : K) (a : Tree X V M R W G) (Qc : ℕ)
    (ha : a.Within Qc) (β : ℝ≥0∞) (hβ : Pr{let w ← $ᵗ W}[c.abortsAt ab H k w] ≤ β) (T : ℕ) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[c.aborted ab H chal k ρs a] ≤
      T * (β + (Qc : ℝ≥0∞) / Fintype.card R) := by
  have hround (j : Fin T) :
      Pr{let z ← (do let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); pure (chal, ρs))}[
        c.abortsLabel ab H k a z.1 (z.2 j)] ≤ β + (Qc : ℝ≥0∞) / Fintype.card R := by
    simp only [prEvent_norm]
    calc
      _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[c.abortsLabel ab H k a chal ρ] :=
        prEvent_bind_mono' _ _ _ fun chal _ => by
          simpa only [prEvent_norm] using prEvent_uniformTable_cell_le j
            (fun ρs => c.abortsLabel ab H k a chal (ρs j)) _ fun ρs => by simp
      _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[
            c.abortsFresh ab H k a chal ρ ∨ labelHit H a chal ρ] := by
        refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρ h => ?_
        unfold abortsLabel at h
        unfold abortsFresh labelHit
        cases hp : a.run H chal with
        | output m ρ' g => rw [hp] at h; exact h.elim
        | request m next =>
          rw [hp] at h
          by_cases hl : ∀ l ∈ a.labels H chal, l ≠ (m, ρ)
          · exact Or.inl ⟨hl, h⟩
          · simp only [not_forall, not_not, exists_prop] at hl
            exact Or.inr hl
      _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[c.abortsFresh ab H k a chal ρ] +
          Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[labelHit H a chal ρ] := by
        have h := prEvent_or_le
          (do let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; pure (chal, ρ) : ProbComp _)
          (fun z => c.abortsFresh ab H k a z.1 z.2) (fun z => labelHit H a z.1 z.2)
        simpa only [prEvent_norm] using h
      _ ≤ _ := by
        gcongr
        · rw [pr_swap]
          exact prEvent_bind_le' _ _ _ fun ρ _ => (c.abortsFresh_le ab H k a ρ).trans hβ
        · exact prEvent_bind_le' _ _ _ fun chal _ => labelHit_le H a chal Qc ha
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[
          ∃ j, c.abortsLabel ab H k a chal (ρs j)] :=
      prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρs h =>
        c.aborted_label ab H chal k ρs a h
    _ ≤ _ := by
      have h := prEvent_exists_le_card_mul
        (do let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); pure (chal, ρs) : ProbComp _)
        (fun j z => c.abortsLabel ab H k a z.1 (z.2 j)) hround
      simpa only [prEvent_norm, Fintype.card_fin] using h

end Construction
end Introspection.Script
