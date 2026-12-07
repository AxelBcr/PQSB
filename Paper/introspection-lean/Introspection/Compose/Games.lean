import Introspection.Compose.Basic

/-! Relations between the games.

    * `flightAdvantage_le`, `flightAdvantageJoint_le`: when every payload that the lock
      accepts under the real oracle, for a key of the support (with `ev`, for the joint form),
      verifies (its base signature is valid and the puzzle check passes), a win in flight is a
      win of Theorem 2's game, with the same adversary.
    * `flightAdvantage_le_joint`: a win in flight is a joint win with `ev`, or a key without
      `ev`. PQSB-legacy uses it for the keys that its bridge needs (no commitment reads as
      strict DER), which the capped builder misses with a small probability.
    * `Malleable.advantageJoint_le`: a joint win is a win.
    * `advantageJoint_withLeak`: the game `mUF` of `sch.withLeak leak` is the game of
      `experimentLeak`, in which the adversary receives the public key and the leak.

    Proof. `flightAdvantage_le`: both events are events of the same `c.experiment T adv`, and
    every outcome of its support has a key of `c.base.keygen H`, where `hb` holds;
    `flightWins_imp_wins` (at such a key a win in flight is a win: split on the first phase of
    the tree as `flightWins` and `wins` do, and use `hb` at the forger's transaction, since
    `verify` is `base.verify && check`) and `prEvent_mono_of_support` give the bound. The joint
    form carries `ev` along and uses `hb` under it. `flightAdvantage_le_joint`: `prEvent_mono`
    to `(win ∧ ev k) ∨ ¬ ev k`, `prEvent_or_le`, and the second event depends on the oracle and
    the key only (`OracleComp.prEvent_bind_const` for the other draws, as in
    `PQSB.prEvent_experimentLeak_key`). `advantageJoint_le`: `prEvent_mono`.
    `advantageJoint_withLeak`: `run (sch.withLeak leak) = run sch` by induction on the tree
    (`run_withLeak`, as `Malleable.run_withRetry`), so the two `wins` agree; the experiments
    agree by definition. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- At a key whose accepted payloads verify, a win in flight is a win of Theorem 2's game. -/
theorem flightWins_imp_wins {T : ℕ} (Acc : (X → V) → P → W → G → Prop) (H : X → V)
    (chal : M × R → W) (k : K) (ρs : Fin T → R) (a : Tree X V M R W G)
    (hb : ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true) :
    c.flightWins Acc H chal k ρs a → c.wins H chal k ρs a := by
  have hv : ∀ m ρ g, Acc H (c.base.pk k) (chal (m, ρ)) g →
      c.verify H chal (c.base.pk k) m ρ g = true := fun m ρ g h => by
    simpa only [verify, Bool.and_eq_true] using hb _ g h
  unfold flightWins wins
  cases a.run H chal with
  | output m ρ g => exact hv m ρ g
  | request m next => exact fun ⟨h₁, h₂⟩ => ⟨h₁, hv _ _ _ h₂⟩

variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- A win in flight is a win of Theorem 2's game when an accepted payload verifies. -/
theorem flightAdvantage_le (T : ℕ) (Acc : (X → V) → P → W → G → Prop)
    (hb : ∀ H, ∀ k ∈ support (c.base.keygen H), ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true)
    (adv : Adversary X V P M R W G) :
    c.flightAdvantage T Acc adv ≤ c.advantage T adv := by
  refine prEvent_mono_of_support _ _ _ fun w hw => ?_
  simp only [experiment, mem_support_bind_iff, mem_support_pure_iff] at hw
  obtain ⟨H, -, chal, -, k, hk, a, -, ρs, -, rfl⟩ := hw
  exact c.flightWins_imp_wins Acc H chal k ρs a (hb H k hk)

/-- `flightAdvantage_le` jointly with the event `ev` of the key, for which alone accepted
    payloads need to verify. -/
theorem flightAdvantageJoint_le (ev : K → Prop) (T : ℕ) (Acc : (X → V) → P → W → G → Prop)
    (hb : ∀ H, ∀ k ∈ support (c.base.keygen H), ev k → ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true)
    (adv : Adversary X V P M R W G) :
    c.flightAdvantageJoint ev T Acc adv ≤ c.advantageJoint ev T adv := by
  refine prEvent_mono_of_support _ _ _ fun w hw => ?_
  simp only [experiment, mem_support_bind_iff, mem_support_pure_iff] at hw
  obtain ⟨H, -, chal, -, k, hk, a, -, ρs, -, rfl⟩ := hw
  exact fun ⟨h, he⟩ => ⟨c.flightWins_imp_wins Acc H chal k ρs a (hb H k hk he) h, he⟩

/-- A win in flight is a joint win with `ev`, or a key without `ev`. -/
theorem flightAdvantage_le_joint (ev : K → Prop) (T : ℕ) (Acc : (X → V) → P → W → G → Prop)
    (adv : Adversary X V P M R W G) :
    c.flightAdvantage T Acc adv ≤ c.flightAdvantageJoint ev T Acc adv +
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ ev k] := by
  have hk : Pr{let w ← c.experiment T adv}[¬ ev w.2.2.1] =
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ ev k] := by
    simp only [experiment, prEvent_norm]
    refine Malleable.CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    rw [OracleComp.prEvent_bind_const]
    refine Malleable.CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
    rw [OracleComp.prEvent_bind_const]
    exact OracleComp.prEvent_bind_const _ _
  calc c.flightAdvantage T Acc adv
      ≤ Pr{let w ← c.experiment T adv}[
          (c.flightWins Acc w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∧ ev w.2.2.1) ∨
            ¬ ev w.2.2.1] :=
        prEvent_mono _ _ _ fun w h => by by_cases he : ev w.2.2.1 <;> simp [h, he]
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl hk.le)

end Construction
end Introspection.Script

namespace Introspection.Malleable
open OracleComp OracleSpec

variable {X V K P N S Λ : Type} {t : ℕ}

/-- A joint win is a win. -/
theorem advantageJoint_le [Fintype X] [DecidableEq X] [SampleableType V]
    (sch : Scheme X V K P N S t) (ev : K → Prop) (adv : Adversary X V P N S t) :
    advantageJoint sch ev adv ≤ advantage sch adv :=
  prEvent_mono _ _ _ fun _ h => h.1

/-- The leak changes only the public key: runs are those of `sch`. -/
theorem run_withLeak (sch : Scheme X V K P N S t) (leak : K → Λ) (H : X → V) (k : K)
    (a : Tree X V N S t) (τ : Requests N S t) :
    run (sch.withLeak leak) H k a τ = run sch H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query x next ih => simp only [run, ih]
  | request i n next ih =>
    simp only [run, ih]
    rfl

/-- `mUF` of `sch.withLeak leak` is the game in which the adversary receives the leak. -/
theorem advantageJoint_withLeak [Fintype X] [DecidableEq X] [SampleableType V]
    (sch : Scheme X V K P N S t) (leak : K → Λ) (ev : K → Prop)
    (adv : Adversary X V (P × Λ) N S t) :
    advantageJoint (sch.withLeak leak) ev adv =
      Pr{let w ← experimentLeak sch leak adv}[wins sch w.1 w.2.1 w.2.2 ∧ ev w.2.1] := by
  have hw : ∀ H k a, wins (sch.withLeak leak) H k a = wins sch H k a := fun H k a => by
    unfold wins
    rw [run_withLeak]
    rfl
  simp only [advantageJoint, hw]
  rfl

end Introspection.Malleable
