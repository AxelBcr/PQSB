import Introspection.Compose.Real
import Introspection.Compose.Gamma

/-! PQSB-legacy in flight with the real builder, `α` discharged, and `Γ` for pairwise distinct
    subset sizes.

    * `flight_joint_le_of_base_guard` (generic): `flight_le_of_base_guard` (`AlphaGuard.lean`)
      jointly with an event `ev` of the key: with the forger's bound for the signer that refuses
      the oracles and keys outside `good`, the bound gains the probability of a key with `ev` at
      an oracle and key outside `good`.
    * `legacy_lock_in_flight_real_ecdsa`: `legacy_lock_in_flight_ecdsa` (`AlphaLegacy.lean`) for the
      real builder, each secret drawn again until its commitment neither reads as strict DER nor
      repeats an earlier one, with no cap on the draws (`Unbounded.redrawFuel`), `Γ` a hypothesis.
      The forger wins with probability at most
      `Γ (Qh + Qs + 1) 2^-150 + (Qh + 1) 2^-150 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) α +
      K 2^-160`, `α = legacyAlpha L`: the bound of the capped builder without its term `δ`, as in
      `legacy_lock_in_flight_real`. The alias term `K 2^-160` stays.
    * `legacy_lock_in_flight_real_ecdsa_distinct`: the signer `legacySearch`, `Γ = legacyGamma L`
      (`legacy_simulatable_distinct`), for pairwise distinct subset sizes:
      `(Γ + 1) (Qh + 1) 2^-150 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) α + K 2^-160`.
    * `legacy_lock_in_flight_real_ecdsa_140`: the 140-bit layout (`(3, 4, 5)`): `Γ ≤ 1.3`,
      `α ≤ 2^-139.999`, `K = 230`.

    Proof. For each fuel `N ≥ 7`, a win against the real builder is a win, jointly with
    `KeyOk k := ∀ e, isStrictDer (k.2 e) = false`, against the capped construction with the same
    draws (`flightAdvantageOpt_redrawFuel_le`), as in `legacy_lock_in_flight_real`: the real
    builder never returns a commitment that reads as strict DER. A joint win is a joint win
    against the signer guarded by `LegacyKeyOk`, or a key with `KeyOk` at an oracle without
    `LegacyKeyOk` (`flight_joint_le_of_base_guard`). The guarded signer has
    `ForgerBound (legacyAlpha L)` (`legacy_forgerBound`), the base bound is
    `legacy_at_rest_script`, and `Γ` passes from the real construction to the capped one
    (`simulatable_of_congr`) and to its guard (`simulatable_guard`). Under `KeyOk`, `LegacyKeyOk`
    fails only at an alias fixed point `SHA1(C_e) = C_e`, since every scalar secret of the builder
    is an opening (`legacy_scalar_of_support`); that has probability at most `K 2^-160`
    (`legacy_alias_le`, `prob_keyOk_not_legacyKeyOk_le`). The signer `legacySearch` reads the
    builder only through its public key and its signing, which do not depend on the cap:
    `legacyConRealG` takes it at the cap `0`, and any cap gives the same function.

    Hypotheses that remain: those of `legacy_lock_in_flight_ecdsa` without the capped builder's
    `δ` (the curve model, any key decoding, uniform and independent 256-bit digests per label),
    and what `Compose/Real.lean` leaves outside the model (the law of the loop is the supremum
    over the fuel; one loop per secret against the list budget of `legacy_four.py`; the cell
    shuffles drawn before the secrets). Not covered, as with the cap: equal subset sizes for
    `Γ` (the 92- to 132-bit layouts, `t = (4, 4, 4)`). -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

namespace Construction
variable (c : Construction X V K P N S t W G)
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- **Theorem 2 with a bad-oracle term, jointly with an event of the key**, in flight:
    `flight_joint_le_of_base` with the forger's bound for the signer that refuses the oracles
    and keys outside `good`, and the probability of a key with `ev` outside `good` added. -/
theorem flight_joint_le_of_base_guard (good : (X → V) → K → Prop) (ev : K → Prop)
    (Acc : (X → V) → P → W → G → Prop)
    (hb : ∀ H, ∀ k ∈ support (c.base.keygen H), ev k → ∀ w g, Acc H (c.base.pk k) w g →
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.check (c.base.pk k) w g = true)
    (f : ℕ → ℝ≥0∞)
    (hbase : ∀ (B : Malleable.Adversary X V P N S t) (Q : ℕ),
      (∀ p, ∀ b ∈ support (B p), b.Within Q) → Malleable.advantageJoint c.base ev B ≤ f Q)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : (c.guard good).ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc Qh Qs : ℕ)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    c.flightAdvantageJoint ev T Acc adv ≤ Γ * f (Qh + Qs) + f Qh +
      (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[ev k ∧ ¬ good H k] := by
  have hsplit : c.flightAdvantageJoint ev T Acc adv ≤
      (c.guard good).flightAdvantageJoint ev T Acc adv +
        Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[ev k ∧ ¬ good H k] :=
    calc c.flightAdvantageJoint ev T Acc adv
        ≤ Pr{let w ← c.experiment T adv}[
            ((c.guard good).flightWins Acc w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∧
              ev w.2.2.1) ∨ (ev w.2.2.1 ∧ ¬ good w.1 w.2.2.1)] :=
          prEvent_mono _ _ _ fun w h => by
            by_cases hg : good w.1 w.2.2.1
            · exact Or.inl ⟨(c.flightWins_guard good Acc _ _ _ _ _ hg).mpr h.1, h.2⟩
            · exact Or.inr ⟨h.2, hg⟩
      _ ≤ _ := (prEvent_or_le _ _ _).trans
          (add_le_add le_rfl (c.prEvent_experiment_key T adv fun H k => ev k ∧ ¬ good H k).le)
  refine hsplit.trans (add_le_add ?_ le_rfl)
  refine ((c.guard good).flight_joint_le_of_base ev Acc hb f hbase sim α Γ hα
    (c.simulatable_guard good sim Γ hΓ) T Qc Qh Qs hsim adv hadv).trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_right zero_le (prEvent_le_one _)

end Construction
end Introspection.Script

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- A key of the capped builder whose commitments do not read as strict DER, at an oracle
    without `LegacyKeyOk`: an alias fixed point (its scalar secrets are openings,
    `legacy_scalar_of_support`), at most `K 2^-160` (`legacy_alias_le`). -/
theorem prob_keyOk_not_legacyKeyOk_le {A : Type} (L : Script.Legacy) (N Lw : ℕ)
    (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (ht : 0 < 4 + L.tsum) :
    Pr{let H ← $ᵗ (Point → Answer);
        let k ← (legacyBase L N Lw n aux cell (4 + L.tsum) ht).keygen H}[
      (∀ e, isStrictDer ((legacyBase L N Lw n aux cell (4 + L.tsum) ht).pk k e).val = false) ∧
        ¬ LegacyKeyOk L H k] ≤ (L.K : ℝ≥0∞) * (2 ^ 160)⁻¹ := by
  refine (CommitReveal.prEvent_bind_mono _ _ _ fun H _ => prEvent_mono_of_support _ _
    (fun k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) =>
      ∃ e : Fin (L.S + L.K), L.S ≤ (e : ℕ) ∧
        AliasOpen (legacyLen L.S L.K) (legacyAlias L.S L.K) H k.2 (e, 3)
          (walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H e 0 3 (k.1 e)))
    fun k hk h => ?_).trans ?_
  · by_contra hn
    exact h.2 ⟨h.1, legacy_scalar_of_support L N Lw n aux cell _ ht H k hk,
      fun e he ha => hn ⟨e, he, ha⟩⟩
  · exact legacy_alias_le L N Lw n aux cell _ ht

/-- **PQSB-legacy in flight with the real builder, `α` discharged**: no term `δ`, the alias
    term `K 2^-160` kept. -/
theorem legacy_lock_in_flight_real_ecdsa {M R A : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0)
    (htpos : ∀ j, 0 < L.t j) (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes)
    (J : Fin L.K → Bytes) (hJ : legacyDummyOk L J)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) →
      LegacyDigests L.K → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (L.implExt h0 (Script.empty :: g)).2 = fun i =>
        (legacyChainT L Lw n aux cell (4 + L.tsum) (by omega)).sign H k i
          ((L.implExt h0 (Script.empty :: g)).1 i))
    (hsearch : ∀ H k w g, search H k w = some g →
      LegacyShape L h0 (L.implExt h0 (Script.empty :: g)).1)
    (sim : Script.Simulator Point Answer (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes
      (4 + L.tsum) Script.Stack (LegacyDigests L.K)) (Γ : ℝ≥0∞)
    (hΓ : (legacyConReal L Lw n aux cell (4 + L.tsum) (by omega) (legacyChecks C key L J) pub J
      search (fun g => L.implExt h0 (Script.empty :: g)) hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin (L.S + L.K) → Bytes) M R (LegacyDigests L.K)
      Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyConReal L Lw n aux cell (4 + L.tsum) (by omega) (legacyChecks C key L J) pub J search
        (fun g => L.implExt h0 (Script.empty :: g)) hs).flightAdvantageReal
        (Unbounded.redrawFuel (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell))
        T (legacyFlight (legacyChecks C key L J) L pub J) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * legacyAlpha L) +
        (L.K : ℝ≥0∞) * (2 ^ 160)⁻¹ := by
  have ht : 0 < 4 + L.tsum := by omega
  refine Script.Construction.flightAdvantageReal_le _ (fun N H G =>
    Unbounded.redrawFuel_mono (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
      (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell) N H G) T _ adv 7 fun N hN => ?_
  have hs' : ∀ H k w g, search H k w = some g →
      (L.implExt h0 (Script.empty :: g)).2 = fun i =>
        (legacyBase L N Lw n aux cell (4 + L.tsum) ht).sign H k i
          ((L.implExt h0 (Script.empty :: g)).1 i) := hs
  have hev : ∀ H (x : Fin ((L.S + L.K) * (N + 1)) → Bytes),
      ¬ Redraw.Exhausted Dset (Redraw.comOf (legacyLen L.S L.K)
        (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H x) →
      (fun k => ∀ e, isStrictDer (((legacyBase L N Lw n aux cell (4 + L.tsum) ht).pk k)
        e).val = false)
        (Redraw.deployedKey (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset H x) := fun H x hX e =>
    Script.not_der_of_not_mem_Dset (Script.legacy_pkOf_length H _ e) fun hD =>
      (Redraw.accepts_sel Dset _ hX).2 e (Or.inl hD)
  refine (Script.Construction.flightAdvantageOpt_redrawFuel_le
    (legacyConReal L Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
      (fun g => L.implExt h0 (Script.empty :: g)) hs)
    (legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
      (fun g => L.implExt h0 (Script.empty :: g)) hs') rfl (fun _ => rfl)
    (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) Dset aux
    (legacyF Lw n cell) N (fun _ => rfl)
    (fun k => ∀ e, isStrictDer (((legacyBase L N Lw n aux cell (4 + L.tsum) ht).pk k)
      e).val = false)
    hev T (legacyFlight (legacyChecks C key L J) L pub J) adv).trans ?_
  refine ((legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
      (fun g => L.implExt h0 (Script.empty :: g)) hs').flight_joint_le_of_base_guard
    (fun H k => LegacyKeyOk L H k)
    (fun k => ∀ e, isStrictDer (((legacyBase L N Lw n aux cell (4 + L.tsum) ht).pk k)
      e).val = false)
    (legacyFlight (legacyChecks C key L J) L pub J)
    (Script.Construction.ofLock_accepts _ _ _ _ _ _
      (legacy_flight_valid L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J)
        Script.Impl.CoreSig (legacyChecks_coreSig C key L J)
        (fun p => ∀ e, isStrictDer (p e).val = false) pub J
        (fun g => L.implExt h0 (Script.empty :: g))
        (legacy_bridge_impl L hL h0 J fun e => (hJ.2 e).1)))
    (fun Q => ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹)
    (fun B Q hB => (Malleable.advantageJoint_le _ _ B).trans
      (legacy_at_rest_script hL.SK hSK9 Lw n hm aux cell _ _ ht
        (by have := hL.t_le; have := hL.SK; omega) hN B Q hB))
    sim (legacyAlpha L) Γ
    (legacy_forgerBound C hr hc key L hL h0 htpos N Lw n aux cell ht pub J hJ search hs'
      hsearch)
    (Script.Construction.simulatable_of_congr
      (legacyConReal L Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
        (fun g => L.implExt h0 (Script.empty :: g)) hs)
      (legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
        (fun g => L.implExt h0 (Script.empty :: g)) hs') rfl (fun _ => rfl) rfl rfl rfl hΓ)
    T Qc Qh Qs hsim adv hadv).trans (add_le_add le_rfl ?_)
  exact prob_keyOk_not_legacyKeyOk_le L N Lw n aux cell ht

/-- `legacyConG` against the real builder: Construction 2 on `legacyChainT` with the ECDSA
    checks of `legacyChecks`, the signer `legacySearch` (at the cap `0`; it reads no key
    generation, so every cap gives the same signer) and `ext g = implExt (empty :: g)`. -/
noncomputable abbrev legacyConRealG {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt)
    (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) {A : Type} (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (pub : Bytes) (J : Fin L.K → Bytes) (gate : LegGate L) :=
  legacyConReal L Lw n aux cell (4 + L.tsum) (by omega) (legacyChecks C key L J) pub J
    (legacySearch L h0 0 Lw n aux cell gate) (fun g => L.implExt h0 (Script.empty :: g))
    (legacySearch_sign L hL h0 0 Lw n aux cell gate)

/-- **PQSB-legacy in flight with the real builder, `α` and `Γ` discharged**, for pairwise
    distinct subset sizes. -/
theorem legacy_lock_in_flight_real_ecdsa_distinct {M R A : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0)
    (htpos : ∀ j, 0 < L.t j) (hdist : Function.Injective L.t) (hD : ∀ i, 29 ≤ L.D i)
    (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes) (J : Fin L.K → Bytes)
    (hJ : legacyDummyOk L J) (gate : LegGate L) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin (L.S + L.K) → Bytes) M R (LegacyDigests L.K)
      Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyConRealG C key L hL h0 Lw n aux cell pub J gate).flightAdvantageReal
        (Unbounded.redrawFuel (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell))
        T (legacyFlight (legacyChecks C key L J) L pub J) adv ≤
      (legacyGamma L + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * legacyAlpha L) +
        (L.K : ℝ≥0∞) * (2 ^ 160)⁻¹ := by
  obtain ⟨hΓ, hsim⟩ :=
    legacy_simulatable_distinct C key L hL h0 htpos hdist hD 0 Lw n aux cell pub J gate
  refine (legacy_lock_in_flight_real_ecdsa C hr hc key L hL h0 htpos hSK9 Lw n hm aux cell pub J
    hJ (legacySearch L h0 0 Lw n aux cell gate) (legacySearch_sign L hL h0 0 Lw n aux cell gate)
    (legacySearch_shape L hL h0 0 Lw n aux cell gate) (legSim L h0 gate) (legacyGamma L)
    (Script.Construction.simulatable_of_congr
      (legacyConG C key L hL h0 0 Lw n aux cell pub J gate)
      (legacyConRealG C key L hL h0 Lw n aux cell pub J gate) rfl (fun _ => rfl) rfl rfl rfl hΓ)
    T Qc Qh 0 hsim adv hadv).trans (le_of_eq ?_)
  simp only [Nat.add_zero, add_mul, one_mul]

/-- **The 140-bit PQSB-legacy lock in flight with the real builder** (`legacy_four.LEVELS[140]`,
    subset sizes `(3, 4, 5)`): `Γ ≤ 1.3`, `α ≤ 2^-139.999`. -/
theorem legacy_lock_in_flight_real_ecdsa_140 {M R A : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (Lw : ℕ) (n : Fin legacy140.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin legacy140.S) → Fin (n j))
    (pub : Bytes) (J : Fin legacy140.K → Bytes) (hJ : legacyDummyOk legacy140 J)
    (gate : LegGate legacy140) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin (legacy140.S + legacy140.K) → Bytes) M R
      (LegacyDigests legacy140.K) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyConRealG C key legacy140 legacy140_ok (by decide) Lw n aux cell pub J
        gate).flightAdvantageReal
        (Unbounded.redrawFuel (legacyLen legacy140.S legacy140.K)
          (enc (legacyTag legacy140.S legacy140.K)) (dec (legacyTag legacy140.S legacy140.K))
          Dset aux (legacyF Lw n cell))
        T (legacyFlight (legacyChecks C key legacy140 J) legacy140 pub J) adv ≤
      (13 / 10 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
          (Qc + 1) * (2 : ℝ≥0∞) ^ (-(139999 / 1000 : ℝ))) +
        230 * (2 ^ 160)⁻¹ := by
  refine (legacy_lock_in_flight_real_ecdsa_distinct C hr hc key legacy140 legacy140_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) Lw n hm aux cell pub J hJ
    gate T Qc Qh adv hadv).trans ?_
  gcongr
  · exact legacy_gamma_140
  · exact legacy_alpha_140
  · exact le_of_eq rfl

end Introspection.PQSB
