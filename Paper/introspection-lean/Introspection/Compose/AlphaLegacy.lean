import Introspection.Compose.AlphaLegacyForger
import Introspection.Compose.AlphaLegacyBridge
import Introspection.Compose.AlphaLegacyKey

/-! PQSB-legacy in flight with `α` discharged by `pqsb-lean`.

    `legacy_lock_in_flight_ecdsa`: PQSB-legacy in flight (as `legacy_lock_in_flight`) for the
    lock whose checks are Core's ECDSA checks at the 256-bit transaction digests reduced modulo
    `q` (`legacyChecks`), `ext = implExt`, and any signer whose released signatures have the
    shape of the paper (`LegacyShape`). Discharged: `hbridge` (`legacy_bridge_impl`, Lemma
    impl), `henv` (`legacyChecks_coreSig`), `hα` with
    `α = ∏_i (p_{D_i} + Δ_{D_i} + 2 (2^256 - q) / 2^256)` (`legacy_forgerBound`). The forger's
    bound holds at the keys and oracles with `LegacyKeyOk`; Theorem 2 with a bad-oracle term
    (`flight_le_of_base_guard`) adds their complement, at most `legacyDelta + K · 2^-160`
    (`prob_not_legacyKeyOk_le`): `legacyDelta` is the `δ` of `legacy_lock_in_flight` (the capped
    builder keeps a commitment that reads as strict DER), `K · 2^-160` the alias fixed points
    `SHA1(C_e) = C_e`. The signer is not restricted to such keys.

    Left as a hypothesis here: `hΓ`. Proposition 3 gives `Γ = Γ_0 Γ_1 Γ_2 Γ_3` for slots with
    independent challenges. `Compose/Gamma.lean` proves it when `t_1, t_2, t_3` are pairwise
    distinct (`legacy_simulatable_distinct`, `legacy_lock_in_flight_ecdsa_distinct`); for equal
    sizes (the 124-bit layout has `t = (4, 4, 4)`) it stays a hypothesis, since two slots of
    equal size share the digest column of `V ∖ J_X`. With the 124-bit lengths
    `(56, 56, 56, 56)`, `α ≤ 2^-123.999` (`legacy_alpha_124`, `AlphaLegacyCount.lean`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- **PQSB-legacy in flight, `α` discharged.** -/
theorem legacy_lock_in_flight_ecdsa {M R A : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {N : ℕ} (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0)
    (htpos : ∀ j, 0 < L.t j) (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (hN : 7 ≤ N) (pub : Bytes)
    (J : Fin L.K → Bytes) (hJ : legacyDummyOk L J)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) →
      LegacyDigests L.K → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (L.implExt h0 (Script.empty :: g)).2 = fun i =>
        (legacyBase L N Lw n aux cell (4 + L.tsum) (by omega)).sign H k i
          ((L.implExt h0 (Script.empty :: g)).1 i))
    (hsearch : ∀ H k w g, search H k w = some g →
      LegacyShape L h0 (L.implExt h0 (Script.empty :: g)).1)
    (sim : Script.Simulator Point Answer (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes
      (4 + L.tsum) Script.Stack (LegacyDigests L.K)) (Γ : ℝ≥0∞)
    (hΓ : (legacyCon L N Lw n aux cell (4 + L.tsum) (by omega) (legacyChecks C key L J) pub J
      search (fun g => L.implExt h0 (Script.empty :: g)) hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin (L.S + L.K) → Bytes) M R (LegacyDigests L.K)
      Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyCon L N Lw n aux cell (4 + L.tsum) (by omega) (legacyChecks C key L J) pub J search
        (fun g => L.implExt h0 (Script.empty :: g)) hs).flightAdvantage T
        (legacyFlight (legacyChecks C key L J) L pub J) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * legacyAlpha L) +
        (legacyDelta L N Lw n aux cell (by omega) + (L.K : ℝ≥0∞) * (2 ^ 160)⁻¹) := by
  have ht : 0 < 4 + L.tsum := by omega
  refine ((legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
      (fun g => L.implExt h0 (Script.empty :: g)) hs).flight_le_of_base_guard
    (fun H k => LegacyKeyOk L H k)
    (fun k => ∀ e, isStrictDer ((legacyBase L N Lw n aux cell (4 + L.tsum) ht).pk k e).val =
      false) (fun _ _ hk => hk.1) _
    (Script.Construction.ofLock_accepts _ _ _ _ _ _
      (legacy_flight_valid L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J)
        Script.Impl.CoreSig (legacyChecks_coreSig C key L J)
        (fun p => ∀ e, isStrictDer (p e).val = false) pub J
        (fun g => L.implExt h0 (Script.empty :: g))
        (legacy_bridge_impl L hL h0 J fun e => (hJ.2 e).1)))
    (fun Q => ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹)
    (fun B Q hB => legacy_at_rest_script hL.SK hSK9 Lw n hm aux cell _ _ ht
      (by have := hL.t_le; have := hL.SK; omega) hN B Q hB)
    sim (legacyAlpha L) Γ
    (legacy_forgerBound C hr hc key L hL h0 htpos N Lw n aux cell ht pub J hJ search hs
      hsearch) hΓ T Qc Qh Qs hsim adv hadv).trans (add_le_add le_rfl ?_)
  exact prob_not_legacyKeyOk_le L N Lw n aux cell ht

end Introspection.PQSB
