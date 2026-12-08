import Introspection.Compose.Generic
import Introspection.Compose.Valid

/-! PQSB-legacy in flight: Theorem 2 composed with `legacy_at_rest_script` and the lock
    script.

    The game is that of `Compose/Segwit.lean` against the bare scriptPubKey of PQSB-legacy
    (`Script.legacyLock`), with the co-signature on top of the stack that the scriptSig leaves
    (`legacyFlight`). The base scheme is the one of `legacy_at_rest_script` (`legacyBase`), in
    which the pair `(e, Σ)` with `SHA1(Σ) = C_e` opens a list entry: the scalar checks of
    repetitions 1 to 3 accept it.

    `legacy_lock_in_flight`: for a layout `L` with `9 ≤ S + K ≤ 400` entries, the cells and
    the cap `N ≥ 7` of `legacy_at_rest_script`, `t ≤ 2^10` components (the openings of the
    four repetitions), any search whose payload carries the honest openings (`hs`), and any
    challenge structure `chk` whose signature checks satisfy `EnvOk`, the forger wins with
    probability at most
    `Γ·(Qh + Qs + 1)·2^-150 + (Qh + 1)·2^-150 + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α + δ`,
    where `δ` is the probability that the builder returns a key without `KeyOk`.

    Hypotheses of this theorem, and where they are discharged:
    * `hbridge : LegacyBridge L EnvOk KeyOk J t ext`: Lemma impl for every repetition
      (`legacy_bridge`, `PQSB/LockAtRestImpl.lean`: `EnvOk := Script.Impl.CoreSig`, strict DER
      signatures and Core's key encodings; `KeyOk p := ∀ e, isStrictDer (p e).val = false`;
      layouts with `L.Ok` and dummies `J` not 20 bytes long; `ext g := implExt (empty :: g)`,
      `t = 4 + L.tsum`). The reverse pair is excluded under these hypotheses, so the alias
      stays `legacyAlias`;
    * `δ`: with the cap, a key whose draws of a secret were all refused keeps its last draw,
      whose commitment may read as strict DER (at most about `2^-175`, `exhausted_le`); the
      real builder (no cap) never returns such a key;
    * `hα : ForgerBound α`: the puzzle half of the four slots (`pqsb-lean`,
      `legacy_target_124` and the counting of Section `sec:legacy-alpha`;
      `legacy_lock_in_flight_ecdsa`, `Compose/AlphaLegacy.lean`);
    * `hΓ : Simulatable sim Γ`: Proposition sim for slot 0 and the three subset slots, and the
      product of their factors (`legacy_lock_in_flight_ecdsa_distinct`, `Compose/Gamma.lean`,
      when `t_1, t_2, t_3` are pairwise distinct; for equal sizes, as in the 124-bit layout,
      it stays a hypothesis).

    The signer is that of the paper's Appendix F, as in `Compose/Segwit.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- Construction 2 on PQSB-legacy: the base scheme `legacyBase` with `t` components, the lock
    in flight as the check, the signer's search `search`, and `ext`. -/
noncomputable abbrev legacyCon {W A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (t : ℕ) (ht : 0 < t) (chk : Checks W) (pub : Bytes) (J : Fin L.K → Bytes)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) → W →
      Option Script.Stack)
    (ext : Script.Stack → (Fin t → Sel (L.S + L.K)) × (Fin t → Bytes))
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (legacyBase L N Lw n aux cell t ht).sign H k i ((ext g).1 i)) :=
  Script.Construction.ofLock (legacyBase L N Lw n aux cell t ht) (legacyFlight chk L pub J)
    search ext hs

/-- PQSB-legacy in flight: Theorem 2 with `legacy_at_rest_script` for both base
    adversaries. -/
theorem legacy_lock_in_flight {W M R A : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] {N : ℕ} (L : Script.Legacy)
    (hSK : L.S + L.K ≤ 400) (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (hN : 7 ≤ N) (t : ℕ)
    (ht : 0 < t) (ht10 : t ≤ 2 ^ 10) (chk : Checks W) (EnvOk : Script.Env → Prop)
    (henv : ∀ H w, EnvOk (chk.env H w)) (KeyOk : (Fin (L.S + L.K) → Bytes) → Prop)
    (pub : Bytes) (J : Fin L.K → Bytes)
    (ext : Script.Stack → (Fin t → Sel (L.S + L.K)) × (Fin t → Bytes))
    (hbridge : LegacyBridge L EnvOk KeyOk J t ext)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) → W →
      Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (legacyBase L N Lw n aux cell t ht).sign H k i ((ext g).1 i))
    (sim : Script.Simulator Point Answer (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes t
      Script.Stack W)
    (α Γ : ℝ≥0∞)
    (hα : (legacyCon L N Lw n aux cell t ht chk pub J search ext hs).ForgerBound α)
    (hΓ : (legacyCon L N Lw n aux cell t ht chk pub J search ext hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin (L.S + L.K) → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyCon L N Lw n aux cell t ht chk pub J search ext hs).flightAdvantage T
        (legacyFlight chk L pub J) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
        Pr{let H ← $ᵗ (Point → Answer); let k ← (legacyBase L N Lw n aux cell t ht).keygen H}[
          ¬ KeyOk ((legacyBase L N Lw n aux cell t ht).pk k)] :=
  (legacyCon L N Lw n aux cell t ht chk pub J search ext hs).flight_le_of_base_split
    (fun k => KeyOk ((legacyBase L N Lw n aux cell t ht).pk k)) _
    (Script.Construction.ofLock_accepts _ _ _ _ _ _
      (legacy_flight_valid L N Lw n aux cell t ht chk EnvOk henv KeyOk pub J ext hbridge))
    (fun Q => ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹)
    (fun B Q hB => legacy_at_rest_script hSK hSK9 Lw n hm aux cell _ _ ht ht10 hN B Q hB)
    sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv

end Introspection.PQSB
