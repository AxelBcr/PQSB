import Introspection.Compose.GammaDominates
import Introspection.Compose.GammaSucc
import Introspection.Compose.GammaSimCount
import Introspection.Compose.GammaSimReq
import Introspection.Compose.GammaNum
import Introspection.Compose.AlphaLegacy

/-! PQSB-legacy in flight with `Γ` discharged, for pairwise distinct subset sizes.

    `legacy_simulatable_distinct` (Proposition `prop:sim`, "the factors of the slots
    multiply"): when `t_1, t_2, t_3` are positive and pairwise distinct, the signer
    `legacySearch` of PQSB-legacy is `legacyGamma L`-simulatable by a simulator without queries
    to `H` (`legSim`), where `legacyGamma L = ∏_i N_i θ'_i / θ_i` is the product of the factors of
    the four slots. With digests uniform modulo `q` each factor would be Proposition 3's
    `N (1 - (1 - a/q)^m) / (1 - (1 - N a/q)^m)` (slot 0: `m = 1`, factor `1`); with the 256-bit
    digests of Core it is `N (2^(256m) - (q - a)^m) / (2^(256m) - (2^256 - N a)^m)`.

    The independence used. The digests of a spend form a table indexed by (separators, deleted
    dummies, hash type). Slot `i` reads only its block: slot 0 the digests of `Scr` and `V`,
    slot `i ≥ 1` the digest of `Y_i` and those of `V ∖ J_X` for `|X| = t_i`. When the `t_i` are
    positive and pairwise distinct the blocks are pairwise disjoint; then (a) the
    success of slots `0..i-1` and the entries they take do not read block `i`, and block `i`
    succeeds with probability at least `θ_i` whatever entries `T` (with `|T| = G_i`) were taken
    (`legacy_succ_ge`, from `card_and_local_ge`), and (b) the simulator can write each block from
    its own draw without overwriting another (`legSim_count`). Slots of equal size share the
    digests `V ∖ J_X` of the common size: a subset that slot `i` rejected is tried again by
    slot `j` at the challenge shifted by `2 (z(Y_j) - z(Y_i))`, so for equal sizes neither (a)
    nor (b) is available.

    `legacy_lock_in_flight_ecdsa_distinct`: `legacy_lock_in_flight_ecdsa` for this signer, `hΓ`
    discharged (`Qs = 0`): the forger wins with probability at most
    `(Γ + 1) (Qh + 1) 2^-150 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) α + δ + K 2^-160`.
    `legacy_lock_in_flight_ecdsa_140`: the 140-bit layout (`(3, 4, 5)`): `Γ ≤ 1.3`,
    `α ≤ 2^-139.999`.

    The setting: that of `legacy_lock_in_flight_ecdsa` (the curve model, whose `q` is prime by
    `secp256k1_order_prime`, any key decoding, uniform independent 256-bit digests per label,
    the capped builder's `δ`). The signer signs only with keys that pass `LegacySignOk`
    (scalar secrets that are openings, acceptance sets of a vector of equal size and pairwise
    disjoint: the hypothesis of Proposition 3), which every key of the builder does when its
    cells are those of `legacy_four.py` (`legacySignOk_of_support`, `GammaKey.lean`); its search
    order over subsets is `legRank`, and the witness items that the extraction does not read are
    any function `gate`. The remaining hypothesis: `Γ` for equal subset sizes (the 92- to
    132-bit layouts, `t = (4, 4, 4)`; `legacy_lock_in_flight_ecdsa` keeps `hΓ`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- `Γ ∏ θ_i = ∏ N_i θ'_i`. -/
theorem legacyGamma_mul (L : Script.Legacy) (hL : L.Ok) (hD : ∀ i, 29 ≤ L.D i) :
    legacyGamma L * ∏ i, legTheta L i = ∏ i, legThetaSim L i := by
  rw [legacyGamma, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    ENNReal.div_mul_cancel (legTheta_ne_zero L hL hD i) (legTheta_ne_top L i)

/-- **The factors of the slots multiply** (Proposition `prop:sim`), for pairwise distinct subset
    sizes: the PQSB-legacy signer is `legacyGamma L`-simulatable without queries to `H`. -/
theorem legacy_simulatable_distinct {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt)
    (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) (htpos : ∀ j, 0 < L.t j)
    (hdist : Function.Injective L.t) (hD : ∀ i, 29 ≤ L.D i) {A : Type} (N Lw : ℕ)
    (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes) (J : Fin L.K → Bytes)
    (gate : LegGate L) :
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).Simulatable (legSim L h0 gate)
        (legacyGamma L) ∧
      ∀ p, ∀ s ∈ support (legSim L h0 gate p), s.Within 0 := by
  refine ⟨Script.Construction.simulatable_of_pointwise _ _ _
    (legSim_requests C key L hL h0 N Lw n aux cell pub J gate) fun H k w g hg => ?_,
    legSim_within L h0 gate⟩
  -- the round at `w`: a key with `LegacySignOk` and the pick `r`
  have hg' : (legacySel L h0 k w).map (fun m => legacyFill L gate k.2 w m fun i =>
      (legacyBase L N Lw n aux cell (4 + L.tsum) (by omega)).sign H k i (m i)) = some g := hg
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hg'
  unfold legacySel at hm
  split_ifs at hm with hx
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hm
  -- the success of a round
  have hiso : ∀ w', ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).search H k
      w').isSome = (legacyPick L (legSets L k.1) (legTab L.K w')).isSome := fun w' => by
    show ((legacySel L h0 k w').map _).isSome = _
    rw [Option.isSome_map]
    unfold legacySel
    simp only [hx, ↓reduceIte, Option.isSome_map]
  have hsucc := legacy_succ_ge L htpos hdist k.1 hx
  simp only [← hiso] at hsucc
  -- the simulator's mass on the outcome
  have hsim : Pr{let z ← $ᵗ (LegZ L)}[legBuild L (fun i => z.1 i)
        (legSimScal L k.1 fun i => z.1 i) (fun i => z.2.1 i) z.2.2 = (legTab L.K w, r.2) ∧
        (fun i : Fin 4 => L.off i + (z.1 i : ℕ)) = r.1] ≤
      Pr{let s ← legSim L h0 gate
          ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)}[
        (legacyConG C key L hL h0 N Lw n aux cell pub J gate).simOut H k s =
          some (legacyFill L gate k.2 w (legSelOfPick L h0 r) (fun i =>
            (legacyBase L N Lw n aux cell (4 + L.tsum) (by omega)).sign H k i
              (legSelOfPick L h0 r i)), w)] := by
    rw [legSim, prEvent_map]
    refine prEvent_mono _ _ _ fun z hz => ?_
    obtain ⟨h1, h2⟩ := hz
    have hsel : legSimSel L h0 (fun i => (z.1 i : ℕ)) r.2 = legSelOfPick L h0 r := by
      simp only [legSimSel, h2, Prod.mk.eta]
    rw [legSim_simOut C key L hL h0 N Lw n aux cell pub J gate H k z, h1]
    simp only [hsel, Equiv.symm_apply_apply]
    rfl
  calc Pr{let w' ← $ᵗ (LegacyDigests L.K)}[w' = w]
      ≤ (∏ i, legThetaSim L i) * _ := legSim_count L htpos hdist k.1 hx w r hr
    _ = legacyGamma L * (∏ i, legTheta L i) * _ := by rw [legacyGamma_mul L hL hD]
    _ ≤ _ := by gcongr

/-- **PQSB-legacy in flight, `α` and `Γ` discharged**, for pairwise distinct subset sizes. -/
theorem legacy_lock_in_flight_ecdsa_distinct {M R A : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {N : ℕ} (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0)
    (htpos : ∀ j, 0 < L.t j) (hdist : Function.Injective L.t) (hD : ∀ i, 29 ≤ L.D i)
    (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (hN : 7 ≤ N) (pub : Bytes) (J : Fin L.K → Bytes)
    (hJ : legacyDummyOk L J) (gate : LegGate L) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin (L.S + L.K) → Bytes) M R (LegacyDigests L.K)
      Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).flightAdvantage T
        (legacyFlight (legacyChecks C key L J) L pub J) adv ≤
      (legacyGamma L + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * legacyAlpha L) +
        (legacyDelta L N Lw n aux cell (by omega) + (L.K : ℝ≥0∞) * (2 ^ 160)⁻¹) := by
  obtain ⟨hΓ, hsim⟩ :=
    legacy_simulatable_distinct C key L hL h0 htpos hdist hD N Lw n aux cell pub J gate
  refine (legacy_lock_in_flight_ecdsa C hr hc key L hL h0 htpos hSK9 Lw n hm aux cell hN pub J
    hJ (legacySearch L h0 N Lw n aux cell gate) (legacySearch_sign L hL h0 N Lw n aux cell gate)
    (legacySearch_shape L hL h0 N Lw n aux cell gate) (legSim L h0 gate) (legacyGamma L) hΓ
    T Qc Qh 0 hsim adv hadv).trans (le_of_eq ?_)
  simp only [Nat.add_zero, add_mul, one_mul]

/-- **The 140-bit PQSB-legacy lock in flight** (`legacy_four.LEVELS[140]`, subset sizes
    `(3, 4, 5)`): `Γ ≤ 1.3`, `α ≤ 2^-139.999`. -/
theorem legacy_lock_in_flight_ecdsa_140 {M R A : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {N : ℕ} (Lw : ℕ) (n : Fin legacy140.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin legacy140.S) → Fin (n j)) (hN : 7 ≤ N)
    (pub : Bytes) (J : Fin legacy140.K → Bytes) (hJ : legacyDummyOk legacy140 J)
    (gate : LegGate legacy140) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin (legacy140.S + legacy140.K) → Bytes) M R
      (LegacyDigests legacy140.K) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyConG C key legacy140 legacy140_ok (by decide) N Lw n aux cell pub J
        gate).flightAdvantage T (legacyFlight (legacyChecks C key legacy140 J) legacy140 pub J)
        adv ≤
      (13 / 10 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
          (Qc + 1) * (2 : ℝ≥0∞) ^ (-(139999 / 1000 : ℝ))) +
        (legacyDelta legacy140 N Lw n aux cell (by omega) + 230 * (2 ^ 160)⁻¹) := by
  refine (legacy_lock_in_flight_ecdsa_distinct C hr hc key legacy140 legacy140_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) Lw n hm aux cell hN pub J hJ
    gate T Qc Qh adv hadv).trans ?_
  gcongr
  · exact legacy_gamma_140
  · exact legacy_alpha_140
  · exact le_of_eq rfl

end Introspection.PQSB
