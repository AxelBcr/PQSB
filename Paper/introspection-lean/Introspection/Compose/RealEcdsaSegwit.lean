import Introspection.Compose.Real
import Introspection.Compose.AlphaSegwit

/-! PQSB-segwit in flight with the real builder, `α` and `Γ` discharged.

    `segwit_lock_in_flight_real_ecdsa`: `segwit_lock_in_flight_ecdsa` (`Compose/AlphaSegwit.lean`)
    for the real builder, run again until its commitments are pairwise distinct, with no cap on
    the runs (`Unbounded.rerunFuel`): PQSB-segwit in flight with the real builder and the
    selection argument proved (`segwit_lock_in_flight_real_keys`, `Compose/Real.lean`) for
    Core's ECDSA checks at the transaction digests (`segwitChecks`), the signer of Proposition 3
    (`segwitSearch`) and `ext = segwitExtAll`, with every hypothesis discharged. The bound of the
    capped builder,

      `(2^(h+1) + 1) (Qh + 1) 2^-152 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) α`,
      `α = segwitAlpha μ D`.

    `segwit_lock_in_flight_real_88`: the lock of the paper's 88-bit level, `α ≤ 2^-88.093`.

    Proof. The signer `segwitSearch` reads the builder only through its public key and its
    signing, which do not depend on the cap of the runs: `segwitConRealA` takes it at the cap `0`,
    and any cap gives the same function. So `segwitConRealA` is `poolConRealA` at the lock with
    pins (`pinsLock`, the cap counted by `arrangementCount`; the signers agree,
    `segwitSearch_eq_poolSearch`), and the theorem is the instance of
    `pool_lock_in_flight_real_ecdsa` (`Compose/PoolEcdsa.lean`) there, with the facts of the
    lock with pins (`pins_impl`, `pins_aimOk`, `pins_reads`, `pins_pads`, `pins_orderCount`).
    The signer checks its guard `SegwitKeyOk` itself (`segwitOrd`) and fails at the keys
    without it, so no fact about the keys that the builder returns is needed.

    The setting, as in `segwit_lock_in_flight_ecdsa`: the curve model `CurveData` with the
    secp256k1 constants, any key decoding, uniform and independent 256-bit digests per label;
    and as in `Compose/Real.lean`: the law of the loop is the supremum over the fuel, and the
    signer is that of Appendix F (`Compose/Segwit.lean` says where the deployed signers stand). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- `segwitConA` against the real builder: Construction 2 on `segwitChainT` with the ECDSA
    checks of `segwitChecks`, the signer `segwitSearch` (at the cap `0`; it reads no key
    generation, so every cap gives the same signer) and `ext = segwitExtAll`. -/
noncomputable abbrev segwitConRealA {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ}
    (hE : 0 < E) (hEb : E < 256 ^ 3) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (h c : ℕ) (hch : c ≤ h) (ht : 0 < h + c) (μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) :=
  segwitConReal Lw aux h c ht (segwitChecks C key h (Script.gatePc E c (List.ofFn D))) pub
    (List.ofFn D) (segwitSearch hE Lw aux 0 h c ht μ D gate) (segwitExtAll hE h c)
    (segwitSearch_sign hE hEb Lw aux 0 h c hch ht μ D gate)

/-- **PQSB-segwit in flight with the real builder, `α` and `Γ` discharged.** -/
theorem segwit_lock_in_flight_real_ecdsa {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {E h c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hh : 0 < h) (hch : c ≤ h) (hhc : h + c ≤ E) (μ : ℕ)
    (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R (Digests h) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitConRealA C key (by omega) (by omega) Lw aux h c hch (by omega) μ D gate
        pub).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT Lw aux (h + c) (by omega))
          fun p => decide (Function.Injective p))
        T (segwitFlight (segwitChecks C key h (Script.gatePc E c (List.ofFn D))) pub
          (List.ofFn D) c) adv ≤
      (2 ^ (h + 1) + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D := by
  have hE0 : 0 < E := by omega
  have hEb : E < 256 ^ 3 := by omega
  have ht : 0 < h + c := by omega
  have e : segwitConRealA C key hE0 hEb Lw aux h c hch ht μ D gate pub =
      poolConRealA C key hE0 Lw aux h c ht μ D gate (pinsLock hE0 h c pub (List.ofFn D))
        (_root_.PQSB.arrangementCount E c h) (pins_reads hE0 hEb h c hch pub (List.ofFn D)) := by
    unfold segwitConRealA poolConRealA segwitConReal lockConReal
    congr 1
    exact segwitSearch_eq_poolSearch hE0 Lw aux 0 h c ht μ D gate pub (List.ofFn D)
  rw [e]
  exact pool_lock_in_flight_real_ecdsa C hr hc key hE4 (hE.trans (by norm_num)) Lw hm aux ht
    hhc μ D hD gate _
    (pins_impl hE0 hh hch hhc
      (lt_of_le_of_lt (show E + 3 * h + 1 ≤ 441 by omega) (by norm_num)) pub _ List.length_ofFn)
    (pins_aimOk hE0 h c hch pub _) (pins_reads hE0 hEb h c hch pub _)
    (pins_pads hE0 h c hch pub _) (_root_.PQSB.arrangementCount E c h)
    (fun G Tg => (pins_orderCount hE0 h c pub _ G Tg).le) T Qc Qh adv hadv

/-- **The 88-bit lock in flight with the real builder** (`sec:segwit-inst`): 79 commitments, 9
    positions, 4 pins, the lengths `(55, 59, ..., 59)` and at most 120 arrangements give
    `α ≤ 2^-88.093`. -/
theorem segwit_lock_in_flight_real_88 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (Lw : ℕ) [NeZero (freeWidth Lw 79)]
    (hm : 2 ^ 200 ≤ freeWidth Lw 79) (aux : ProbComp (Equiv.Perm (Fin 79)))
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 79 → Bytes) M R (Digests 9) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4 (by norm_num) (by norm_num)
        120 _root_.PQSB.segwitD88 gate pub).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT Lw aux (9 + 4) (by norm_num))
          fun p => decide (Function.Injective p))
        T (segwitFlight
          (segwitChecks C key 9 (Script.gatePc 79 4 (List.ofFn _root_.PQSB.segwitD88)))
          pub (List.ofFn _root_.PQSB.segwitD88) 4) adv ≤
      (2 ^ 10 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ)) := by
  refine (segwit_lock_in_flight_real_ecdsa (E := 79) (h := 9) (c := 4) C hr hc key
    (by norm_num) (by norm_num) Lw hm aux (by norm_num) (by norm_num) (by norm_num) 120
    _root_.PQSB.segwitD88 (by decide) gate pub T Qc Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (9 + 1)) = 2 ^ 10 by norm_num]
  gcongr
  exact segwit_alpha_88

end Introspection.PQSB
