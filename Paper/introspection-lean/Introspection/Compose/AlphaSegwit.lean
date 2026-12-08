import Introspection.Compose.PoolEcdsa
import Introspection.Compose.PoolPins
import Introspection.Compose.AlphaNum

/-! PQSB-segwit in flight with `α` and `Γ` discharged by `pqsb-lean`.

    `segwit_lock_in_flight_ecdsa`: PQSB-segwit in flight with the selection argument proved
    (`segwit_lock_in_flight_keys`) for the lock whose signature checks are Core's ECDSA checks
    at the transaction digests (`segwitChecks`: the curve model `CurveData` of `pqsb-lean` with
    the secp256k1 constants `r`, `p - q`; the 256-bit digests of the script codes after each
    `OP_CODESEPARATOR` as the challenge, reduced modulo `q`), with the signer of Proposition 3
    (`segwitSearch`: the released orders are those of the pool rule with at most `μ`
    arrangements, the witness `segwitFill`) and `ext = segwitExtAll`. Every hypothesis is
    discharged: `henv` (`segwitChecks_keyLen`), `hs` (`segwitSearch_sign`), `hα` with
    `α = segwitAlpha μ D` (`pool_forgerBound`, `pqsb-lean`'s count of arrangements), `hΓ` with
    `Γ = 2^(h+1)` and `Qs = 0` (`pool_simulatable`, which is `segwit_simulatable` here). The
    forger wins with probability at most

      `(2^(h+1) + 1) (Qh + 1) 2^-152 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) α`,
      `α = μ ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i + (h + 1) (2^256 - q) / 2^256`.

    `segwit_lock_in_flight_88`: the lock of the paper's 88-bit level (79 commitments, 9
    positions, 4 pins, lengths `(55, 59, ..., 59)`, at most 120 arrangements): `α ≤ 2^-88.093`.

    Proof: the instance of `pool_lock_in_flight_ecdsa` (`PoolEcdsa.lean`) at the lock with pins
    (`pinsLock` at the gate lengths `List.ofFn D`, `Compose/PoolPins.lean`: `pins_impl`,
    `pins_aimOk`, `pins_reads`, `pins_pads`) with the cap counted by `arrangementCount`
    (`pins_orderCount`). `segwitConA` is that `poolConA`, since the two signers agree
    (`segwitSearch_eq_poolSearch`), and `segwitFlight` is `lockFlight` at the lock with pins
    (`segwitFlight_eq_lockFlight`); `E ≤ 110` and `c ≤ h` give the hypotheses of the general
    theorem.

    The setting: the curve is a `CurveData` of `pqsb-lean` with `r = xcoord(G/2) = rFix` and
    `c = p - q`, the SEC 2 parameters (that `q` (`secpQ`) is prime, the hypothesis of
    `CurveData`, is proved: `secp256k1_order_prime`, `Secp256k1Prime.lean`); the key decoding
    `key` is any function; the 256-bit digests of the script codes and hash types are uniform
    and independent per label (Theorem 2's random oracle `chal`), so the digests of the hash
    types other than `SIGHASH_ALL` are part of the label's challenge (the README's setting
    bullet). The signer signs only with keys that pass `SegwitKeyOk`, which every key of the
    builder does (`segwitKeyOk_of_support`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- **PQSB-segwit in flight, `α` and `Γ` discharged.** -/
theorem segwit_lock_in_flight_ecdsa {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {E N h c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (hh : 0 < h) (hch : c ≤ h)
    (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R (Digests h) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitConA C key (by omega) (by omega) Lw aux N h c hch (by omega) μ D gate
        pub).flightAdvantage T
        (segwitFlight (segwitChecks C key h (Script.gatePc E c (List.ofFn D))) pub
          (List.ofFn D) c) adv ≤
      (2 ^ (h + 1) + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D := by
  have hE0 : 0 < E := by omega
  have hEb : E < 256 ^ 3 := by omega
  have e : segwitConA C key hE0 hEb Lw aux N h c hch (by omega) μ D gate pub =
      poolConA C key hE0 Lw aux N h c (by omega) μ D gate (pinsLock hE0 h c pub (List.ofFn D))
        (_root_.PQSB.arrangementCount E c h) (pins_reads hE0 hEb h c hch pub (List.ofFn D)) := by
    unfold segwitConA poolConA segwitCon lockCon
    congr 1
    exact segwitSearch_eq_poolSearch hE0 Lw aux N h c _ μ D gate pub (List.ofFn D)
  rw [e]
  exact pool_lock_in_flight_ecdsa C hr hc key hE4 (hE.trans (by norm_num)) Lw hm aux hN
    (by omega) hhc μ D hD gate _
    (pins_impl hE0 hh hch hhc
      (lt_of_le_of_lt (show E + 3 * h + 1 ≤ 441 by omega) (by norm_num)) pub _ List.length_ofFn)
    (pins_aimOk hE0 h c hch pub _) (pins_reads hE0 hEb h c hch pub _)
    (pins_pads hE0 h c hch pub _) (_root_.PQSB.arrangementCount E c h)
    (fun G Tg => (pins_orderCount hE0 h c pub _ G Tg).le) T Qc Qh adv hadv

/-- **The 88-bit lock in flight** (`sec:segwit-inst`): 79 commitments, 9 positions, 4 pins, the
    lengths `(55, 59, ..., 59)` and at most 120 arrangements give `α ≤ 2^-88.093`. -/
theorem segwit_lock_in_flight_88 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {N : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw 79)]
    (hm : 2 ^ 200 ≤ freeWidth Lw 79) (aux : ProbComp (Equiv.Perm (Fin 79))) (hN : 1 ≤ N)
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 79 → Bytes) M R (Digests 9) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitConA C key (by norm_num) (by norm_num) Lw aux N 9 4 (by norm_num) (by norm_num)
        120 _root_.PQSB.segwitD88 gate pub).flightAdvantage T
        (segwitFlight
          (segwitChecks C key 9 (Script.gatePc 79 4 (List.ofFn _root_.PQSB.segwitD88)))
          pub (List.ofFn _root_.PQSB.segwitD88) 4) adv ≤
      (2 ^ 10 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ)) := by
  refine (segwit_lock_in_flight_ecdsa (E := 79) (h := 9) (c := 4) C hr hc key (by norm_num)
    (by norm_num) Lw hm aux hN (by norm_num) (by norm_num) (by norm_num) 120
    _root_.PQSB.segwitD88 (by decide) gate pub T Qc Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (9 + 1)) = 2 ^ 10 by norm_num]
  gcongr
  exact segwit_alpha_88

end Introspection.PQSB
