import Introspection.Compose.PoolFlight
import Introspection.Compose.PoolForger
import Introspection.Compose.PoolSim

/-! A lock with a pool rule in flight with `α` and `Γ` discharged, for the capped and the real
    builders.

    * `pool_lock_in_flight_ecdsa`: `lock_in_flight` (the bridge from `Impl`, `pool_bridge`) for
      a `PoolLock` whose signature checks are Core's ECDSA checks at the transaction digests
      (`segwitChecks` from `L.g0`), with the signer of Proposition 3 (`poolSearch`, the orders
      of `poolRel L cnt μ`, the witness `L.fill`) and `ext = L.ext`: `henv`
      (`segwitChecks_keyLen`), `hs` (`poolSearch_sign`), `hα` with `α = segwitAlpha μ D`
      (`pool_forgerBound`), `hΓ` with `Γ = 2^(h+1)` and `Qs = 0` (`pool_simulatable`). The
      forger wins with probability at most

        `(2^(h+1) + 1) (Qh + 1) 2^-152 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) α`.

    * `pool_lock_in_flight_real_ecdsa`: the same for the real builder (`lock_in_flight_real`;
      the signer reads no key generation, `simulatable_of_congr`).

    For `4 ≤ E ≤ 126` commitments, cells whose free parts hold at least `2^200` scalars, `h + c ≤
    E`, lengths `D i ≤ 59`, a lock with `Impl` at the lengths `List.ofFn D`, `AimOk`, `Reads`,
    `Pads`, and a count `cnt` at least the orders a forger can use. The setting is that of
    `segwit_lock_in_flight_ecdsa` (`Compose/AlphaSegwit.lean`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- **A lock with a pool rule in flight, `α` and `Γ` discharged.** -/
theorem pool_lock_in_flight_ecdsa {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {E N h c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (ht : 0 < h + c) (hhc : h + c ≤ E)
    (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (L : PoolLock E h c) (hL : L.Impl (by omega) (List.ofFn D))
    (haim : L.AimOk) (hread : L.Reads (by omega)) (hpad : L.Pads)
    (cnt : Finset (Fin E) → Finset (Fin E) → ℕ) (hcnt : ∀ G Tg, orderCount L G Tg ≤ cnt G Tg)
    (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R (Digests h) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (poolConA C key (by omega) Lw aux N h c ht μ D gate L cnt hread).flightAdvantage T
        (lockFlight (segwitChecks C key h L.g0) L.lock) adv ≤
      (2 ^ (h + 1) + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D := by
  have hE0 : 0 < E := by omega
  obtain ⟨sim, hΓ, hsim⟩ := pool_simulatable C key hE0 Lw aux N h c ht μ D gate L cnt hread hpad
  refine (lock_in_flight hE4 hE Lw hm aux hN ht (by omega) (segwitChecks C key h L.g0)
    (fun env => Script.KeyLen env.sigOk) (fun _ w => segwitChecks_keyLen C key h L.g0 w) L.lock
    L.ext (pool_bridge hE0 L _ hL) (poolSearch hE0 Lw aux N h c ht L (poolRel L cnt μ) D gate)
    (poolSearch_sign hE0 Lw aux N h c ht L hread (poolRel L cnt μ) D gate) sim _ _
    (pool_forgerBound C hr hc key hE0 Lw aux N h c ht μ D hD gate L hL haim hread cnt hcnt) hΓ
    T Qc Qh 0 hsim adv hadv).trans (le_of_eq ?_)
  simp only [Nat.add_zero, add_mul, one_mul]

/-- **A lock with a pool rule in flight with the real builder, `α` and `Γ` discharged.** -/
theorem pool_lock_in_flight_real_ecdsa {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {E h c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (ht : 0 < h + c) (hhc : h + c ≤ E)
    (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (L : PoolLock E h c) (hL : L.Impl (by omega) (List.ofFn D))
    (haim : L.AimOk) (hread : L.Reads (by omega)) (hpad : L.Pads)
    (cnt : Finset (Fin E) → Finset (Fin E) → ℕ) (hcnt : ∀ G Tg, orderCount L G Tg ≤ cnt G Tg)
    (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R (Digests h) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (poolConRealA C key (by omega) Lw aux h c ht μ D gate L cnt hread).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT Lw aux (h + c) ht)
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key h L.g0) L.lock) adv ≤
      (2 ^ (h + 1) + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D := by
  have hE0 : 0 < E := by omega
  obtain ⟨sim, hΓ, hsim⟩ := pool_simulatable C key hE0 Lw aux 0 h c ht μ D gate L cnt hread hpad
  refine (lock_in_flight_real hE4 hE Lw hm aux ht (by omega) (segwitChecks C key h L.g0)
    (fun env => Script.KeyLen env.sigOk) (fun _ w => segwitChecks_keyLen C key h L.g0 w) L.lock
    L.ext (pool_bridge hE0 L _ hL) (poolSearch hE0 Lw aux 0 h c ht L (poolRel L cnt μ) D gate)
    (poolSearch_sign hE0 Lw aux 0 h c ht L hread (poolRel L cnt μ) D gate) sim
    (segwitAlpha μ D) (2 ^ (h + 1))
    (pool_forgerBound C hr hc key hE0 Lw aux 0 h c ht μ D hD gate L hL haim hread cnt hcnt)
    (Script.Construction.simulatable_of_congr
      (poolConA C key hE0 Lw aux 0 h c ht μ D gate L cnt hread)
      (poolConRealA C key hE0 Lw aux h c ht μ D gate L cnt hread) rfl (fun _ => rfl) rfl rfl
      rfl hΓ)
    T Qc Qh 0 hsim adv hadv).trans (le_of_eq ?_)
  simp only [Nat.add_zero, add_mul, one_mul]

end Introspection.PQSB
