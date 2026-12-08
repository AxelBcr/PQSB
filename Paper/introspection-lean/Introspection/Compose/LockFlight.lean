import Introspection.Compose.Generic
import Introspection.Compose.LockBasic

/-! A lock in flight, for any lock script: Theorem 2 composed with `segwit_at_rest_wide` and the
    lock (`lockFlight`, `lockCon`).

    * `lock_in_flight`: for `4 ≤ E ≤ 126` commitments (`segwit_at_rest_wide`), `t ≤ 2^10`
      components, any lock whose accepted witnesses give a valid opening of each component
      (`LockBridge`), any search `search` whose payload carries the honest openings (`hs`), and
      any challenge structure `chk`, the forger wins with probability at most
      `Γ·(Qh + Qs + 1)·2^-152 + (Qh + 1)·2^-152 + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α`.

    The hypotheses `hα : ForgerBound α` (the puzzle half) and `hΓ : Simulatable sim Γ`
    (Proposition sim) are those of Theorem 2 for `lockCon`; `pool_lock_in_flight_ecdsa`
    (`Compose/PoolEcdsa.lean`) discharges them for a `PoolLock`, of which the lock with pins
    and the lock with tags are instances. The lock with pins in flight is the instance
    `segwit_lock_in_flight` (`Compose/Segwit.lean`); the builder run again until its
    commitments are pairwise distinct, with no cap, is `lock_in_flight_real`
    (`Compose/LockReal.lean`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- A lock in flight: Theorem 2 with `segwit_at_rest_wide` for both base adversaries. -/
theorem lock_in_flight {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] {E N t : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10)
    (chk : Checks W) (EnvOk : Script.Env → Prop) (henv : ∀ H w, EnvOk (chk.env H w))
    (lock : (Fin E → Bytes) → List Script.Op)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (hbridge : LockBridge EnvOk E t lock ext)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitBase Lw aux N t ht).sign H k i ((ext g).1 i))
    (sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes t Script.Stack W)
    (α Γ : ℝ≥0∞) (hα : (lockCon Lw aux N t ht chk lock search ext hs).ForgerBound α)
    (hΓ : (lockCon Lw aux N t ht chk lock search ext hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (lockCon Lw aux N t ht chk lock search ext hs).flightAdvantage T (lockFlight chk lock) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  (lockCon Lw aux N t ht chk lock search ext hs).flight_le_of_base _
    (fun H k hk => Script.Construction.ofLock_accepts _ _ _ _ _ (fun _ => True)
      (fun H k hk _ => lock_flight_valid Lw aux N t ht chk EnvOk henv lock ext hbridge H k hk)
      H k hk trivial)
    (fun Q => ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹)
    (fun B Q hB => segwit_at_rest_wide hE4 hE Lw hm aux _ _ ht ht10 hN B Q hB)
    sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv

end Introspection.PQSB
