import Introspection.Compose.PoolSim
import Introspection.Compose.PoolPins

/-! `Γ = 2^(h+1)` for PQSB-segwit, Proposition 3, case 1, with 256-bit digests (slice S1).

    `segwit_simulatable`: the signer `segwitSearch` is `2^(h+1)`-simulatable by a simulator
    that makes no query to `H`. With digests uniform modulo `q` the loss would be `1`
    (`pqsb-lean`'s `SimOne.realProb_eq_simProb`); a digest reduced modulo `q` has one or two
    256-bit preimages, which the simulator draws with one bit each. The loss multiplies only
    `(Qh + 1) 2^-152` in `segwit_lock_in_flight`.

    Proof: the instance of `pool_simulatable` (`PoolSim.lean`) at the lock with pins
    (`pinsLock` at the gate lengths `List.ofFn D`, `Compose/PoolPins.lean`) with the cap counted
    by `arrangementCount`, so that its rule `poolRel` is `segwitRel` (`segwitRel_eq_poolRel`),
    `Reads` is `pins_reads` and `Pads` is `pins_pads`. `segwitConA` is that `poolConA` up to its
    signer, which is the same function (`segwitSearch_eq_poolSearch`), and simulatability reads
    nothing else that differs (`simulatable_of_congr`). The simulator draws an order uniform in
    `segwitRel E c h μ`, an index into each position's acceptance set, a residue `z₀` modulo
    `q`, one lift bit for each of the `h + 1` digests and the other hash types' digests, and
    outputs `segwitFill` at the digests it inverts; when `segwitRel` is empty it outputs the
    padded payload of `segwitExtAll_pad`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- **`Γ = 2^(h+1)` for PQSB-segwit**: the signer is simulatable without queries. -/
theorem segwit_simulatable {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ}
    (hE : 0 < E) (hEb : E < 256 ^ 3) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (hch : c ≤ h) (ht : 0 < h + c) (μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) :
    ∃ sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack
        (Digests h),
      (segwitConA C key hE hEb Lw aux N h c hch ht μ D gate pub).Simulatable sim
          (2 ^ (h + 1)) ∧
        ∀ p, ∀ s ∈ support (sim p), s.Within 0 := by
  have hread := pins_reads hE hEb h c hch pub (List.ofFn D)
  obtain ⟨sim, hsim, hw⟩ := pool_simulatable C key hE Lw aux N h c ht μ D gate
    (pinsLock hE h c pub (List.ofFn D)) (_root_.PQSB.arrangementCount E c h) hread
    (pins_pads hE h c hch pub _)
  exact ⟨sim, Script.Construction.simulatable_of_congr
    (poolConA C key hE Lw aux N h c ht μ D gate (pinsLock hE h c pub (List.ofFn D))
      (_root_.PQSB.arrangementCount E c h) hread)
    (segwitConA C key hE hEb Lw aux N h c hch ht μ D gate pub)
    (segwitSearch_eq_poolSearch hE Lw aux N h c ht μ D gate pub _) (fun _ => rfl) rfl rfl rfl
    hsim, hw⟩

end Introspection.PQSB
