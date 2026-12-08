import Introspection.Compose.PoolSimFibres

/-! `Γ = 2^(h+1)` for a lock with a pool rule, Proposition 3, case 1, with 256-bit digests.

    `pool_simulatable`: the signer `poolSearch` of any `PoolLock` with `Reads` and `Pads` is
    `2^(h+1)`-simulatable by a simulator that makes no query to `H`. It generalizes
    `segwit_simulatable` (`AlphaSim.lean`), its instance at the lock with pins (`pinsLock`,
    `Compose/PoolPins.lean`).

    The simulator of `segwit_simulatable` with the lock's parts: it draws an order uniform in
    `poolRel L cnt μ`, an index into each position's acceptance set, the residue `z₀`, the lift
    bits and the other hash types' digests (`PDraw` with `poolRel`); requests the components of
    the order's selection (`segwitSel (ofFn es) ts`, `ts = L.aim (ofFn es)`, which `poolRel`
    makes `some`); and outputs `L.fill` at the digests it inverts (`wFrom`), which `L.ext` reads
    back (`Reads`). With an empty rule it outputs `L.pad` (`Pads`). The fibres
    (`drawOut_ord`, `drawOut_inj`, `drawOut_surj`) read the rule only through `poolOrd` and the
    disjoint acceptance sets, so they hold for any rule. The steps are in
    `AlphaSimDigests.lean`, `PoolSimDraws.lean` and `PoolSimFibres.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ
open PoolSim

/-- **`Γ = 2^(h+1)` for a lock with a pool rule**: the signer is simulatable without queries. -/
theorem pool_simulatable {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E)
    (Lw : ℕ) [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ)
    (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (L : PoolLock E h c) (cnt : Finset (Fin E) → Finset (Fin E) → ℕ)
    (hread : L.Reads hE) (hpad : L.Pads) :
    ∃ sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack
        (Digests h),
      (poolConA C key hE Lw aux N h c ht μ D gate L cnt hread).Simulatable sim
          (2 ^ (h + 1)) ∧
        ∀ p, ∀ s ∈ support (sim p), s.Within 0 := by
  classical
  have hrel : ∀ es ∈ poolRel L cnt μ, ∃ ts, L.aim (List.ofFn es) = some ts :=
    fun _ hes => aim_of_mem hes
  by_cases hR : (poolRel L cnt μ).Nonempty
  · have hne : Nonempty (PDraw (poolRel L cnt μ) D) :=
      ⟨(⟨hR.choose, hR.choose_spec⟩, fun _ => ⟨0, Nat.succ_pos _⟩, 0, fun _ => false,
        ⟨fun _ _ => 0, fun _ => rfl⟩)⟩
    let _inst : SampleableType (PDraw (poolRel L cnt μ) D) := SampleableType.ofFintype _
    refine ⟨simMain hE L (poolRel L cnt μ) D gate, ⟨fun H k s hs => ?_, fun H k Ev => ?_⟩,
      fun p s hs => ?_⟩
    · simp only [simMain, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hs
      obtain ⟨r, rfl⟩ := hs
      exact requests_of_read Lw aux N ht L.ext (selOf hE L r.1.1) (drawFill hE L D gate k.2 r)
        (drawFill_read hE L hread hrel D gate k.2 r) H k
    · exact simMain_dominates hE Lw aux N ht L _ hrel D gate H k Ev
    · simp only [simMain, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hs
      obtain ⟨r, rfl⟩ := hs
      exact Script.SimTree.requestAll_within _ _ _ _
  · refine ⟨fun _ => pure (Script.SimTree.requestAll (X := Point) (V := Answer)
      (L.ext []).1 (h + c) id fun σ => (L.pad σ, fun _ _ => 0)),
      ⟨fun H k s hs => ?_, fun H k Ev => ?_⟩, fun p s hs => ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact requests_of_read Lw aux N ht L.ext (L.ext []).1
        (fun σ => (L.pad σ, fun _ _ => 0)) (fun σ => hpad σ) H k
    · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => ?_))
        zero_le
      have hg' : poolSearch hE Lw aux N h c ht L (poolRel L cnt μ) D gate H k w = some g := hg
      obtain ⟨es, hord⟩ := (poolSearch_isSome hE Lw aux N ht L _ hrel D gate H k w).mp
        (by rw [hg']; rfl)
      obtain ⟨-, hes, -⟩ := poolOrd_some hord
      exact hR ⟨es, hes⟩
    · rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact Script.SimTree.requestAll_within _ _ _ _

end Introspection.PQSB
