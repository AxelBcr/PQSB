import Introspection.Compose.AlphaSimFibres

/-! `Γ = 2^(h+1)` for PQSB-segwit, Proposition 3, case 1, with 256-bit digests (slice S1).

    `segwit_simulatable`: the signer `segwitSearch` is `2^(h+1)`-simulatable by a simulator
    that makes no query to `H`. With digests uniform modulo `q` the loss would be `1`
    (`pqsb-lean`'s `SimOne.realProb_eq_simProb`); a digest reduced modulo `q` has one or two
    256-bit preimages, which the simulator draws with one bit each. The loss multiplies only
    `(Qh + 1) 2^-152` in `segwit_lock_in_flight`.

    The simulator receives the commitments `p` and draws, before running (`SDraw`): an order
    `es` uniform in `segwitRel E c h μ`, for each position `ℓ` an index `u ℓ` below
    `a ℓ = 4 (L_{D ℓ - 28} - L_{D ℓ - 29})` (`Fin (a ℓ - 1 + 1)`), a residue `z₀` uniform modulo
    `q`, one lift bit `b j` for each of the `h + 1` digests, and the digests of the other
    hash-type bytes. Its tree (`drawTree`) requests the components of the selection of `es`
    (`selOf`; `SimTree.requestAll`), reads each position's scalar `s_ℓ` from its opening
    (`scalarOf`), takes `d ℓ` the `u ℓ`-th element of `accExact (D ℓ) s_ℓ` (`nth`), inverts
    `diffs` (`zRes`: `z_{ℓ+1} = z_ℓ + d ℓ / 2` modulo `q`), lifts the residue `z_j` to 256 bits
    (`liftN`: `z_j + q` when `b j` is set and it fits), and outputs `segwitFill` at these
    digests (`drawFill`). When `segwitRel` is empty it outputs the padded payload of
    `segwitExtAll_pad`.

    Proof. `requests`: `SimTree.run_requestAll` (every request of `segwitBase` is allowed, the
    components are distinct) and `segwitFill_read` at the constant order `fun _ _ => some es`.
    `dominates` (`dominates_of_fibres`): the left side and the simulator's output are counted
    over finite types, so it suffices that `out : draws → digests` lands in the successful
    digests, covers them, and has at most `2^(h+1)` draws over each digest. A key that never
    succeeds gives `0` on the left. Otherwise the key has `SegwitKeyOk` and every acceptance
    set is nonempty: the order of a draw is the one `segwitOrd` picks, since the acceptance
    sets of a position are disjoint (`drawOut_ord`); a successful digest is an output, with the
    index, the residue and the bit `q ≤ w j 1` read from it (`drawOut_surj`, `liftN_of_lt`);
    and a draw is determined by its digests and its bits, since `diffs` is injective and `nth`
    is injective on indices (`drawOut_inj`). `Within 0`: `SimTree.requestAll_within`.

    The steps are in `AlphaSimDigests.lean`, `AlphaSimDraws.lean`, `AlphaSimFibres.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ
open AlphaSim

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
  classical
  by_cases hR : (segwitRel E c h μ).Nonempty
  · have hne : Nonempty (SDraw E c h μ D) :=
      ⟨(⟨hR.choose, hR.choose_spec⟩, fun _ => ⟨0, Nat.succ_pos _⟩, 0, fun _ => false,
        ⟨fun _ _ => 0, fun _ => rfl⟩)⟩
    let _inst : SampleableType (SDraw E c h μ D) := SampleableType.ofFintype _
    refine ⟨simMain hE c h μ D gate, ⟨fun H k s hs => ?_, fun H k Ev => ?_⟩, fun p s hs => ?_⟩
    · simp only [simMain, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hs
      obtain ⟨r, rfl⟩ := hs
      exact requests_of_read hE Lw aux N h c ht (selOf hE h c r.1.1)
        (drawFill hE c h μ D gate k.2 r) (drawFill_read hE hEb c h μ hch D gate k.2 r) H k
    · exact simMain_dominates hE Lw aux N h c ht μ D gate H k Ev
    · simp only [simMain, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hs
      obtain ⟨r, rfl⟩ := hs
      exact Script.SimTree.requestAll_within _ _ _ _
  · refine ⟨fun _ => pure (Script.SimTree.requestAll (X := Point) (V := Answer)
      (segwitExtAll hE h c []).1 (h + c) id fun σ => (segwitPad h c σ, fun _ _ => 0)),
      ⟨fun H k s hs => ?_, fun H k Ev => ?_⟩, fun p s hs => ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact requests_of_read hE Lw aux N h c ht (segwitExtAll hE h c []).1
        (fun σ => (segwitPad h c σ, fun _ _ => 0)) (fun σ => segwitExtAll_pad hE hch σ) H k
    · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => ?_))
        zero_le
      have hg' : segwitSearch hE Lw aux N h c ht μ D gate H k w = some g := hg
      obtain ⟨es, hord⟩ := (segwitSearch_isSome hE Lw aux N h c ht μ D gate H k w).mp
        (by rw [hg']; rfl)
      obtain ⟨-, hes, -⟩ := segwitOrd_some hord
      exact hR ⟨es, hes⟩
    · rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact Script.SimTree.requestAll_within _ _ _ _

end Introspection.PQSB
