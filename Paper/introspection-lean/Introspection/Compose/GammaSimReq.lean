import Introspection.Compose.GammaSimTree

/-! The requests of the PQSB-legacy simulator (slice GSR).

    `legSim_requests`: every tree of the simulator answers exactly the components of the
    payload it outputs (the field `requests` of `Simulatable`). `legSim_within`: it makes no
    query to `H`. `legSim_simOut`: its output at the draws `z` is the witness `legacyFill` of its
    selection `legSimSel` (the scalars `off i + j_i`, the subsets of `legBuild`) with the honest
    components, and the table of `legBuild` at the scalars of the key (`legSimScal`).

    Proof. The run lemma of `SimTree.requestList` (`run_requestList`, `Compose/Sim.lean`):
    with every request allowed, the list nodup and every listed
    component unanswered, the run answers component `c` with `(n c, sign H k c (n c))`, appends
    these pairs, and leaves the other components. The first list is the scalar components of
    `legSimSel L h0 j (legDefXs L)` (entries below `S`), the second those of the final selection
    (entries at least `S`). Both selections list the openings in the same order, since the
    components' positions depend only on `|X_i| = t_i` (`legSimSel_shape`; the sets of `legCand`
    have these sizes, `LegChain`). So the two lists partition the components, the scalar pairs
    are found in the answers of the first list (`legSimSel_exists`; `lookupSel_eq`), and the
    answered requests are `full` of the payload (`legacyFill_read`, `legSelOfPick_shape`). The
    answer to `(off i + j_i, 0)` is the secret `k.1 (off i + j_i)` (`walk_zero`), so the scalars
    the tree reads are `legSimScal L k.1 j`. The tree is cut in two (`legTree`, `legTail`); the
    run of each is one lemma (`legTree_run`, `legTail_run`) for any scheme whose signing does
    not depend on the component and opens a scalar at depth 0 as its secret. `legSim_within`:
    every node is a request or `done`.

    The steps are in `GammaSimShape.lean`, `GammaSimTree.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ
open GammaSimReq

section
variable {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
  (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) (L : Script.Legacy) (hL : L.Ok)
  (h0 : 0 < L.N 0) {A : Type} (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
  (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes) (J : Fin L.K → Bytes)
  (gate : LegGate L)

theorem legSim_requests :
    ∀ H k, ∀ s ∈ support (legSim L h0 gate
        ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)),
      ∃ g w, s.run (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base H k
        Requests.empty =
          some ((g, w), (legacyConG C key L hL h0 N Lw n aux cell pub J gate).full g) := by
  intro H k s hs
  simp only [legSim, support_map, Set.mem_image] at hs
  obtain ⟨z, -, rfl⟩ := hs
  rw [legSimTree_eq]
  obtain ⟨τ', hrun, hτ', hread⟩ := legTree_run hL h0 gate
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base H k (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun i x hx => legacyBase_sign_scalar L h0 N Lw n aux cell _ H k i x hx)
    ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
    (fun i => z.1 i) (fun i => z.2.1 i) z.2.2 (fun i => legZ_lt hL z i) _ rfl
  refine ⟨_, _, hrun.trans (congrArg some (Prod.ext rfl (funext fun c => ?_)))⟩
  dsimp only
  have hfull : ∀ g, (legacyConG C key L hL h0 N Lw n aux cell pub J gate).full g c =
      some ((L.implExt h0 (Script.empty :: g)).1 c, (L.implExt h0 (Script.empty :: g)).2 c) :=
    fun g => rfl
  rw [hfull, hread, hτ' c]

theorem legSim_within : ∀ p, ∀ s ∈ support (legSim L h0 gate p), s.Within 0 := by
  intro p s hs
  simp only [legSim, support_map, Set.mem_image] at hs
  obtain ⟨z, -, rfl⟩ := hs
  rw [legSimTree_eq]
  exact legTree_within L h0 gate p _ _ _

theorem legSim_simOut (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (z : LegZ L) :
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).simOut H k
        (legSimTree L h0 gate ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
          z) =
      some (legacyFill L gate ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
          ((legTab L.K).symm (legBuild L (fun i => z.1 i) (legSimScal L k.1 fun i => z.1 i)
            (fun i => z.2.1 i) z.2.2).1)
          (legSimSel L h0 (fun i => z.1 i) (legBuild L (fun i => z.1 i)
            (legSimScal L k.1 fun i => z.1 i) (fun i => z.2.1 i) z.2.2).2)
          (fun c => (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.sign H k c
            (legSimSel L h0 (fun i => z.1 i) (legBuild L (fun i => z.1 i)
              (legSimScal L k.1 fun i => z.1 i) (fun i => z.2.1 i) z.2.2).2 c)),
        (legTab L.K).symm (legBuild L (fun i => z.1 i) (legSimScal L k.1 fun i => z.1 i)
          (fun i => z.2.1 i) z.2.2).1) := by
  obtain ⟨τ', hrun, -, -⟩ := legTree_run hL h0 gate
    (legacyConG C key L hL h0 N Lw n aux cell pub J gate).base H k (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun i x hx => legacyBase_sign_scalar L h0 N Lw n aux cell _ H k i x hx)
    ((legacyConG C key L hL h0 N Lw n aux cell pub J gate).base.pk k)
    (fun i => z.1 i) (fun i => z.2.1 i) z.2.2 (fun i => legZ_lt hL z i) _ rfl
  rw [legSimTree_eq]
  exact congrArg (Option.map Prod.fst) hrun

end

end Introspection.PQSB
