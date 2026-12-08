import Introspection.Compose.GammaSimShape

/-! The requests of the PQSB-legacy simulator, step 2: the tree of the simulator and its
    first and second requests (`legTree_run`, `legTail_run`, `legTree_within`). Used by
    `GammaSimReq.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

namespace GammaSimReq

/-! ## The tree -/

/-- The base scheme of PQSB-legacy with `4 + tsum` components, and its keys. -/
private abbrev LegScheme (L : Script.Legacy) :=
  Scheme Point Answer ((Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes))
    (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes (4 + L.tsum)

private abbrev LegKey (L : Script.Legacy) := (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)

/-- The components whose entry in the selection `n` is a scalar entry. -/
private def scalarComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    List (Fin (4 + L.tsum)) :=
  (List.finRange (4 + L.tsum)).filter fun c => ((n c).1 : ℕ) < L.S

/-- The components whose entry in the selection `n` is a list entry. -/
private def listComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    List (Fin (4 + L.tsum)) :=
  (List.finRange (4 + L.tsum)).filter fun c => L.S ≤ ((n c).1 : ℕ)

private theorem mem_scalarComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (c : Fin (4 + L.tsum)) : c ∈ scalarComps L n ↔ ((n c).1 : ℕ) < L.S := by
  simp [scalarComps]

private theorem mem_listComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (c : Fin (4 + L.tsum)) : c ∈ listComps L n ↔ L.S ≤ ((n c).1 : ℕ) := by
  simp [listComps]

private theorem nodup_scalarComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    (scalarComps L n).Nodup :=
  (List.nodup_finRange _).filter _

private theorem nodup_listComps (L : Script.Legacy) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    (listComps L n).Nodup :=
  (List.nodup_finRange _).filter _

/-- The scalars that the simulator reads from the answers `acc` of its first requests. -/
private noncomputable def legScalIn (L : Script.Legacy) (h0 : 0 < L.N 0) (j : Fin 4 → ℕ)
    (acc : List (Sel (L.S + L.K) × Bytes)) : Fin 4 → ZMod qS :=
  fun i => (((scalarOf (Script.lookupSel acc (L.toSel h0 (L.off i + j i, 0))
    Script.empty)).getD 0 : ℕ) : ZMod qS)

/-- The second half of the tree: request the list openings of the selection of `b`, then output
    the witness with the table of `b`. -/
noncomputable def legTail (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j : Fin 4 → ℕ)
    (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K)))
    (acc : List (Sel (L.S + L.K) × Bytes)) :
    Script.SimTree Point Answer (Sel (L.S + L.K)) Bytes (4 + L.tsum)
      (Script.Stack × LegacyDigests L.K) :=
  Script.SimTree.requestList (legSimSel L h0 j b.2) (listComps L (legSimSel L h0 j b.2)) acc
    fun acc' => .done (legacyFill L gate p ((legTab L.K).symm b.1) (legSimSel L h0 j b.2)
      (fun c => Script.lookupSel acc' (legSimSel L h0 j b.2 c) Script.empty),
      (legTab L.K).symm b.1)

/-- `legSimTree` at the draws `j`, `u`, `f₀`. -/
noncomputable def legTree (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256)) :
    Script.SimTree Point Answer (Sel (L.S + L.K)) Bytes (4 + L.tsum)
      (Script.Stack × LegacyDigests L.K) :=
  Script.SimTree.requestList (legSimSel L h0 j (legDefXs L))
    (scalarComps L (legSimSel L h0 j (legDefXs L))) []
    fun acc => legTail L h0 gate p j (legBuild L j (legScalIn L h0 j acc) u f₀) acc

theorem legSimTree_eq (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (z : LegZ L) :
    legSimTree L h0 gate p z =
      legTree L h0 gate p (fun i => z.1 i) (fun i => z.2.1 i) z.2.2 := rfl

private theorem legTail_within (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j : Fin 4 → ℕ)
    (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K)))
    (acc : List (Sel (L.S + L.K) × Bytes)) : (legTail L h0 gate p j b acc).Within 0 :=
  Script.SimTree.requestList_within _ 0 _ _ _ fun _ => .done _ _

theorem legTree_within (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (j u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256)) :
    (legTree L h0 gate p j u f₀).Within 0 :=
  Script.SimTree.requestList_within _ 0 _ _ _ fun acc => legTail_within L h0 gate p j _ acc

/-! ### The first requests -/

/-- The answers to the first requests: the scalar openings of the selection `n`. -/
private def headAcc {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) : List (Sel (L.S + L.K) × Bytes) :=
  (scalarComps L n).map fun c => (n c, sch.sign H k c (n c))

/-- The requests answered by then. -/
private def headReq {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) : Requests (Sel (L.S + L.K)) Bytes (4 + L.tsum) :=
  fun i => if i ∈ scalarComps L n then some (n i, sch.sign H k i (n i)) else Requests.empty i

private theorem run_head {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer)
    (k : LegKey L) (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (f : List (Sel (L.S + L.K) × Bytes) →
      Script.SimTree Point Answer (Sel (L.S + L.K)) Bytes (4 + L.tsum)
        (Script.Stack × LegacyDigests L.K)) :
    (Script.SimTree.requestList n (scalarComps L n) [] f).run sch H k Requests.empty =
      (f (headAcc sch H k n)).run sch H k (headReq sch H k n) := by
  have h := Script.SimTree.run_requestList sch H k hallowed n (scalarComps L n) [] f
    Requests.empty (nodup_scalarComps L n) (fun _ _ => rfl)
  rw [List.nil_append] at h
  exact h

private theorem head_facts {L : Script.Legacy} (sch : LegScheme L) (H : Point → Answer)
    (k : LegKey L) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    (∀ q ∈ headAcc sch H k n, ∃ c, q.2 = sch.sign H k c q.1) ∧
    (∀ c, ((n c).1 : ℕ) < L.S → headReq sch H k n c = some (n c, sch.sign H k c (n c)) ∧
      n c ∈ (headAcc sch H k n).map Prod.fst) ∧
    (∀ c, L.S ≤ ((n c).1 : ℕ) → headReq sch H k n c = none) := by
  refine ⟨fun q hq => ?_, fun c hc => ⟨?_, ?_⟩, fun c hc => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨c, rfl⟩
  · have hmem : c ∈ scalarComps L n := (mem_scalarComps L n c).2 hc
    simp [headReq, hmem]
  · exact List.mem_map.mpr ⟨(n c, sch.sign H k c (n c)),
      List.mem_map.mpr ⟨c, (mem_scalarComps L n c).2 hc, rfl⟩, rfl⟩
  · have hmem : c ∉ scalarComps L n :=
      fun h => absurd ((mem_scalarComps L n c).1 h) (not_lt.mpr hc)
    simp [headReq, hmem, Requests.empty]

/-! ### The second requests -/

/-- The second half of the run, for any selection `nn` of the right shape: the pairs of the first
    requests are those of `n₁` at its scalar entries, and `nn` has the same scalar entries; the
    list openings are requested now, every component is answered with the honest opening, the
    payload carries these answers, and the extraction reads them back. -/
private theorem run_tail {L : Script.Legacy} (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (hsign : ∀ i i' m, sch.sign H k i m = sch.sign H k i' m)
    (p : Fin (L.S + L.K) → Bytes) (w : LegacyDigests L.K)
    (nn n₁ : Fin (4 + L.tsum) → Sel (L.S + L.K)) (hnn : LegacyShape L h0 nn)
    (hshape : ∀ c, (((nn c).1 : ℕ) < L.S ∧ nn c = n₁ c) ∨
      (L.S ≤ ((nn c).1 : ℕ) ∧ L.S ≤ ((n₁ c).1 : ℕ)))
    (acc : List (Sel (L.S + L.K) × Bytes)) (τ : Requests (Sel (L.S + L.K)) Bytes (4 + L.tsum))
    (H1 : ∀ q ∈ acc, ∃ c, q.2 = sch.sign H k c q.1)
    (H2 : ∀ c, ((n₁ c).1 : ℕ) < L.S →
      τ c = some (n₁ c, sch.sign H k c (n₁ c)) ∧ n₁ c ∈ acc.map Prod.fst)
    (H3 : ∀ c, L.S ≤ ((n₁ c).1 : ℕ) → τ c = none) :
    ∃ τ', (Script.SimTree.requestList nn (listComps L nn) acc fun acc' =>
        Script.SimTree.done (legacyFill L gate p w nn
          (fun c => Script.lookupSel acc' (nn c) Script.empty), w)).run sch H k τ =
        some ((legacyFill L gate p w nn (fun c => sch.sign H k c (nn c)), w), τ') ∧
      (∀ c, τ' c = some (nn c, sch.sign H k c (nn c))) ∧
      L.implExt h0 (Script.empty :: legacyFill L gate p w nn
        (fun c => sch.sign H k c (nn c))) = (nn, fun c => sch.sign H k c (nn c)) := by
  have hnone : ∀ c ∈ listComps L nn, τ c = none := fun c hc => by
    have hc2 := (mem_listComps L nn c).1 hc
    rcases hshape c with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 (not_lt.mpr hc2)
    · exact H3 c h2
  rw [Script.SimTree.run_requestList sch H k hallowed nn (listComps L nn) acc _ τ
    (nodup_listComps L nn) hnone]
  have hσ : ∀ c, Script.lookupSel (acc ++ (listComps L nn).map fun c =>
      (nn c, sch.sign H k c (nn c))) (nn c) Script.empty = sch.sign H k c (nn c) := fun c => by
    refine Script.lookupSel_eq _ _ _ _ (fun q hq hqx => ?_) ?_
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨c', hc'⟩ := H1 q hq
        rw [hc', hqx]
        exact hsign _ _ _
      · obtain ⟨c', -, rfl⟩ := List.mem_map.mp hq
        have h : nn c' = nn c := hqx
        show sch.sign H k c' (nn c') = _
        rw [h]
        exact hsign _ _ _
    · by_cases hc : c ∈ listComps L nn
      · exact List.mem_map.mpr ⟨(nn c, sch.sign H k c (nn c)),
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)), rfl⟩
      · rcases hshape c with ⟨h1, h2⟩ | ⟨h1, -⟩
        · obtain ⟨-, hm⟩ := H2 c (h2 ▸ h1)
          rw [← h2] at hm
          obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨q, List.mem_append.mpr (Or.inl hq), hqe⟩
        · exact absurd ((mem_listComps L nn c).2 h1) hc
  have hfun : (fun c => Script.lookupSel (acc ++ (listComps L nn).map fun c =>
      (nn c, sch.sign H k c (nn c))) (nn c) Script.empty) =
        fun c => sch.sign H k c (nn c) := funext hσ
  refine ⟨fun i => if i ∈ listComps L nn then some (nn i, sch.sign H k i (nn i)) else τ i,
    ?_, fun c => ?_, legacyFill_read L hL h0 gate p w nn hnn _⟩
  · exact congrArg (fun σ => some ((legacyFill L gate p w nn σ, w),
      fun i => if i ∈ listComps L nn then some (nn i, sch.sign H k i (nn i)) else τ i)) hfun
  · show (if c ∈ listComps L nn then some (nn c, sch.sign H k c (nn c)) else τ c) = _
    by_cases hc : c ∈ listComps L nn
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      rcases hshape c with ⟨h1, h2⟩ | ⟨h1, -⟩
      · obtain ⟨h3, -⟩ := H2 c (h2 ▸ h1)
        rw [h3, h2]
      · exact absurd ((mem_listComps L nn c).2 h1) hc

/-- The second half of the run of the tree. -/
theorem legTail_run {L : Script.Legacy} (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (hsign : ∀ i i' m, sch.sign H k i m = sch.sign H k i' m)
    (p : Fin (L.S + L.K) → Bytes) (j : Fin 4 → ℕ) (hj : ∀ i, j i < L.N i)
    (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K))) (hb : LegChain L b.2)
    (acc : List (Sel (L.S + L.K) × Bytes)) (τ : Requests (Sel (L.S + L.K)) Bytes (4 + L.tsum))
    (H1 : ∀ q ∈ acc, ∃ c, q.2 = sch.sign H k c q.1)
    (H2 : ∀ c, ((legSimSel L h0 j (legDefXs L) c).1 : ℕ) < L.S →
      τ c = some (legSimSel L h0 j (legDefXs L) c,
        sch.sign H k c (legSimSel L h0 j (legDefXs L) c)) ∧
      legSimSel L h0 j (legDefXs L) c ∈ acc.map Prod.fst)
    (H3 : ∀ c, L.S ≤ ((legSimSel L h0 j (legDefXs L) c).1 : ℕ) → τ c = none) :
    ∃ τ', (legTail L h0 gate p j b acc).run sch H k τ =
        some ((legacyFill L gate p ((legTab L.K).symm b.1) (legSimSel L h0 j b.2)
          (fun c => sch.sign H k c (legSimSel L h0 j b.2 c)), (legTab L.K).symm b.1), τ') ∧
      (∀ c, τ' c = some (legSimSel L h0 j b.2 c, sch.sign H k c (legSimSel L h0 j b.2 c))) ∧
      L.implExt h0 (Script.empty :: legacyFill L gate p ((legTab L.K).symm b.1)
        (legSimSel L h0 j b.2) (fun c => sch.sign H k c (legSimSel L h0 j b.2 c))) =
        (legSimSel L h0 j b.2, fun c => sch.sign H k c (legSimSel L h0 j b.2 c)) := by
  obtain ⟨hcard, hdisj⟩ := hb.card
  obtain ⟨hcard₁, -⟩ := (legChain_default hL).card
  have hjS : ∀ i : Fin 4, L.off i + j i < L.S := fun i => off_add_lt_S i (hj i)
  have he0 : (fun i : Fin 4 => L.off i + j i) 0 < L.N 0 := by
    have h := hj 0
    have o0 : L.off 0 = 0 := rfl
    show L.off 0 + j 0 < L.N 0
    omega
  have he : ∀ jj : Fin 3, (fun i : Fin 4 => L.off i + j i) jj.succ ∈
      L.vecs ((jj : ℕ) + 1) ((jj : ℕ) + 2) := fun jj => mem_vecs_pick jj.succ (hj jj.succ)
  have hread : LegacyShape L h0 (legSimSel L h0 j b.2) :=
    legSelOfPick_shape L h0 (fun i => L.off i + j i) b.2 he0 he hcard hdisj
  exact run_tail hL h0 gate sch H k hallowed hsign p ((legTab L.K).symm b.1)
    (legSimSel L h0 j b.2) (legSimSel L h0 j (legDefXs L)) hread
    (legSimSel_shape h0 j hjS hcard hcard₁) acc τ H1 H2 H3

/-- The run of the tree at the draws `j`, `u`, `f₀`, for a scheme whose signing does not depend
    on the component and opens a scalar at depth 0 as its secret. -/
theorem legTree_run {L : Script.Legacy} (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (sch : LegScheme L) (H : Point → Answer) (k : LegKey L)
    (hallowed : ∀ τ i m, sch.allowed τ i m = true)
    (hsign : ∀ i i' m, sch.sign H k i m = sch.sign H k i' m)
    (hscal : ∀ i x (hx : x < L.S + L.K), sch.sign H k i (L.toSel h0 (x, 0)) = k.1 ⟨x, hx⟩)
    (p : Fin (L.S + L.K) → Bytes) (j u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256))
    (hj : ∀ i, j i < L.N i) (b : (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K)))
    (hb : b = legBuild L j (legSimScal L k.1 j) u f₀) :
    ∃ τ', (legTree L h0 gate p j u f₀).run sch H k Requests.empty =
        some ((legacyFill L gate p ((legTab L.K).symm b.1) (legSimSel L h0 j b.2)
          (fun c => sch.sign H k c (legSimSel L h0 j b.2 c)), (legTab L.K).symm b.1), τ') ∧
      (∀ c, τ' c = some (legSimSel L h0 j b.2 c, sch.sign H k c (legSimSel L h0 j b.2 c))) ∧
      L.implExt h0 (Script.empty :: legacyFill L gate p ((legTab L.K).symm b.1)
        (legSimSel L h0 j b.2) (fun c => sch.sign H k c (legSimSel L h0 j b.2 c))) =
        (legSimSel L h0 j b.2, fun c => sch.sign H k c (legSimSel L h0 j b.2 c)) := by
  subst hb
  have hjS : ∀ i : Fin 4, L.off i + j i < L.S := fun i => off_add_lt_S i (hj i)
  have hSK : ∀ i : Fin 4, L.off i + j i < L.S + L.K := fun i => by have := hjS i; omega
  obtain ⟨hcard₁, -⟩ := (legChain_default hL).card
  obtain ⟨hH1, hH2, hH3⟩ := head_facts sch H k (legSimSel L h0 j (legDefXs L))
  have hlook : ∀ i : Fin 4, Script.lookupSel (headAcc sch H k (legSimSel L h0 j (legDefXs L)))
      (L.toSel h0 (L.off i + j i, 0)) Script.empty = k.1 ⟨L.off i + j i, hSK i⟩ := fun i => by
    refine Script.lookupSel_eq _ _ _ _ (fun q hq hqx => ?_) ?_
    · obtain ⟨c, hc⟩ := hH1 q hq
      rw [hc, hqx]
      exact hscal c _ (hSK i)
    · obtain ⟨c, hc⟩ := legSimSel_exists h0 j hcard₁ i
      have hlt : ((legSimSel L h0 j (legDefXs L) c).1 : ℕ) < L.S := by
        rw [hc, toSel_val h0 (y := (L.off i + j i, 0)) (hSK i)]
        exact hjS i
      rw [← hc]
      exact (hH2 c hlt).2
  have hs : legScalIn L h0 j (headAcc sch H k (legSimSel L h0 j (legDefXs L))) =
      legSimScal L k.1 j := funext fun i => by
    simp [legScalIn, legSimScal, legScalar, hlook i, Script.Legacy.pAt, hSK i]
  unfold legTree
  rw [run_head sch H k hallowed, hs]
  exact legTail_run hL h0 gate sch H k hallowed hsign p j hj
    (legBuild L j (legSimScal L k.1 j) u f₀) (legBuild_chain hL _ _ _ _)
    (headAcc sch H k (legSimSel L h0 j (legDefXs L)))
    (headReq sch H k (legSimSel L h0 j (legDefXs L))) hH1 hH2 hH3

/-- At depth 0 the base scheme answers the secret of the entry. -/
theorem legacyBase_sign_scalar {A : Type} (L : Script.Legacy) (h0 : 0 < L.N 0)
    (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (ht : 0 < 4 + L.tsum) (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (i : Fin (4 + L.tsum))
    (x : ℕ) (hx : x < L.S + L.K) :
    (legacyBase L N Lw n aux cell (4 + L.tsum) ht).sign H k i (L.toSel h0 (x, 0)) =
      k.1 ⟨x, hx⟩ := by
  have hts : L.toSel h0 (x, 0) = (⟨x, hx⟩, 0) := by simp [Script.Legacy.toSel, hx]
  rw [hts]
  rfl

theorem legZ_lt {L : Script.Legacy} (hL : L.Ok) (z : LegZ L) (i : Fin 4) :
    ((z.1 i : Fin (L.N i - 1 + 1)) : ℕ) < L.N i := by
  have h1 := (z.1 i).isLt
  have h2 := hL.N_pos i
  omega

end GammaSimReq
end Introspection.PQSB
