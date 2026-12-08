import Introspection.Compose.GammaFillExtract

/-! The witness of the PQSB-legacy signer and its extraction (slice GF).

    `legSelOfPick_shape`: a selection of the scalars `e_i` of vector `i` and pairwise disjoint
    subsets of sizes `t_i` has the shape of the paper (`LegacyShape`). `legacyFill_read`: the
    extraction of Lemma impl reads back the selection and the components from the witness
    `legacyFill` (as `segwitFill_read` for PQSB-segwit). `legacySel_shape`: the signer's
    selections have that shape. Proved here from these: the signer carries the honest base
    signature (`legacySearch_sign`, the hypothesis `hs` of `legacy_lock_in_flight_ecdsa`) and
    its released selections have the shape (`legacySearch_shape`, the hypothesis `hsearch`);
    `legacyConG` is Construction 2 with this signer.

    Proof plan. `legSelOfPick_shape`: take `xs j` the sorted list of `X j`
    (`Finset.sort_nodup`, `Finset.length_sort`, `Finset.mem_sort`); the flattened list is
    nodup by disjointness (`List.nodup_flatMap`). `legacyFill_read`: unfold `Legacy.implExt`,
    `op0`, `certList`, `slotList`: slot 0's index is item 5 (`j0 = min e_0 (N_0 - 1) = e_0`); the
    group of slot `i` starts at `grpStart i` and has `3 t_i + 5` items; `decode (encode m) = m`
    for `m < 256^3` (`decode_encode_nat`; positions are below `2K + S + 1 ≤ 801`). The states of
    the extraction are `⟨u i, sc i⟩` of `legacyFill` (`st1`; `next`: `eraseIdx` of the index of
    `e_i` is `filter (≠ e_i)` on the nodup `vecs 1 4`). `target` finds `.sc e_i` at `mi i`
    (`List.idxOf`, `mi i ≤ cl i` because `e_i ∈ vecs i (i + 1)` and the earlier scalars are
    before it), and `es` is `xs i` (`listTake`: the `k`-th index is `k + 3` plus the position
    of `.com x_k` in `auxTags K (u ++ xs.take k)`, which `entryAt` reads back). The components
    are in the order of `legacySelOf` (slot `i`'s scalar at `i + G_i`). `legacySel_shape`:
    `legHit_mem`, `legCand` (sizes `t_i`, disjoint from the earlier subsets), the scalars
    `off i + j` with `j < N_i` are in `vecs i (i + 1)`.

    The steps are in `GammaFillItems.lean`, `GammaFillLayout.lean`, `GammaFillExtract.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

open GammaFill

theorem legSelOfPick_shape (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ)
    (X : Fin 3 → Finset (Fin L.K)) (he0 : e 0 < L.N 0)
    (he : ∀ j : Fin 3, e j.succ ∈ L.vecs (j + 1) (j + 2)) (hX : ∀ j, (X j).card = L.t j)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (X j) (X j')) :
    LegacyShape L h0 (legSelOfPick L h0 (e, X)) := by
  refine ⟨e, fun j => ((X j).sort (· ≤ ·)).map Fin.val, rfl, he0, he, fun j => by simp [hX j],
    ?_, fun j x hx => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => List.Nodup.map Fin.val_injective (by simp), ?_⟩
    refine (List.nodup_finRange 3).pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, Finset.mem_sort]
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
    have : z = y := Fin.ext hyz
    subst this
    exact Finset.disjoint_left.mp (hdisj a b hab) hy hz
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.isLt

theorem legacyFill_read (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (w : LegacyDigests L.K)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (hn : LegacyShape L h0 n)
    (σ : Fin (4 + L.tsum) → Bytes) :
    L.implExt h0 (Script.empty :: legacyFill L gate p w n σ) = (n, σ) := by
  obtain ⟨e, xs, rfl, he0, he, hlen, hnd, hlt⟩ := hn
  rw [legacyFill_eq]
  have hK := hL.SK
  have hS4 := off_four L
  have hT : L.tsum = L.t 0 + L.t 1 + L.t 2 := rfl
  have l0 := hlen 0
  have l1 := hlen 1
  have l2 := hlen 2
  have hti1 : L.ti 1 = L.t 0 := rfl
  have hti2 : L.ti 2 = L.t 1 := rfl
  have hti3 : L.ti 3 = L.t 2 := rfl
  have hp1 : fPos L 1 = 1 := rfl
  have hp2 : fPos L 2 = 2 + L.t 0 := rfl
  have hp3 : fPos L 3 = 3 + (L.t 0 + L.t 1) := rfl
  have he1 : e 1 ∈ L.vecs 1 2 := he 0
  have he2 : e 2 ∈ L.vecs 2 3 := he 1
  have he3 : e 3 ∈ L.vecs 3 4 := he 2
  have hP := legPairs_eq L e xs
  -- every pair has an entry of the game
  have hmemP : ∀ x ∈ legPairs L e xs, x.1 < L.S + L.K := by
    intro x hx
    simp only [legPairs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at hx
    rcases hx with rfl | ⟨j, rfl | ⟨y, hy, rfl⟩⟩
    · have : L.N 0 ≤ L.S := by unfold Script.Legacy.S; omega
      dsimp only
      omega
    · have h1 := (mem_vecs L).mp (he j)
      have := j.isLt
      have := L.off_mono (show (j : ℕ) + 2 ≤ 4 by omega)
      dsimp only
      omega
    · have := hlt j y hy
      dsimp only
      omega
  have hlenP : (legPairs L e xs).length = 4 + L.tsum := by
    rw [hP]
    simp only [List.length_cons, List.length_append, List.length_map]
    omega
  -- the components of `n` are the pairs
  have hpair : ∀ c, c < 4 + L.tsum →
      fsel L (legacySelOf L h0 e xs) c = ((legPairs L e xs).getD c (e 0, 0)).1 ∧
      fdep L (legacySelOf L h0 e xs) c = ((legPairs L e xs).getD c (e 0, 0)).2 := by
    intro c hc
    have hm : (legPairs L e xs).getD c (e 0, 0) ∈ legPairs L e xs := by
      rw [getD_of_lt _ (by omega)]
      exact List.getElem_mem ..
    have hx := hmemP _ hm
    have hn : legacySelOf L h0 e xs ⟨c, hc⟩ = L.toSel h0 ((legPairs L e xs).getD c (e 0, 0)) :=
      rfl
    unfold fsel fdep
    rw [getD_of_lt _ (by simpa using hc), List.getElem_ofFn, hn]
    generalize (legPairs L e xs).getD c (e 0, 0) = X at hx ⊢
    simp [Script.Legacy.toSel, hx]
  -- the pairs at the components of each slot
  have q0 : (legPairs L e xs).getD 0 (e 0, 0) = (e 0, 0) := rfl
  have q1 : (legPairs L e xs).getD (fPos L 1) (e 0, 0) = (e 1, 0) := by
    rw [hp1, hP]
    rfl
  have q2 : (legPairs L e xs).getD (fPos L 2) (e 0, 0) = (e 2, 0) := by
    rw [hp2, hP, show 2 + L.t 0 = (1 + L.t 0 + 0) + 1 by omega, List.getD_cons_succ,
      getD_right' _ _ 0 _ (by simp only [List.length_cons, List.length_map]; omega)]
    rfl
  have q3 : (legPairs L e xs).getD (fPos L 3) (e 0, 0) = (e 3, 0) := by
    rw [hp3, hP, show 3 + (L.t 0 + L.t 1) = (1 + L.t 0 + (1 + L.t 1 + 0)) + 1 by omega,
      List.getD_cons_succ,
      getD_right' _ _ (1 + L.t 1 + 0) _ (by simp only [List.length_cons, List.length_map]; omega),
      getD_right' _ _ 0 _ (by simp only [List.length_cons, List.length_map]; omega)]
    rfl
  have q1x : ∀ m (hm : m < L.t 0), (legPairs L e xs).getD (fPos L 1 + 1 + m) (e 0, 0) =
      (L.S + (xs 0)[m]'(by omega), 0) := by
    intro m hm
    rw [hp1, hP, show 1 + 1 + m = (1 + m) + 1 by omega, List.getD_cons_succ,
      getD_left _ (by simp only [List.length_cons, List.length_map]; omega),
      blk_getD _ _ _ (by omega)]
  have q2x : ∀ m (hm : m < L.t 1), (legPairs L e xs).getD (fPos L 2 + 1 + m) (e 0, 0) =
      (L.S + (xs 1)[m]'(by omega), 1) := by
    intro m hm
    rw [hp2, hP, show 2 + L.t 0 + 1 + m = (1 + L.t 0 + (1 + m)) + 1 by omega,
      List.getD_cons_succ,
      getD_right' _ _ (1 + m) _ (by simp only [List.length_cons, List.length_map]; omega),
      getD_left _ (by simp only [List.length_cons, List.length_map]; omega),
      blk_getD _ _ _ (by omega)]
  have q3x : ∀ m (hm : m < L.t 2), (legPairs L e xs).getD (fPos L 3 + 1 + m) (e 0, 0) =
      (L.S + (xs 2)[m]'(by omega), 2) := by
    intro m hm
    rw [hp3, hP, show 3 + (L.t 0 + L.t 1) + 1 + m = (1 + L.t 0 + (1 + L.t 1 + (1 + m))) + 1
        by omega, List.getD_cons_succ,
      getD_right' _ _ (1 + L.t 1 + (1 + m)) _
        (by simp only [List.length_cons, List.length_map]; omega),
      getD_right' _ _ (1 + m) _ (by simp only [List.length_cons, List.length_map]; omega),
      blk_getD _ _ _ (by omega)]
  -- the hypotheses of `extract_eq`
  set sel := fsel L (legacySelOf L h0 e xs) with hsel
  set dep := fdep L (legacySelOf L h0 e xs) with hdep
  have s0 : sel 0 = e 0 ∧ dep 0 = 0 := by
    have := hpair 0 (by omega)
    rw [q0] at this
    exact this
  have s1 : sel (fPos L 1) = e 1 ∧ dep (fPos L 1) = 0 := by
    have := hpair (fPos L 1) (by omega)
    rw [q1] at this
    exact this
  have s2 : sel (fPos L 2) = e 2 ∧ dep (fPos L 2) = 0 := by
    have := hpair (fPos L 2) (by omega)
    rw [q2] at this
    exact this
  have s3 : sel (fPos L 3) = e 3 ∧ dep (fPos L 3) = 0 := by
    have := hpair (fPos L 3) (by omega)
    rw [q3] at this
    exact this
  have s1x : ∀ m (hm : m < L.t 0), sel (fPos L 1 + 1 + m) = L.S + (xs 0)[m]'(by omega) ∧
      dep (fPos L 1 + 1 + m) = 0 := by
    intro m hm
    have := hpair (fPos L 1 + 1 + m) (by omega)
    rw [q1x m hm] at this
    exact this
  have s2x : ∀ m (hm : m < L.t 1), sel (fPos L 2 + 1 + m) = L.S + (xs 1)[m]'(by omega) ∧
      dep (fPos L 2 + 1 + m) = 1 := by
    intro m hm
    have := hpair (fPos L 2 + 1 + m) (by omega)
    rw [q2x m hm] at this
    exact this
  have s3x : ∀ m (hm : m < L.t 2), sel (fPos L 3 + 1 + m) = L.S + (xs 2)[m]'(by omega) ∧
      dep (fPos L 3 + 1 + m) = 2 := by
    intro m hm
    have := hpair (fPos L 3 + 1 + m) (by omega)
    rw [q3x m hm] at this
    exact this
  have hsc : ∀ a, 1 ≤ a → a ≤ 3 → sel (fPos L a) ∈ L.vecs a (a + 1) := by
    intro a ha1 ha3
    interval_cases a
    · rw [s1.1]; exact he1
    · rw [s2.1]; exact he2
    · rw [s3.1]; exact he3
  have hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K := by
    intro a m ha1 ha3 hm
    interval_cases a
    · rw [(s1x m (by omega)).1]
      have := hlt 0 _ (List.getElem_mem (show m < (xs 0).length by omega))
      exact ⟨by omega, by simpa using this⟩
    · rw [(s2x m (by omega)).1]
      have := hlt 1 _ (List.getElem_mem (show m < (xs 1).length by omega))
      exact ⟨by omega, by simpa using this⟩
    · rw [(s3x m (by omega)).1]
      have := hlt 2 _ (List.getElem_mem (show m < (xs 2).length by omega))
      exact ⟨by omega, by simpa using this⟩
  have hX : ∀ (a : ℕ) (j : Fin 3) (hj : (j : ℕ) + 1 = a)
      (hs : ∀ m (hm : m < L.t j),
        sel (fPos L a + 1 + m) = L.S + (xs j)[m]'(by rw [hlen j]; omega)),
      fXs L sel a = xs j := by
    intro a j hj hs
    subst hj
    have hta : L.ti ((j : ℕ) + 1) = L.t j := by
      simp [Script.Legacy.ti]
    apply List.ext_getElem (by simp [fXs, hta, hlen j])
    intro m h1 h2
    simp [fXs, hs m (by simpa [fXs, hta] using h1)]
  have hU : (fU L sel 4).Nodup := by
    have hfr : List.finRange 3 = [0, 1, 2] := rfl
    have hnd' : (xs 0 ++ xs 1 ++ xs 2).Nodup := by
      simpa [hfr, List.append_assoc] using hnd
    have u4 : fU L sel 4 = fU L sel 3 ++ fXs L sel 3 := fU_succ L sel (by omega)
    have u3 : fU L sel 3 = fU L sel 2 ++ fXs L sel 2 := fU_succ L sel (by omega)
    have u2 : fU L sel 2 = fU L sel 1 ++ fXs L sel 1 := fU_succ L sel le_rfl
    have u1 : fU L sel 1 = [] := rfl
    rw [u4, u3, u2, u1, hX 1 0 rfl (fun m hm => (s1x m hm).1),
      hX 2 1 rfl (fun m hm => (s2x m hm).1), hX 3 2 rfl (fun m hm => (s3x m hm).1)]
    simpa using hnd'
  have hext := extract_eq L hL (gate p w (legacySelOf L h0 e xs) σ) sel (fsig L σ)
    (by rw [s0.1]; exact he0) hsc hx hU
  -- the openings in the order of the components
  have hr : List.range (4 + L.tsum) = List.range' 0 1 ++ List.range' (fPos L 1) (L.ti 1 + 1) ++
      List.range' (fPos L 2) (L.ti 2 + 1) ++ List.range' (fPos L 3) (L.ti 3 + 1) := by
    have r1 : fPos L 1 = 0 + 1 := rfl
    have r2 : fPos L 2 = 0 + (1 + (L.ti 1 + 1)) := by omega
    have r3 : fPos L 3 = 0 + (1 + (L.ti 1 + 1) + (L.ti 2 + 1)) := by omega
    rw [r1, r2, r3, List.range'_append_1, List.range'_append_1, List.range'_append_1,
      List.range_eq_range']
    congr 1
    omega
  have hlist : ((sel 0, 0), fsig L σ 0) :: (fBlk L sel (fsig L σ) 1 ++
      fBlk L sel (fsig L σ) 2 ++ fBlk L sel (fsig L σ) 3) =
      (List.range (4 + L.tsum)).map fun c => ((sel c, dep c), fsig L σ c) := by
    rw [fBlk_eq L sel (fsig L σ) dep 1 s1.2 fun m hm => (s1x m (by omega)).2,
      fBlk_eq L sel (fsig L σ) dep 2 s2.2 fun m hm => (s2x m (by omega)).2,
      fBlk_eq L sel (fsig L σ) dep 3 s3.2 fun m hm => (s3x m (by omega)).2,
      hr, List.map_append, List.map_append, List.map_append]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, s0.2]
  unfold Script.Legacy.implExt
  rw [hext, hlist]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · dsimp only
    rw [getD_of_lt _ (by simp)]
    simp only [List.getElem_map, List.getElem_range, hsel, hdep, fsel, fdep, ofFn_getD]
    simp [Script.Legacy.toSel]
  · dsimp only
    rw [getD_of_lt _ (by simp)]
    simp only [List.getElem_map, List.getElem_range, fsig, ofFn_getD]

theorem legacySel_shape (L : Script.Legacy) (h0 : 0 < L.N 0)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (w : LegacyDigests L.K)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (h : legacySel L h0 k w = some n) :
    LegacyShape L h0 n := by
  have cand : ∀ (i : Fin 4) (T X : Finset (Fin L.K)), i ≠ 0 → X ∈ legCand L i T →
      X.card = L.ti i ∧ Disjoint X T := by
    intro i T X hi hX
    rw [legCand, ite_eq_right hi, Finset.mem_filter, Finset.mem_powersetCard] at hX
    exact ⟨hX.1.2, hX.2⟩
  unfold legacySel at h
  split_ifs at h
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold legacyPick at hr
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
    obtain ⟨r0, h0r, r1, h1r, r2, h2r, r3, h3r, rfl⟩ := hr
    have c1 := cand 1 ∅ r1.2 (by decide) (legHit_mem L 1 _ _ _ r1 h1r)
    have c2 := cand 2 r1.2 r2.2 (by decide) (legHit_mem L 2 _ _ _ r2 h2r)
    have c3 := cand 3 (r1.2 ∪ r2.2) r3.2 (by decide) (legHit_mem L 3 _ _ _ r3 h3r)
    have d3 := Finset.disjoint_union_right.mp c3.2
    refine legSelOfPick_shape L h0 _ _ ?_ (fun j => ?_) (fun j => ?_) fun j j' hjj' => ?_
    · show L.off 0 + (r0.1 : ℕ) < L.N 0
      have : L.off 0 = 0 := rfl
      have := r0.1.isLt
      omega
    · have a1 : L.off 2 = L.off 1 + L.Ni 1 := L.off_succ 1
      have a2 : L.off 3 = L.off 2 + L.Ni 2 := L.off_succ 2
      have a3 : L.off 4 = L.off 3 + L.Ni 3 := L.off_succ 3
      have b1 : L.Ni 1 = L.N 1 := rfl
      have b2 : L.Ni 2 = L.N 2 := rfl
      have b3 : L.Ni 3 = L.N 3 := rfl
      have := r1.1.isLt
      have := r2.1.isLt
      have := r3.1.isLt
      fin_cases j
      · show L.off 1 + (r1.1 : ℕ) ∈ L.vecs 1 2
        rw [mem_vecs L]
        omega
      · show L.off 2 + (r2.1 : ℕ) ∈ L.vecs 2 3
        rw [mem_vecs L]
        omega
      · show L.off 3 + (r3.1 : ℕ) ∈ L.vecs 3 4
        rw [mem_vecs L]
        omega
    · fin_cases j
      · exact c1.1
      · exact c2.1
      · exact c3.1
    · fin_cases j <;> fin_cases j' <;>
        first
        | exact absurd rfl hjj'
        | exact c2.2.symm
        | exact c2.2
        | exact d3.1.symm
        | exact d3.1
        | exact d3.2.symm
        | exact d3.2

/-- The signer carries the honest base signature of its selection. -/
theorem legacySearch_sign (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) {A : Type}
    (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (gate : LegGate L) :
    ∀ H k w g, legacySearch L h0 N Lw n aux cell gate H k w = some g →
      (L.implExt h0 (Script.empty :: g)).2 = fun i =>
        (legacyBase L N Lw n aux cell (4 + L.tsum) (by omega)).sign H k i
          ((L.implExt h0 (Script.empty :: g)).1 i) :=
  fun H k w g h => Script.Construction.keySearch_sign _ _ _
    (fun g => L.implExt h0 (Script.empty :: g))
    (fun k w n hn s => legacyFill_read L hL h0 gate _ w n (legacySel_shape L h0 k w n hn) s)
    H k w g h

/-- The signer's released selections have the shape of the paper. -/
theorem legacySearch_shape (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) {A : Type}
    (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (gate : LegGate L) :
    ∀ H k w g, legacySearch L h0 N Lw n aux cell gate H k w = some g →
      LegacyShape L h0 (L.implExt h0 (Script.empty :: g)).1 := by
  intro H k w g h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [legacyFill_read L hL h0 gate _ w m (legacySel_shape L h0 k w m hm)]
  exact legacySel_shape L h0 k w m hm

/-- Construction 2 on PQSB-legacy with the signer `legacySearch`. -/
noncomputable abbrev legacyConG {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt)
    (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) {A : Type} (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (pub : Bytes) (J : Fin L.K → Bytes) (gate : LegGate L) :=
  legacyCon L N Lw n aux cell (4 + L.tsum) (by omega) (legacyChecks C key L J) pub J
    (legacySearch L h0 N Lw n aux cell gate) (fun g => L.implExt h0 (Script.empty :: g))
    (legacySearch_sign L hL h0 N Lw n aux cell gate)

end Introspection.PQSB
