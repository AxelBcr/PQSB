import Introspection.Compose.GammaFillLayout

/-! The witness of the PQSB-legacy signer and its extraction, step 3: the extraction reads
    the witness slot by slot (`target_eq`, `slot_eq`, `extract_eq`, `fBlk_eq`). Used by
    `GammaFill.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ
namespace GammaFill

section fill
variable (L : Script.Legacy)

/-- Slot `i`'s scalar is among the scalars not taken, at most `off (i+1) - off 1 - i` places
    from the front. -/
private theorem idxOf_fSc (sel : ℕ → ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hsc : ∀ a, 1 ≤ a → a ≤ i → sel (fPos L a) ∈ L.vecs a (a + 1)) :
    sel (fPos L i) ∈ fSc L sel i ∧
      (fSc L sel i).idxOf (sel (fPos L i)) + i ≤ L.off (i + 1) - L.off 1 := by
  have he := (mem_vecs L).mp (hsc i hi1 le_rfl)
  have hoi := L.off_mono hi1
  have hnE : sel (fPos L i) ∉ fE L sel i := fun h => by
    obtain ⟨a, -, ha, -, h2⟩ := fE_mem L sel hsc h
    have := L.off_mono ha
    omega
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = (L.vecs 1 (i + 1)).filter fun x => x ∉ fE L sel i := ⟨_, rfl⟩
  have hsplit : fSc L sel i = l1 ++ (L.vecs (i + 1) 4).filter fun x => x ∉ fE L sel i := by
    rw [hl1, fSc, ← L.vecs_append (L.off_mono (show 1 ≤ i + 1 by omega))
      (L.off_mono (show i + 1 ≤ 4 by omega)),
      List.filter_append]
  have hel1 : sel (fPos L i) ∈ l1 := by
    rw [hl1, List.mem_filter, mem_vecs L]
    exact ⟨⟨by omega, he.2⟩, by simpa using hnE⟩
  have hsub : l1 ++ fE L sel i ⊆ L.vecs 1 (i + 1) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hl1] at hx
      exact (List.mem_filter.mp hx).1
    · obtain ⟨a, ha1, ha, h1, h2⟩ := fE_mem L sel hsc hx
      have := L.off_mono ha1
      have := L.off_mono (show a + 1 ≤ i + 1 by omega)
      rw [mem_vecs L]
      omega
  have hnd : (l1 ++ fE L sel i).Nodup := by
    refine List.nodup_append.mpr ⟨?_, fE_nodup L sel hsc, ?_⟩
    · rw [hl1]
      exact (vecs_nodup L 1 (i + 1)).filter _
    · intro a ha b hb hab
      subst hab
      rw [hl1] at ha
      have := (List.mem_filter.mp ha).2
      simp only [decide_eq_true_eq] at this
      exact this hb
  have hle := (List.subperm_of_subset hnd hsub).length_le
  have hlenE : (fE L sel i).length = i - 1 := by simp [fE]
  have hidx : (fSc L sel i).idxOf (sel (fPos L i)) < l1.length := by
    rw [hsplit, List.idxOf_append, ite_eq_left hel1]
    exact List.idxOf_lt_length_of_mem hel1
  refine ⟨by rw [hsplit]; exact List.mem_append_left _ hel1, ?_⟩
  rw [List.length_append, hlenE, L.length_vecs] at hle
  omega

private theorem target_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    {w : Script.Stack} {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hg : L.grp w i = fGrp L it sel sig i)
    (hsc : ∀ a, 1 ≤ a → a ≤ i → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hu : (fU L sel i).Nodup) (huK : ∀ x ∈ fU L sel i, x < L.K) :
    L.target w ⟨fU L sel i, fSc L sel i⟩ i =
      .scalar ((fSc L sel i).idxOf (sel (fPos L i))) (sel (fPos L i)) := by
  obtain ⟨hmem, hcount⟩ := idxOf_fSc L sel hi1 hi3 hsc
  have haux := Script.Legacy.length_auxTags hu huK
  have hlenU := fU_length L sel i
  have hGK : (fU L sel i).length ≤ L.K := by
    have := (List.subperm_of_subset hu fun x hx => List.mem_range.mpr (huK x hx)).length_le
    simpa using this
  have hmemR : Script.Impl.Item.sc (sel (fPos L i)) ∈
      Script.Impl.region L.K (fU L sel i) (fSc L sel i) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem, rfl⟩))
  have hmi : fMi L sel i = (Script.Impl.auxTags L.K (fU L sel i)).length + 1 +
      (fSc L sel i).idxOf (sel (fPos L i)) := by
    rw [fMi, Script.Impl.region, List.idxOf_append, ite_eq_right (sc_not_mem_auxTags _ _ _),
      List.idxOf_cons, idxOf_map_sc]
    simp
    omega
  have hreg : (Script.Impl.region L.K (fU L sel i) (fSc L sel i))[fMi L sel i]? =
      some (.sc (sel (fPos L i))) := by
    have hlt := List.idxOf_lt_length_of_mem hmemR
    rw [fMi, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  have h1 := off_one L
  have h4 := L.off_mono (show i + 1 ≤ 4 by omega)
  have hS := off_four L
  have hcl : fMi L sel i ≤ L.cl i := by
    unfold Script.Legacy.cl
    omega
  have hsmall : fMi L sel i < 256 ^ 3 := by
    have := hL.SK
    have h3 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
    unfold Script.Legacy.cl at hcl
    omega
  have hnum : Script.Impl.num (Script.Impl.fld (L.grp w i) (3 * L.ti i + 4)) = fMi L sel i := by
    rw [hg, fld_fGrp_mi, num_encode hsmall]
  unfold Script.Legacy.target
  simp only [hnum, min_eq_left hcl, hreg]
  congr 1
  omega

private theorem es_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    {w : Script.Stack} {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hg : L.grp w i = fGrp L it sel sig i) (hxK : ∀ x ∈ fXs L sel i, x < L.K) :
    L.es w ⟨fU L sel i, fSc L sel i⟩ i = fXs L sel i := by
  have htK := ti_le L hL hi1 hi3
  have hK := hL.SK
  unfold Script.Legacy.es
  refine listTake_eq (fXs L sel i) (fU L sel i) 0 _ hxK
    (by simp [Script.Impl.idxNums, fXs]) fun m h1 h2 => ?_
  have hm : m < L.ti i := by simpa [fXs] using h2
  have hb : fIdx L sel i m < 256 ^ 3 := by
    have h3 := auxTags_le L.K (fU L sel i ++ (fXs L sel i).take m)
    have h4 := List.idxOf_le_length
      (l := Script.Impl.auxTags L.K (fU L sel i ++ (fXs L sel i).take m))
      (a := Script.Impl.Item.com ((fXs L sel i).getD m 0))
    have h5 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
    unfold fIdx
    omega
  simp only [Script.Impl.idxNums, List.getElem_map, List.getElem_range, hg]
  rw [fld_fGrp_idx L it sel sig hm, num_encode hb, fIdx, getD_of_lt 0 h2]
  omega

private theorem next_eq (sel : ℕ → ℕ) {w : Script.Stack} {i : ℕ} (hi1 : 1 ≤ i)
    (ht : L.target w ⟨fU L sel i, fSc L sel i⟩ i =
      .scalar ((fSc L sel i).idxOf (sel (fPos L i))) (sel (fPos L i)))
    (hes : L.es w ⟨fU L sel i, fSc L sel i⟩ i = fXs L sel i) :
    L.next w ⟨fU L sel i, fSc L sel i⟩ i = ⟨fU L sel (i + 1), fSc L sel (i + 1)⟩ := by
  have hnd : (fSc L sel i).Nodup := (vecs_nodup L 1 4).filter _
  have hsc : (fSc L sel i).eraseIdx ((fSc L sel i).idxOf (sel (fPos L i))) =
      fSc L sel (i + 1) := by
    rw [← List.erase_eq_eraseIdx_of_idxOf (l := fSc L sel i) (a := sel (fPos L i)) rfl,
      List.Nodup.erase_eq_filter hnd]
    simp only [fSc, List.filter_filter, fE_succ L sel hi1]
    refine List.filter_congr fun x _ => ?_
    by_cases h1 : x = sel (fPos L i) <;> by_cases h2 : x ∈ fE L sel i <;> simp [h1, h2]
  unfold Script.Legacy.next
  rw [ht]
  simp only [hes, hsc, fU_succ L sel hi1]

private theorem slot_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (hj : j = i + 1)
    (hsc : ∀ a, 1 ≤ a → a ≤ 3 → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    (hu : (fU L sel i).Nodup) (k : Script.Impl.XState → List ((ℕ × ℕ) × Bytes)) :
    L.slotList (Script.empty :: fStack L it sel sig) i ⟨fU L sel i, fSc L sel i⟩ k =
      fBlk L sel sig i ++ k ⟨fU L sel j, fSc L sel j⟩ := by
  subst hj
  have hg := grp_fStack L it sel sig hi1 hi3
  have ht := target_eq L hL it sel sig hi1 hi3 hg (fun a ha1 ha => hsc a ha1 (by omega)) hu
    (fU_lt L sel hx (by omega))
  have hes := es_eq L hL it sel sig hi1 hi3 hg (fXs_lt L sel hx hi1 hi3)
  have hn := next_eq L sel hi1 ht hes
  have hsig : Script.Impl.fld (L.grp (Script.empty :: fStack L it sel sig) i)
      (3 * L.ti i + 3) = sig (fPos L i) := by
    rw [hg, fld_fGrp_sig]
  have hopen : ((List.range (L.ti i)).map fun m =>
      Script.Impl.fld (L.grp (Script.empty :: fStack L it sel sig) i) (2 * L.ti i - 1 - m)) =
      (List.range (L.ti i)).map fun m => sig (fPos L i + 1 + m) := by
    rw [hg]
    exact List.map_congr_left fun m hm => fld_fGrp_open L it sel sig (List.mem_range.mp hm)
  unfold Script.Legacy.slotList
  rw [ht]
  simp only [hes, hn, hopen, hsig, fXs, List.zip_map', List.map_map, fBlk, List.cons_append]
  congr 2
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply, Nat.add_sub_of_le (hx i m hi1 hi3 (List.mem_range.mp hm)).1]

/-- The extraction of Lemma impl on the witness `fStack`. -/
theorem extract_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    (hs0 : sel 0 < L.N 0)
    (hsc : ∀ a, 1 ≤ a → a ≤ 3 → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    (hnd : (fU L sel 4).Nodup) :
    L.op0 (Script.empty :: fStack L it sel sig) ::
        L.certList (Script.empty :: fStack L it sel sig) =
      ((sel 0, 0), sig 0) :: (fBlk L sel sig 1 ++ fBlk L sel sig 2 ++ fBlk L sel sig 3) := by
  have e4 : fU L sel 4 = fU L sel 3 ++ fXs L sel 3 := fU_succ L sel (i := 3) (by omega)
  have e3 : fU L sel 3 = fU L sel 2 ++ fXs L sel 2 := fU_succ L sel (i := 2) (by omega)
  have hu3 : (fU L sel 3).Nodup := hnd.sublist (by rw [e4]; exact List.sublist_append_left _ _)
  have hu2 : (fU L sel 2).Nodup := hu3.sublist (by rw [e3]; exact List.sublist_append_left _ _)
  have hu1 : (fU L sel 1).Nodup := by simp [fU]
  have hst : L.st1 = ⟨fU L sel 1, fSc L sel 1⟩ := by simp [Script.Legacy.st1, fU, fSc, fE]
  have hK := hL.SK
  have hN : L.N 0 ≤ L.S := by unfold Script.Legacy.S; omega
  have h3 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
  have hop : L.op0 (Script.empty :: fStack L it sel sig) = ((sel 0, 0), sig 0) := by
    have h5 : Script.Impl.fld (Script.empty :: fStack L it sel sig) 5 =
        Script.encode ((sel 0 : ℕ) : ℤ) := rfl
    have h4 : Script.Impl.fld (Script.empty :: fStack L it sel sig) 4 = sig 0 := rfl
    have hN0 : L.Ni 0 = L.N 0 := rfl
    rw [Script.Legacy.op0, Script.Legacy.j0, h5, h4, num_encode (by omega), hN0,
      min_eq_left (by omega)]
  rw [hop, Script.Legacy.certList, hst,
    slot_eq L hL it sel sig (i := 1) (j := 2) le_rfl (by omega) rfl hsc hx hu1,
    slot_eq L hL it sel sig (i := 2) (j := 3) (by omega) (by omega) rfl hsc hx hu2,
    slot_eq L hL it sel sig (i := 3) (j := 4) (by omega) le_rfl rfl hsc hx hu3]
  simp only [List.append_nil, List.append_assoc]

theorem fBlk_eq (sel : ℕ → ℕ) (sig : ℕ → Bytes) (dsel : ℕ → ℕ) (i : ℕ)
    (hd0 : dsel (fPos L i) = 0) (hd : ∀ m < L.ti i, dsel (fPos L i + 1 + m) = i - 1) :
    fBlk L sel sig i =
      (List.range' (fPos L i) (L.ti i + 1)).map fun c => ((sel c, dsel c), sig c) := by
  rw [List.range'_succ, List.map_cons, List.range'_eq_map_range, List.map_map, fBlk, hd0]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply, hd m (List.mem_range.mp hm)]

/-- The pairs `(entry, depth)` of `legacySelOf`, top first. -/
def legPairs (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) : List (ℕ × ℕ) :=
  (e 0, 0) :: (List.finRange 3).flatMap fun j =>
    (e j.succ, 0) :: (xs j).map fun x => (L.S + x, (j : ℕ))

theorem legPairs_eq (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) :
    legPairs L e xs = (e 0, 0) :: (((e 1, 0) :: (xs 0).map fun x => (L.S + x, 0)) ++
      (((e 2, 0) :: (xs 1).map fun x => (L.S + x, 1)) ++
        ((e 3, 0) :: (xs 2).map fun x => (L.S + x, 2)))) := by
  have hfr : List.finRange 3 = [0, 1, 2] := rfl
  simp only [legPairs, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem blk_getD (y : ℕ × ℕ) (l : List ℕ) (f : ℕ → ℕ × ℕ) {m : ℕ}
    (hm : m < l.length) (d : ℕ × ℕ) : (y :: l.map f).getD (1 + m) d = f l[m] := by
  rw [Nat.add_comm, List.getD_cons_succ, getD_of_lt _ (by simpa using hm), List.getElem_map]

theorem ofFn_getD {α : Type} {N : ℕ} (f : Fin N → α) (c : Fin N) (d : α) :
    (List.ofFn f).getD c d = f c := by
  rw [getD_of_lt _ (by simp), List.getElem_ofFn]

end fill
end GammaFill
end Introspection.PQSB
