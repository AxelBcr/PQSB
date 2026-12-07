import Introspection.PQSB.LegacyImplLabels

/-! The closed form of the PQSB-legacy lock, part B: the head of slot `i` (its scalar check,
    the empty item, the copy of `Σ_i`) and its tail (the length check of `T_i`, the keys, the
    multisig).

    Plan of the proofs. From the label list `labRep i` (start of slot `i`): `mi i` is at depth
    `ζ_i + 3 t_i + 4` (the region `2K - G_i + 1 + (N_1 + N_2 + N_3 - (i - 1))`, `N_0 - 1`, the
    retained `4i - 2`, the group less its last label), `P i (N_i - 1)` at `c_i` below it, `S i`
    at `ζ_i + 3 t_i + 3`; the honest choice takes `P i 0`, so the scalar labels become
    `scLab (i + 1)`. The tail reads `T i` at `ζ_i + t_i + 3`, `A i` and `B i` at
    `ζ_i + t_i + 4`, each `pub i k` at `ζ_i + t_i + 3`, and drops `2 t_i + 7` labels. -/
namespace Introspection.PQSB.Script
open Impl

namespace Legacy
variable (L : Legacy)

/-! ### Helpers: positions in a label list, the layout numbers, the scalar labels -/

private theorem split_idx {a : Label} {X Y : List Label} (h : a ∉ X) :
    (X ++ a :: Y).idxOf a = X.length := by
  rw [List.idxOf_append_of_notMem h]; simp

private theorem split_erase {a : Label} {X Y : List Label} (h : a ∉ X) :
    (X ++ a :: Y).erase a = X ++ Y := by
  rw [List.erase_append_right _ h]; simp

private theorem idxOf_mid {a : Label} {X M Y : List Label} (hX : a ∉ X) (hM : a ∈ M) :
    (X ++ (M ++ Y)).idxOf a = X.length + M.idxOf a := by
  rw [List.idxOf_append_of_notMem hX, List.idxOf_append_of_mem hM]

private theorem idxOf_map_range {f : ℕ → Label} (hf : Function.Injective f) {n m : ℕ}
    (h : m < n) : ((List.range n).map f).idxOf (f m) = m := by
  have hnd : ((List.range n).map f).Nodup := List.nodup_range.map hf
  have := List.get_idxOf hnd ⟨m, by simpa using h⟩
  simpa using this

private theorem notMem_aux {x : Label} (h : ∀ e, x ≠ .C e ∧ x ≠ .J e) (K g : ℕ) :
    x ∉ auxLab K g := by
  intro hx
  simp only [auxLab, List.mem_flatMap] at hx
  obtain ⟨e, _, he⟩ := hx
  split_ifs at he
  · rw [List.mem_singleton] at he; exact (h _).1 he
  · rcases List.mem_cons.1 he with he | he
    · exact (h _).1 he
    · rw [List.mem_singleton] at he; exact (h _).2 he

private theorem notMem_sc {x : Label} (h : ∀ a j, x ≠ .P a j) (i : ℕ) : x ∉ L.scLab i := by
  intro hx
  simp only [scLab, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨a, _, j, _, hj⟩ := hx
  exact h a j hj.symm

private theorem notMem_p0 {x : Label} (h : ∀ j, x ≠ .P 0 j) : x ∉ L.p0Lab := by
  intro hx
  simp only [p0Lab, List.mem_map] at hx
  obtain ⟨j, _, hj⟩ := hx
  exact h _ hj.symm

private theorem notMem_ret {x : Label} (h : ∀ a, x ≠ .B a ∧ x ≠ .A a ∧ x ≠ .T a ∧ x ≠ .S a)
    (i : ℕ) : x ∉ retLab i := by
  intro hx
  unfold retLab at hx
  rcases List.mem_append.1 hx with h1 | h1
  · simp at h1
    rcases h1 with h1 | h1
    · exact (h 0).1 h1
    · exact (h 0).2.2.2 h1
  · obtain ⟨a, _, h2⟩ := List.mem_flatMap.1 h1
    simp at h2
    rcases h2 with h2 | h2 | h2 | h2
    · exact (h _).1 h2
    · exact (h _).2.1 h2
    · exact (h _).2.2.1 h2
    · exact (h _).2.2.2 h2

private theorem Ni_pos (hL : L.Ok) {a : ℕ} (ha : a < 4) : 0 < L.Ni a := by
  simp only [Ni, ha, ↓reduceDIte]
  exact hL.N_pos _

private theorem S_eq : L.S = L.Ni 0 + L.Ni 1 + L.Ni 2 + L.Ni 3 := rfl

private theorem off_four : L.off 4 = L.Ni 0 + L.Ni 1 + L.Ni 2 + L.Ni 3 := by
  simp [off, List.range_succ]; omega

private theorem G_succ {i : ℕ} (hi : 1 ≤ i) : L.G (i + 1) = L.G i + L.ti i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [G, List.range_succ]

private theorem G_le (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    L.G i + L.ti i ≤ L.K := by
  have := hL.t_le
  interval_cases i <;> simp [G, ti, tsum, List.range_succ] at this ⊢ <;> omega

private theorem scLab_split (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    ∃ X Z : List Label, (∀ m, Label.P i m ∉ X) ∧
      L.scLab i = X ++ ((List.range (L.Ni i)).map (.P i) ++ Z) ∧
      L.scLab (i + 1) = X ++ (((List.range (L.Ni i)).map (.P i)).drop 1 ++ Z) ∧
      X.length + L.Ni i + (i - 1) + L.Ni 0 = L.off (i + 1) ∧
      Z.length + L.off (i + 1) = L.off 4 := by
  have h1 := L.Ni_pos hL (a := 1) (by omega)
  have h2 := L.Ni_pos hL (a := 2) (by omega)
  have h3 := L.Ni_pos hL (a := 3) (by omega)
  have h0 := L.Ni_pos hL (a := 0) (by omega)
  interval_cases i
  · refine ⟨[], (List.range (L.Ni 2)).map (.P 2) ++ (List.range (L.Ni 3)).map (.P 3),
      ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [scLab]
    · simp [scLab]
    · simp [off, List.range_succ]; omega
    · simp [off, List.range_succ]; omega
  · refine ⟨((List.range (L.Ni 1)).map (.P 1)).drop 1, (List.range (L.Ni 3)).map (.P 3),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro m h
      have := List.mem_of_mem_drop h
      simp at this
    · simp [scLab]
    · simp [scLab]
    · simp [off, List.range_succ]; omega
    · simp [off, List.range_succ]; omega
  · refine ⟨((List.range (L.Ni 1)).map (.P 1)).drop 1 ++
      ((List.range (L.Ni 2)).map (.P 2)).drop 1, [], ?_, ?_, ?_, ?_, ?_⟩
    · intro m h
      rcases List.mem_append.1 h with h | h <;> have := List.mem_of_mem_drop h <;> simp at this
    · simp [scLab]
    · simp [scLab]
    · simp [off, List.range_succ]; omega
    · simp [off, List.range_succ]

private theorem scLab_facts (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (L.scLab i).length + (i - 1) + L.Ni 0 = L.off 4 ∧
    (L.scLab (i + 1)).length + i + L.Ni 0 = L.off 4 ∧
    (L.scLab i).idxOf (.P i (L.Ni i - 1)) + 1 + (i - 1) + L.Ni 0 = L.off (i + 1) ∧
    Label.P i (L.Ni i - 1) ∈ L.scLab i ∧
    Label.P i 0 ∈ L.scLab i ∧ (L.scLab i).erase (.P i 0) = L.scLab (i + 1) := by
  obtain ⟨X, Z, hX, h1, h2, h3, h4⟩ := L.scLab_split hL hi1 hi3
  have hpos := L.Ni_pos hL (a := i) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, L.Ni i = n + 1 := ⟨L.Ni i - 1, by omega⟩
  have hinj : Function.Injective (Label.P i) := fun a b h => by simpa using h
  have hmem : Label.P i (L.Ni i - 1) ∈ (List.range (L.Ni i)).map (Label.P i) :=
    List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩
  have hmem0 : Label.P i 0 ∈ (List.range (L.Ni i)).map (Label.P i) :=
    List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩
  have hV : ((List.range (L.Ni i)).map (Label.P i)).erase (.P i 0) =
      ((List.range (L.Ni i)).map (Label.P i)).drop 1 := by
    rw [hn, List.range_succ_eq_map]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp only [List.length_append, List.length_map, List.length_range]; omega
  · rw [h2]; simp only [List.length_append, List.length_map, List.length_drop,
      List.length_range]; omega
  · rw [h1, List.idxOf_append_of_notMem (hX _), List.idxOf_append_of_mem hmem,
      idxOf_map_range hinj (by omega)]
    omega
  · rw [h1]; exact List.mem_append_right _ (List.mem_append_left _ hmem)
  · rw [h1]; exact List.mem_append_right _ (List.mem_append_left _ hmem0)
  · rw [h1, h2, List.erase_append_right _ (hX _), List.erase_append_left _ hmem0, hV]

private theorem retLab_succ {i : ℕ} (hi : 1 ≤ i) :
    retLab (i + 1) = retLab i ++ [.B i, .A i, .T i, .S i] := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [retLab, List.range_succ]

private theorem length_retLab {i : ℕ} (hi : 1 ≤ i) : (retLab i).length = 4 * i - 2 := by
  induction i, hi using Nat.le_induction with
  | base => simp [retLab]
  | succ i hi ih => rw [retLab_succ hi]; simp [ih]; omega

private theorem retLab_not {i a : ℕ} (hi : 1 ≤ i) (ha : i ≤ a) :
    Label.B a ∉ retLab i ∧ Label.A a ∉ retLab i ∧ Label.T a ∉ retLab i ∧
      Label.S a ∉ retLab i := by
  induction i, hi using Nat.le_induction with
  | base => simp [retLab]; omega
  | succ i hi ih =>
    have := ih (by omega)
    rw [retLab_succ hi]
    simp [this]
    omega

private theorem flatMap_range_succ (f : ℕ → List Label) (i j : ℕ) :
    (List.range (j + 1)).flatMap (fun a => f (a + i)) =
      f i ++ (List.range j).flatMap (fun a => f (a + i + 1)) := by
  have h : ∀ a, f (a + 1 + i) = f (a + i + 1) := fun a => by rw [Nat.add_right_comm]
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp [h]

/-- `labRep i` above the `mi` of slot `i`, with the scalar labels `scLab j`. -/
private def hdR (i j : ℕ) : List Label :=
  auxLab L.K (L.G i) ++ [.floor] ++ L.scLab j ++ L.p0Lab ++ retLab i ++
    (List.range (L.ti i)).reverse.map (.idx i) ++ (List.range (L.ti i)).reverse.map (.opn i) ++
    (List.range (L.ti i)).reverse.map (.pub i) ++ [.B i, .A i, .T i, .S i]

private theorem labRep_eq {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    L.labRep i = L.hdR i i ++ .mi i ::
      (List.range (3 - i)).flatMap (fun a => L.grpLab (a + i + 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, 4 - i = j + 1 := ⟨3 - i, by omega⟩
  have hj' : 3 - i = j := by omega
  rw [hj', labRep, hj, flatMap_range_succ L.grpLab i j]
  simp [hdR, grpLab, List.append_assoc]

private theorem labSel_zero (i : ℕ) :
    L.labSel i 0 = .copy :: .copy :: (L.hdR i (i + 1) ++
      (List.range (3 - i)).flatMap (fun a => L.grpLab (a + i + 1))) := by
  simp [labSel, hdR]

private theorem hdR_notMem_mi (i j : ℕ) : Label.mi i ∉ L.hdR i j := by
  have h1 := notMem_aux (x := .mi i) (fun e => ⟨by simp, by simp⟩) L.K (L.G i)
  have h2 := L.notMem_sc (x := .mi i) (fun a j => by simp) j
  have h3 := L.notMem_p0 (x := .mi i) (fun j => by simp)
  have h4 := notMem_ret (x := .mi i) (fun a => ⟨by simp, by simp, by simp, by simp⟩) i
  simp [hdR, h1, h2, h3, h4]

private theorem hdR_idx (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (lt : List Label) :
    (L.hdR i i ++ lt).idxOf (.P i (L.Ni i - 1)) = L.cl i := by
  obtain ⟨hsl, hsl', hidx, hmemx, hmem0, herase⟩ := L.scLab_facts hL hi1 hi3
  have hGK := L.G_le hL hi1 hi3
  have hx : Label.P i (L.Ni i - 1) ∉ auxLab L.K (L.G i) ++ [.floor] := by
    have := notMem_aux (x := .P i (L.Ni i - 1)) (fun e => ⟨by simp, by simp⟩) L.K (L.G i)
    simp [this]
  have e : L.hdR i i ++ lt = (auxLab L.K (L.G i) ++ [.floor]) ++ (L.scLab i ++ (L.p0Lab ++
      (retLab i ++ ((List.range (L.ti i)).reverse.map (.idx i) ++
      ((List.range (L.ti i)).reverse.map (.opn i) ++ ((List.range (L.ti i)).reverse.map (.pub i) ++
      ([.B i, .A i, .T i, .S i] ++ lt))))))) := by
    simp [hdR, List.append_assoc]
  rw [e, idxOf_mid hx hmemx]
  have haux := length_auxLab L.K (L.G i)
  have hcl : L.cl i = 2 * L.K + (L.off (i + 1) - L.Ni 0) - L.G i - (i - 1) := rfl
  simp only [List.length_append, List.length_singleton]
  omega

private theorem hdR_erase (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (lt : List Label) :
    (L.hdR i i ++ lt).erase (.P i 0) = L.hdR i (i + 1) ++ lt := by
  obtain ⟨hsl, hsl', hidx, hmemx, hmem0, herase⟩ := L.scLab_facts hL hi1 hi3
  have hx : Label.P i 0 ∉ auxLab L.K (L.G i) ++ [.floor] := by
    have := notMem_aux (x := .P i 0) (fun e => ⟨by simp, by simp⟩) L.K (L.G i)
    simp [this]
  have e : ∀ j, L.hdR i j ++ lt = (auxLab L.K (L.G i) ++ [.floor]) ++ (L.scLab j ++ (L.p0Lab ++
      (retLab i ++ ((List.range (L.ti i)).reverse.map (.idx i) ++
      ((List.range (L.ti i)).reverse.map (.opn i) ++ ((List.range (L.ti i)).reverse.map (.pub i) ++
      ([.B i, .A i, .T i, .S i] ++ lt))))))) := fun j => by
    simp [hdR, List.append_assoc]
  rw [e i, e (i + 1), List.erase_append_right _ hx, List.erase_append_left _ hmem0, herase]

private theorem length_hdR (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (L.hdR i i).length = L.zeta i + 3 * L.ti i + 4 := by
  obtain ⟨hsl, hsl', hidx, hmemx, hmem0, herase⟩ := L.scLab_facts hL hi1 hi3
  have hGK := L.G_le hL hi1 hi3
  have hN0 := L.Ni_pos hL (a := 0) (by omega)
  have hS := L.S_eq
  have hoff := L.off_four
  have hret := length_retLab hi1
  have haux := length_auxLab L.K (L.G i)
  have hp0 : L.p0Lab.length = L.Ni 0 - 1 := by simp [p0Lab]
  have hz : L.zeta i = 2 * L.K + L.S + 2 + 3 * (i - 1) - L.G i := rfl
  simp only [hdR, List.length_append, List.length_map, List.length_reverse, List.length_range,
    List.length_cons, List.length_nil]
  omega

private theorem hdR_S (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (lt : List Label) :
    (L.hdR i (i + 1) ++ lt).idxOf (.S i) + 1 = L.zeta i + 3 * L.ti i + 3 := by
  obtain ⟨hsl, hsl', hidx, hmemx, hmem0, herase⟩ := L.scLab_facts hL hi1 hi3
  have hGK := L.G_le hL hi1 hi3
  have hN0 := L.Ni_pos hL (a := 0) (by omega)
  have hS := L.S_eq
  have hoff := L.off_four
  have hret := length_retLab hi1
  have haux := length_auxLab L.K (L.G i)
  have hp0 : L.p0Lab.length = L.Ni 0 - 1 := by simp [p0Lab]
  have hz : L.zeta i = 2 * L.K + L.S + 2 + 3 * (i - 1) - L.G i := rfl
  have h1 := notMem_aux (x := .S i) (fun e => ⟨by simp, by simp⟩) L.K (L.G i)
  have h2 := L.notMem_sc (x := .S i) (fun a j => by simp) (i + 1)
  have h3 := L.notMem_p0 (x := .S i) (fun j => by simp)
  have h4 := (retLab_not hi1 (le_refl i)).2.2.2
  have hn : Label.S i ∉ auxLab L.K (L.G i) ++ [.floor] ++ L.scLab (i + 1) ++ L.p0Lab ++
      retLab i ++ (List.range (L.ti i)).reverse.map (.idx i) ++
      (List.range (L.ti i)).reverse.map (.opn i) ++ (List.range (L.ti i)).reverse.map (.pub i) ++
      [.B i, .A i, .T i] := by
    simp [h1, h2, h3, h4]
  have e : L.hdR i (i + 1) ++ lt = (auxLab L.K (L.G i) ++ [.floor] ++ L.scLab (i + 1) ++
      L.p0Lab ++ retLab i ++ (List.range (L.ti i)).reverse.map (.idx i) ++
      (List.range (L.ti i)).reverse.map (.opn i) ++ (List.range (L.ti i)).reverse.map (.pub i) ++
      [.B i, .A i, .T i]) ++ .S i :: lt := by
    simp [hdR, List.append_assoc]
  rw [e, split_idx hn]
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_range,
    List.length_cons, List.length_nil]
  omega

private theorem repHead_gen (i : ℕ) (ls : List Label) (ops : List Op) :
    (L.repHead i).run (ls, ops) =
      ((), (.copy :: .copy :: (ls.erase (.mi i)).erase (.P i 0),
        ops ++ [numOp (ls.idxOf (.mi i)), .roll,
          numOp ((ls.erase (.mi i)).idxOf (.P i (L.Ni i - 1))), .min, .roll,
          numOp (((ls.erase (.mi i)).erase (.P i 0)).idxOf (.S i) + 1), .pick, .sha1,
          .equalVerify, .push empty,
          numOp (((ls.erase (.mi i)).erase (.P i 0)).idxOf (.S i) + 1), .pick])) := by
  simp [repHead, selScalar, lroll, ldepth, lpick, lpush, lpop, emit, StateT.run_bind,
    StateT.run_get, StateT.run_modify]
  rfl

/-- The head of slot `i` writes `scalarOpsG φ_i c_i b_i` and leaves `labSel i 0`. -/
theorem repHead_run (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (ops : List Op) :
    (L.repHead i).run (L.labRep i, ops) = ((), (L.labSel i 0, ops ++
      scalarOpsG (L.zeta i + 3 * L.ti i + 4) (L.cl i) (L.zeta i + 3 * L.ti i + 3))) := by
  have h1 := L.hdR_notMem_mi i i
  rw [repHead_gen, labRep_eq L hi1 hi3, split_idx h1, split_erase h1, hdR_idx L hL hi1 hi3,
    hdR_erase L hL hi1 hi3, hdR_S L hL hi1 hi3, length_hdR L hL hi1 hi3, labSel_zero]
  simp [scalarOpsG]

/-! ### Helpers for the tail: the key loop and the stack after it -/

/-- The key labels of slot `i`'s group, `pub_(t-1)` on top. -/
private def pubsOf (i t : ℕ) : List Label := (List.range t).reverse.map (.pub i)

/-- The labels of `labSel i t` below the copies and the keys: the list, the floor, the scalars,
    `p0`, the retained items. -/
private def qB (i : ℕ) : List Label :=
  auxLab L.K (L.G i + L.ti i) ++ [.floor] ++ L.scLab (i + 1) ++ L.p0Lab ++ retLab i

/-- `qB` under the `t + 2` copies that the selectors leave. -/
private def qC (i : ℕ) : List Label := List.replicate (L.ti i + 2) .copy ++ L.qB i

/-- One key roll of `repMs`: `pub_k` goes to the top. -/
private def rollStep (i : ℕ) (s : List Label × List Op) (k : ℕ) : List Label × List Op :=
  (.pub i k :: s.1.eraseIdx (s.1.idxOf (.pub i k)), s.2 ++ [numOp (s.1.idxOf (.pub i k)), .roll])

private theorem eraseIdx_idxOf (l : List Label) (a : Label) :
    l.eraseIdx (l.idxOf a) = l.erase a :=
  (List.erase_eq_eraseIdx_of_idxOf rfl).symm

private theorem run_forIn {f : ℕ → PUnit → Build (ForInStep PUnit)}
    {g : ℕ → List Label × List Op → List Label × List Op}
    (hf : ∀ k s, (f k PUnit.unit).run s = (ForInStep.yield PUnit.unit, g k s)) (l : List ℕ)
    (s : List Label × List Op) :
    (forIn l PUnit.unit f).run s = (PUnit.unit, l.foldl (fun s k => g k s) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    rw [List.forIn_cons, StateT.run_bind, hf]
    exact ih _

/-- `repMs` up to the multisig: the length check, the copies, the key loop. -/
private def msRoll (i : ℕ) (ls : List Label) (ops : List Op) : List Label × List Op :=
  (List.range (L.ti i)).foldl (rollStep i)
    (.copy :: .copy :: .copy :: ls,
      ops ++ [numOp (ls.idxOf (.T i)), .pick, .size, numOp (L.Di i), .equalVerify,
        numOp (L.ti i + 2), numOp (ls.idxOf (.A i) + 1 + 1), .pick])

private theorem repMs_gen (i : ℕ) (ls : List Label) (ops : List Op) :
    (L.repMs i).run (ls, ops) =
      ((), ((L.msRoll i ls ops).1.drop (2 * L.ti i + 5),
        (L.msRoll i ls ops).2 ++ [numOp ((L.msRoll i ls ops).1.idxOf (.B i)), .pick,
          numOp (L.ti i + 2), .checkMultiSigVerify])) := by
  simp [repMs, lpick, ldepth, lpush, lpop, emit, StateT.run_bind, StateT.run_get,
    StateT.run_modify]
  rw [run_forIn (g := fun k s => rollStep i s k)]
  all_goals first | rfl | (intro k s; rfl)

private theorem foldl_roll_aux (i : ℕ) (Z1 Z2 : List Label) (hZ1 : ∀ k, Label.pub i k ∉ Z1)
    (d : ℕ) : ∀ (m k : ℕ) (ops : List Op), Z1.length + k + m = d + 1 →
      (List.range' k m).foldl (rollStep i)
        ((List.range k).reverse.map (Label.pub i) ++
          (Z1 ++ ((List.range' k m).reverse.map (Label.pub i) ++ Z2)), ops) =
      ((List.range (k + m)).reverse.map (Label.pub i) ++ (Z1 ++ Z2),
        ops ++ (List.replicate m [numOp d, Op.roll]).flatten) := by
  intro m
  induction m with
  | zero => intro k ops _; simp
  | succ m ih =>
    intro k ops hd
    have hR : (List.range (k + 1)).reverse.map (Label.pub i) =
        Label.pub i k :: (List.range k).reverse.map (Label.pub i) := by
      simp [List.range_succ]
    have hB : (List.range' k (m + 1)).reverse.map (Label.pub i) =
        (List.range' (k + 1) m).reverse.map (Label.pub i) ++ [Label.pub i k] := by
      simp [List.range'_succ]
    have hn1 : Label.pub i k ∉ (List.range k).reverse.map (Label.pub i) := by simp
    have hn2 : Label.pub i k ∉ (List.range' (k + 1) m).reverse.map (Label.pub i) := by
      simp [List.mem_range'_1]
    have hnot : Label.pub i k ∉ (List.range k).reverse.map (Label.pub i) ++ Z1 ++
        (List.range' (k + 1) m).reverse.map (Label.pub i) := by
      simp only [List.mem_append, not_or]; exact ⟨⟨hn1, hZ1 k⟩, hn2⟩
    have hst : (List.range k).reverse.map (Label.pub i) ++
        (Z1 ++ ((List.range' k (m + 1)).reverse.map (Label.pub i) ++ Z2)) =
        ((List.range k).reverse.map (Label.pub i) ++ Z1 ++
          (List.range' (k + 1) m).reverse.map (Label.pub i)) ++ Label.pub i k :: Z2 := by
      rw [hB]; simp
    have hlen : ((List.range k).reverse.map (Label.pub i) ++ Z1 ++
        (List.range' (k + 1) m).reverse.map (Label.pub i)).length = d := by
      simp; omega
    have e1 : rollStep i ((List.range k).reverse.map (Label.pub i) ++
        (Z1 ++ ((List.range' k (m + 1)).reverse.map (Label.pub i) ++ Z2)), ops) k =
        ((List.range (k + 1)).reverse.map (Label.pub i) ++
          (Z1 ++ ((List.range' (k + 1) m).reverse.map (Label.pub i) ++ Z2)),
          ops ++ [numOp d, .roll]) := by
      rw [hst]
      simp only [rollStep, eraseIdx_idxOf]
      simp only [split_idx hnot, split_erase hnot, hlen]
      rw [hR]; simp
    have key : ∀ s, (List.range' k (m + 1)).foldl (rollStep i) s =
        (List.range' (k + 1) m).foldl (rollStep i) (rollStep i s k) := fun s => by
      rw [List.range'_succ, List.foldl_cons]
    have e2 : k + 1 + m = k + (m + 1) := by omega
    rw [key, e1, ih (k + 1) _ (by omega), e2]
    simp [List.replicate_succ, List.append_assoc]

private theorem foldl_roll (i t : ℕ) (Z1 Z2 : List Label) (hZ1 : ∀ k, Label.pub i k ∉ Z1)
    (d : ℕ) (hd : Z1.length + t = d + 1) (ops : List Op) :
    (List.range t).foldl (rollStep i) (Z1 ++ (pubsOf i t ++ Z2), ops) =
      (pubsOf i t ++ (Z1 ++ Z2), ops ++ (List.replicate t [numOp d, Op.roll]).flatten) := by
  have := foldl_roll_aux i Z1 Z2 hZ1 d t 0 ops (by omega)
  simpa [pubsOf, List.range_eq_range'] using this

private theorem length_qB (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (L.qB i).length + L.ti i + 1 = L.zeta i := by
  obtain ⟨hsl, hsl', hidx, hmemx, hmem0, herase⟩ := L.scLab_facts hL hi1 hi3
  have hGK := L.G_le hL hi1 hi3
  have hN0 := L.Ni_pos hL (a := 0) (by omega)
  have hS := L.S_eq
  have hoff := L.off_four
  have hret := length_retLab hi1
  have haux := length_auxLab L.K (L.G i + L.ti i)
  have hp0 : L.p0Lab.length = L.Ni 0 - 1 := by simp [p0Lab]
  have hz : L.zeta i = 2 * L.K + L.S + 2 + 3 * (i - 1) - L.G i := rfl
  simp only [qB, List.length_append, List.length_singleton]
  omega

private theorem notMem_qC {x : Label} (i : ℕ) (hcp : x ≠ .copy) (hfl : x ≠ .floor)
    (hCJ : ∀ e, x ≠ .C e ∧ x ≠ .J e) (hP : ∀ a j, x ≠ .P a j) (hr : x ∉ retLab i) :
    x ∉ L.qC i := by
  have h1 := notMem_aux hCJ L.K (L.G i + L.ti i)
  have h2 := L.notMem_sc hP (i + 1)
  have h3 := L.notMem_p0 (fun j => hP 0 j)
  simp [qC, qB, hcp, hfl, h1, h2, h3, hr]

private theorem qC_facts {i : ℕ} (hi1 : 1 ≤ i) :
    Label.T i ∉ L.qC i ∧ Label.A i ∉ L.qC i ∧ Label.B i ∉ L.qC i ∧
      ∀ k, Label.pub i k ∉ L.qC i := by
  have hr := retLab_not hi1 (le_refl i)
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · exact L.notMem_qC i (by simp) (by simp) (fun e => ⟨by simp, by simp⟩) (fun a j => by simp)
      hr.2.2.1
  · exact L.notMem_qC i (by simp) (by simp) (fun e => ⟨by simp, by simp⟩) (fun a j => by simp)
      hr.2.1
  · exact L.notMem_qC i (by simp) (by simp) (fun e => ⟨by simp, by simp⟩) (fun a j => by simp)
      hr.1
  · exact L.notMem_qC i (by simp) (by simp) (fun e => ⟨by simp, by simp⟩) (fun a j => by simp)
      (notMem_ret (fun a => ⟨by simp, by simp, by simp, by simp⟩) i)

private theorem labSel_full (i : ℕ) :
    L.labSel i (L.ti i) = L.qC i ++ (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i ::
      (List.range (3 - i)).flatMap (fun a => L.grpLab (a + i + 1)))) := by
  simp [labSel, qC, qB, pubsOf]

private theorem labRep_succ {i : ℕ} (hi1 : 1 ≤ i) :
    L.labRep (i + 1) = L.qB i ++ (.B i :: .A i :: .T i :: .S i ::
      (List.range (3 - i)).flatMap (fun a => L.grpLab (a + i + 1))) := by
  have hlat : (List.range (4 - (i + 1))).flatMap (fun a => L.grpLab (a + (i + 1))) =
      (List.range (3 - i)).flatMap (fun a => L.grpLab (a + i + 1)) := by
    rw [show 4 - (i + 1) = 3 - i by omega]; rfl
  rw [labRep, hlat, G_succ L hi1, retLab_succ hi1]
  simp [qB, List.append_assoc]

private theorem msRoll_eq (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (lt : List Label)
    (ops : List Op) :
    L.msRoll i (L.qC i ++ (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i :: lt))) ops =
      (pubsOf i (L.ti i) ++ (List.replicate 3 .copy ++ L.qC i ++
          (.B i :: .A i :: .T i :: .S i :: lt)),
        ops ++ [numOp (L.zeta i + L.ti i + 3), .pick, .size, numOp (L.Di i), .equalVerify,
          numOp (L.ti i + 2), numOp (L.zeta i + L.ti i + 4), .pick] ++
          (List.replicate (L.ti i) [numOp (L.zeta i + L.ti i + 3), Op.roll]).flatten) := by
  have hq := L.length_qB hL hi1 hi3
  obtain ⟨hqT, hqA, hqB, hqP⟩ := L.qC_facts hi1
  have hql : (L.qC i).length = L.ti i + 2 + (L.qB i).length := by simp [qC]
  have hpT : Label.T i ∉ pubsOf i (L.ti i) := by simp [pubsOf]
  have hpA : Label.A i ∉ pubsOf i (L.ti i) := by simp [pubsOf]
  have hT : (L.qC i ++ (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i :: lt))).idxOf
      (.T i) = L.zeta i + L.ti i + 3 := by
    have hn : Label.T i ∉ L.qC i ++ pubsOf i (L.ti i) ++ [.B i, .A i] := by simp [hqT, hpT]
    have e : L.qC i ++ (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i :: lt)) =
        (L.qC i ++ pubsOf i (L.ti i) ++ [.B i, .A i]) ++ .T i :: .S i :: lt := by simp
    rw [e, split_idx hn]
    simp [pubsOf]
    omega
  have hA : (L.qC i ++ (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i :: lt))).idxOf
      (.A i) + 1 + 1 = L.zeta i + L.ti i + 4 := by
    have hn : Label.A i ∉ L.qC i ++ pubsOf i (L.ti i) ++ [.B i] := by simp [hqA, hpA]
    have e : L.qC i ++ (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i :: lt)) =
        (L.qC i ++ pubsOf i (L.ti i) ++ [.B i]) ++ .A i :: .T i :: .S i :: lt := by simp
    rw [e, split_idx hn]
    simp [pubsOf]
    omega
  unfold msRoll
  rw [hT, hA]
  have hst : Label.copy :: Label.copy :: Label.copy ::
      (L.qC i ++ (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i :: lt))) =
      (List.replicate 3 Label.copy ++ L.qC i) ++
        (pubsOf i (L.ti i) ++ (.B i :: .A i :: .T i :: .S i :: lt)) := by simp
  have hZ1 : ∀ k, Label.pub i k ∉ List.replicate 3 Label.copy ++ L.qC i := fun k => by
    simp [hqP k]
  have hd : (List.replicate 3 Label.copy ++ L.qC i).length + L.ti i =
      (L.zeta i + L.ti i + 3) + 1 := by
    simp [hql]
    omega
  rw [hst, foldl_roll i (L.ti i) _ _ hZ1 (L.zeta i + L.ti i + 3) hd]

/-- The tail of slot `i` writes `msOpsG ζ_i t_i D_i` and leaves `labRep (i + 1)`. -/
theorem repMs_run (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (ops : List Op) :
    (L.repMs i).run (L.labSel i (L.ti i), ops) =
      ((), (L.labRep (i + 1), ops ++ msOpsG (L.zeta i) (L.ti i) (L.Di i))) := by
  have hq := L.length_qB hL hi1 hi3
  obtain ⟨-, -, hqB, -⟩ := L.qC_facts hi1
  rw [repMs_gen, L.labSel_full, L.labRep_succ hi1]
  generalize (List.range (3 - i)).flatMap (fun a => L.grpLab (a + i + 1)) = lt
  rw [L.msRoll_eq hL hi1 hi3]
  dsimp only
  have hql : (L.qC i).length = L.ti i + 2 + (L.qB i).length := by simp [qC]
  have hB : (pubsOf i (L.ti i) ++ (List.replicate 3 Label.copy ++ L.qC i ++
      (.B i :: .A i :: .T i :: .S i :: lt))).idxOf (.B i) = L.zeta i + L.ti i + 4 := by
    have hn : Label.B i ∉ pubsOf i (L.ti i) ++ (List.replicate 3 Label.copy ++ L.qC i) := by
      simp [hqB, pubsOf]
    have e : pubsOf i (L.ti i) ++ (List.replicate 3 Label.copy ++ L.qC i ++
        (.B i :: .A i :: .T i :: .S i :: lt)) =
        (pubsOf i (L.ti i) ++ (List.replicate 3 Label.copy ++ L.qC i)) ++
          .B i :: .A i :: .T i :: .S i :: lt := by simp [List.append_assoc]
    rw [e, split_idx hn]
    simp [pubsOf, hql]
    omega
  have hD : (pubsOf i (L.ti i) ++ (List.replicate 3 Label.copy ++ L.qC i ++
      (.B i :: .A i :: .T i :: .S i :: lt))).drop (2 * L.ti i + 5) =
      L.qB i ++ (.B i :: .A i :: .T i :: .S i :: lt) := by
    have e : pubsOf i (L.ti i) ++ (List.replicate 3 Label.copy ++ L.qC i ++
        (.B i :: .A i :: .T i :: .S i :: lt)) =
        (pubsOf i (L.ti i) ++ List.replicate 3 Label.copy ++
          List.replicate (L.ti i + 2) Label.copy) ++
          (L.qB i ++ (.B i :: .A i :: .T i :: .S i :: lt)) := by
      simp [qC, List.append_assoc]
    rw [e]
    apply List.drop_left'
    simp [pubsOf]; omega
  rw [hB, hD]
  simp [msOpsG, List.append_assoc]

end Legacy

end Introspection.PQSB.Script
