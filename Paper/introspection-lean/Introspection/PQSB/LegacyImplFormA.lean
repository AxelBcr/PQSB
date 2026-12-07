import Introspection.PQSB.LegacyImplLabels

/-! The closed form of the PQSB-legacy lock, part A: the pushes after slot 0 and the crossed
    blocks. `Legacy.restB` (`ScriptLock.lean`) builds the lock with a model of the stack as
    labels; these lemmas run its pieces (`Legacy.pushB`, `Impl.crossB`) from the honest label
    list and give the opcodes of the closed form (`Legacy.pushItems`, `Legacy.crossC`).

    Plan of the proofs. The label lists are explicit (`Legacy.labRep`, `Legacy.labCross`) and
    their labels pairwise distinct, so every depth `idxOf x` is the length of the part above
    `x`. The loops are `List.forIn` over a list; `forIn_push` is a lemma for a generic loop body
    that pushes labels and emits opcodes, by induction on the list. The pushes are three such
    loops (`pushB_eq` writes `Legacy.pushB` with `pAt`, `JAt`, `Ni`, `off` of the layout); the
    opcodes are then `Legacy.pushItems` reversed (`push_vecs`, `push_list`). A crossed block is
    four rolls from `Pre ++ [B, A, T, S] ++ R` (`crossB_gen`), and `Pre` has the length `C - 2`
    (`crossPre_length`). -/
namespace Introspection.PQSB.Script
open Impl

namespace Legacy
variable (L : Legacy)

/-! ## The steps of the builder -/

private theorem run_pure' {α : Type} (a : α) (s : List Label × List Op) :
    (pure a : Build α).run s = (a, s) := rfl

private theorem run_emit (o : List Op) (s : List Label × List Op) :
    (emit o).run s = ((), (s.1, s.2 ++ o)) := rfl

private theorem run_lpush (x : Label) (s : List Label × List Op) :
    (lpush x).run s = ((), (x :: s.1, s.2)) := rfl

private theorem run_lpop (n : ℕ) (s : List Label × List Op) :
    (lpop n).run s = ((), (s.1.drop n, s.2)) := rfl

private theorem run_lroll (x : Label) (s : List Label × List Op) :
    (lroll x).run s = (s.1.idxOf x, (x :: s.1.eraseIdx (s.1.idxOf x), s.2)) := rfl

/-- A loop whose iteration `x` pushes the labels `g x` (the last pushed on top) and emits the
    opcodes `f x`: after the list `xs`, the labels of the last iteration are on top. -/
private theorem forIn_push {α : Type} (xs : List α) (f : α → List Op) (g : α → List Label)
    (body : α → PUnit → Build (ForInStep PUnit))
    (h : ∀ x s, (body x PUnit.unit).run s =
      (ForInStep.yield PUnit.unit, (g x ++ s.1, s.2 ++ f x)))
    (s : List Label × List Op) :
    (forIn xs PUnit.unit body).run s =
      (PUnit.unit, (xs.reverse.flatMap g ++ s.1, s.2 ++ xs.flatMap f)) := by
  have := forIn_run xs body (fun k => (xs.take k).reverse.flatMap g ++ s.1) f
    (fun k hk ops => by
      have e : xs.take (k + 1) = xs.take k ++ [xs[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
      show (body xs[k] PUnit.unit).run (_, ops) = (ForInStep.yield PUnit.unit,
        ((xs.take (k + 1)).reverse.flatMap g ++ s.1, ops ++ f xs[k]))
      rw [h, e]
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons, List.append_assoc]) s.2
  simpa using this

/-! ## The pushes -/

/-- `Legacy.pushB` with the layout's `pAt`, `JAt`, `Ni`, `off` in place of its local lets. -/
private theorem pushB_eq (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) :
    L.pushB J p = (do
      for i in [3, 2, 1] do
        for j in (List.range (L.Ni i)).reverse do
          emit [.push (L.pAt p (L.off i + j))]
          lpush (.P i j)
      emit [.push floorB]
      lpush .floor
      for e in (List.range L.K).reverse do
        emit [.push (L.JAt J e)]
        lpush (.J (e + 1))
        emit [.push (L.pAt p (L.S + e))]
        lpush (.C (e + 1)) : Build Unit) := rfl

/-- The labels after the pushes. -/
private theorem push_labels :
    (List.range L.K).reverse.reverse.flatMap (fun e => [Label.C (e + 1), Label.J (e + 1)]) ++
      (Label.floor :: (([3, 2, 1] : List ℕ).reverse.flatMap
        (fun i => (List.range (L.Ni i)).reverse.reverse.flatMap fun j => [Label.P i j]) ++
        L.start)) = L.labRep 1 := by
  simp [labRep, Legacy.start, auxLab, scLab, p0Lab, retLab, grpLab, G, ti, List.range_succ,
    ← List.map_eq_flatMap]
  rfl

private theorem rev_range_add {β : Type} (F : ℕ → β) (a b : ℕ) :
    (List.range (a + b)).reverse.map F =
      (List.range b).reverse.map (fun j => F (a + j)) ++ (List.range a).reverse.map F := by
  simp [List.range_add, List.reverse_append, Function.comp_def]

/-- The pushes of the three vectors are the scalar commitments of `vecs 1 4`, last first. -/
private theorem push_vecs (p : Fin (L.S + L.K) → Bytes) :
    ([3, 2, 1] : List ℕ).flatMap (fun i => (List.range (L.Ni i)).reverse.flatMap
        fun j => [Op.push (L.pAt p (L.off i + j))]) =
      ((L.vecs 1 4).map (L.pAt p)).reverse.map Op.push := by
  have h2 : L.off 2 = L.off 1 + L.Ni 1 := L.off_succ 1
  have h3 : L.off 3 = L.off 2 + L.Ni 2 := L.off_succ 2
  have h4 : L.off 4 = L.off 3 + L.Ni 3 := L.off_succ 3
  have e : L.off 4 - L.off 1 = (L.Ni 1 + L.Ni 2) + L.Ni 3 := by omega
  simp only [vecs, e, ← List.map_eq_flatMap, List.map_map, ← List.map_reverse]
  rw [rev_range_add _ (L.Ni 1 + L.Ni 2) (L.Ni 3), rev_range_add _ (L.Ni 1) (L.Ni 2)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h3, h2, Function.comp,
    Nat.add_assoc]
  rfl

/-- The pushes of the list are its items `C_e, J_e`, last first. -/
private theorem push_list (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) :
    ((auxTags L.K []).map (L.val p J)).reverse.map Op.push =
      (List.range L.K).reverse.flatMap
        (fun e => [Op.push (L.JAt J e), Op.push (L.pAt p (L.S + e))]) := by
  simp [auxTags, List.map_flatMap, List.reverse_flatMap, Function.comp_def, val]

/-- The opcodes of the pushes. -/
private theorem push_ops (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) :
    ([3, 2, 1] : List ℕ).flatMap (fun i => (List.range (L.Ni i)).reverse.flatMap
        fun j => [Op.push (L.pAt p (L.off i + j))]) ++ (Op.push floorB ::
      (List.range L.K).reverse.flatMap
        (fun e => [Op.push (L.JAt J e), Op.push (L.pAt p (L.S + e))])) =
      pushes (L.pushItems p J) := by
  rw [L.push_vecs p, ← L.push_list J p]
  simp [pushes, pushItems, region, List.map_map, Function.comp_def, val]

/-- `Legacy.restB`'s pushes write the pushes of `pushItems` and leave the labels of slot 1:
    the list (`C_e` above `J_e`), the floor, vectors 1 to 3, then `Legacy.start`. -/
theorem pushB_run (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) (ops : List Op) :
    (L.pushB J p).run (L.start, ops) = ((), (L.labRep 1, ops ++ pushes (L.pushItems p J))) := by
  rw [pushB_eq]
  rw [run_bind_of (forIn_push ([3, 2, 1] : List ℕ)
    (fun i => (List.range (L.Ni i)).reverse.flatMap fun j =>
      [Op.push (L.pAt p (L.off i + j))])
    (fun i => (List.range (L.Ni i)).reverse.reverse.flatMap fun j => [Label.P i j]) _ ?hA _)]
  rotate_left
  · intro i s
    rw [run_bind_of (forIn_push _ (fun j => [Op.push (L.pAt p (L.off i + j))])
      (fun j => [Label.P i j]) _ ?hB _)]
    · rfl
    · intro j s
      rw [run_bind_of (run_emit _ _), run_bind_of (run_lpush _ _), run_pure']
      simp
  · rw [run_bind_of (run_emit _ _), run_bind_of (run_lpush _ _)]
    rw [run_bind_of (forIn_push _
      (fun e => [Op.push (L.JAt J e), Op.push (L.pAt p (L.S + e))])
      (fun e => [Label.C (e + 1), Label.J (e + 1)]) _ ?hC _)]
    rotate_left
    · intro e s
      rw [run_bind_of (run_emit _ _), run_bind_of (run_lpush _ _), run_bind_of (run_emit _ _),
        run_bind_of (run_lpush _ _), run_pure']
      simp
    · rw [run_pure']
      dsimp only
      refine Prod.ext rfl (Prod.ext L.push_labels ?_)
      simp only [List.append_assoc, List.singleton_append]
      rw [L.push_ops J p]

/-! ## The crossed blocks -/

/-- The labels of `labCross` below the blocks: the list, the floor, the scalar and `p0`
    commitments, `B0` and `Σ0`. -/
private def crossPre : List Label :=
  auxLab L.K (L.G 4) ++ [Label.floor] ++ L.scLab 4 ++ L.p0Lab ++ [Label.B 0, Label.S 0]

/-- Item `T_i` of a block is at depth `C = |Pre| + 2`. -/
private theorem crossPre_length (hL : L.Ok) : L.crossPre.length + 2 = L.Cx := by
  have hG : L.G 4 = L.tsum := by
    simp [G, tsum, ti, List.range_succ]
    omega
  have h1 := length_auxLab L.K (L.G 4)
  have h2 := hL.t_le
  have n0 := hL.N_pos 0
  have n1 := hL.N_pos 1
  have n2 := hL.N_pos 2
  have n3 := hL.N_pos 3
  simp [crossPre, scLab, p0Lab, Cx, Legacy.S, Ni]
  omega

private theorem mem_auxLab {K g : ℕ} {x : Label} (h : x ∈ auxLab K g) :
    (∃ e, x = Label.C e) ∨ ∃ e, x = Label.J e := by
  simp only [auxLab, List.mem_flatMap, List.mem_range] at h
  obtain ⟨e, -, he⟩ := h
  split_ifs at he
  · simp at he; exact Or.inl ⟨_, he⟩
  · simp at he
    rcases he with he | he
    · exact Or.inl ⟨_, he⟩
    · exact Or.inr ⟨_, he⟩

/-- The blocks' labels of slot `i ≥ 1` are not below them. -/
private theorem crossPre_not_mem {i : ℕ} (hi : 1 ≤ i) :
    Label.B i ∉ L.crossPre ∧ Label.A i ∉ L.crossPre ∧ Label.T i ∉ L.crossPre ∧
      Label.S i ∉ L.crossPre := by
  have key : ∀ x ∈ L.crossPre, (∃ e, x = Label.C e) ∨ (∃ e, x = Label.J e) ∨
      x = Label.floor ∨ (∃ a j, x = Label.P a j) ∨ x = Label.B 0 ∨ x = Label.S 0 := by
    intro x hx
    simp only [crossPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx | hx)
    · rcases mem_auxLab hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl hx))
    · simp only [scLab, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨a, -, j, -, rfl⟩ := hx
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, j, rfl⟩)))
    · simp only [p0Lab, List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, j + 1, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rcases key _ h with ⟨e, he⟩ | ⟨e, he⟩ | he | ⟨a, j, he⟩ | he | he <;> simp at he <;> omega

/-- `labCross i` is `Pre`, the block of slot `i`, then the blocks of the slots after it. -/
private theorem labCross_split {i m : ℕ} (hm : 4 - i = m + 1) :
    L.labCross i = L.crossPre ++ [Label.B i, Label.A i, Label.T i, Label.S i] ++
      (List.range m).flatMap (fun a => [Label.B (a + (i + 1)), Label.A (a + (i + 1)),
        Label.T (a + (i + 1)), Label.S (a + (i + 1))]) := by
  have e : ∀ a : ℕ, a.succ + i = a + (i + 1) := fun a => by omega
  rw [labCross, hm, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [crossPre, List.append_assoc, Nat.zero_add, e]

/-- A crossed block: four rolls from the depths `|Pre| + 2, |Pre| + 2, |Pre| + 3, |Pre| + 3`,
    then the four labels are popped. -/
private theorem crossB_gen (i : ℕ) (Pre R : List Label) (ops : List Op)
    (hB : Label.B i ∉ Pre) (hA : Label.A i ∉ Pre) (hT : Label.T i ∉ Pre)
    (hS : Label.S i ∉ Pre) :
    (crossB i).run (Pre ++ [Label.B i, Label.A i, Label.T i, Label.S i] ++ R, ops) =
      ((), (Pre ++ R, ops ++ crossOps (Pre.length + 2) (decide (i = 3)))) := by
  have d1 : (Pre ++ [Label.B i, Label.A i, Label.T i, Label.S i] ++ R).idxOf (Label.T i) =
      Pre.length + 2 := by
    simp [List.idxOf_append, hT]; omega
  have l1 : (Pre ++ [Label.B i, Label.A i, Label.T i, Label.S i] ++ R).eraseIdx
      (Pre.length + 2) = Pre ++ [Label.B i, Label.A i, Label.S i] ++ R := by
    simp [List.eraseIdx_append]
  have d2 : (Label.T i :: (Pre ++ [Label.B i, Label.A i, Label.S i] ++ R)).idxOf (Label.A i) =
      Pre.length + 2 := by
    simp [List.idxOf_append, hA]; omega
  have l2 : (Label.T i :: (Pre ++ [Label.B i, Label.A i, Label.S i] ++ R)).eraseIdx
      (Pre.length + 2) = Label.T i :: (Pre ++ [Label.B i, Label.S i] ++ R) := by
    simp [List.eraseIdx_append]
  have d3 : (Label.A i :: Label.T i :: (Pre ++ [Label.B i, Label.S i] ++ R)).idxOf
      (Label.S i) = Pre.length + 3 := by
    simp [List.idxOf_append, hS]; omega
  have l3 : (Label.A i :: Label.T i :: (Pre ++ [Label.B i, Label.S i] ++ R)).eraseIdx
      (Pre.length + 3) = Label.A i :: Label.T i :: (Pre ++ [Label.B i] ++ R) := by
    simp [List.eraseIdx_append]
  have d4 : (Label.S i :: Label.A i :: Label.T i :: (Pre ++ [Label.B i] ++ R)).idxOf
      (Label.B i) = Pre.length + 3 := by
    simp [List.idxOf_append, hB]
  have l4 : (Label.S i :: Label.A i :: Label.T i :: (Pre ++ [Label.B i] ++ R)).eraseIdx
      (Pre.length + 3) = Label.S i :: Label.A i :: Label.T i :: (Pre ++ R) := by
    simp [List.eraseIdx_append]
  unfold crossB
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  rw [run_bind_of (run_emit _ _), run_bind_of (run_lroll _ _)]
  simp only [d1, l1]
  rw [run_bind_of (run_emit _ _), run_bind_of (run_lroll _ _)]
  simp only [d2, l2]
  rw [run_bind_of (run_emit _ _), run_bind_of (run_lroll _ _)]
  simp only [d3, l3]
  rw [run_bind_of (run_emit _ _), run_bind_of (run_lroll _ _)]
  simp only [d4, l4]
  rw [run_bind_of (run_emit _ _), run_bind_of (run_emit _ _), run_lpop]
  simp [crossOps]

/-- `Legacy.restB`'s crossed block of slot `i` rolls `T_i, A_i, Σ_i, B_i` from the depths
    `C, C, C + 1, C + 1` (`Cx`) and leaves the labels of the next block. -/
theorem crossB_run (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (ops : List Op) :
    (crossB i).run (L.labCross i, ops) = ((), (L.labCross (i + 1), ops ++ L.crossC i)) := by
  obtain ⟨m, hm⟩ : ∃ m, 4 - i = m + 1 := ⟨3 - i, by omega⟩
  have hm' : 4 - (i + 1) = m := by omega
  obtain ⟨hB, hA, hT, hS⟩ := L.crossPre_not_mem hi1
  have h2 : L.labCross (i + 1) = L.crossPre ++ (List.range m).flatMap
      (fun a => [Label.B (a + (i + 1)), Label.A (a + (i + 1)), Label.T (a + (i + 1)),
        Label.S (a + (i + 1))]) := by
    rw [labCross, hm']
    rfl
  rw [L.labCross_split hm, h2, crossB_gen i _ _ ops hB hA hT hS, crossC,
    ← L.crossPre_length hL]

end Legacy

end Introspection.PQSB.Script
