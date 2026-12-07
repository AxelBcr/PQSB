import Introspection.PQSB.LegacyImplLabels

/-! The closed form of the PQSB-legacy lock, part C: the selectors of slot `i`.

    Plan of the proof. Induction on `k ≤ t_i` from `labSel i 0`: selector `k` finds `idx i k`
    at `ζ_i + t_i - k` (above it: `k + 2` copies, the region with `G_i + k` dummies taken,
    `ζ_i - 1 - k` labels in all with the retained ones, then `idx i (t_i - 1) .. idx i (k + 1)`),
    then `opn i k` at `ζ_i + 2 t_i + 1 - 2k` (two more labels on top, `t_i - k - 1` indices
    left), drops three labels and takes `J (G_i + k + 1)`, the first dummy not yet taken
    (`G_i + k < K` by `t_1 + t_2 + t_3 ≤ K`), as a copy on top: `labSel i (k + 1)`. -/
namespace Introspection.PQSB.Script
open Impl

namespace Legacy
variable (L : Legacy)

/-! ## The label model, step by step -/

/-- One selector of `Legacy.repList`: it rolls the index `x`, the opening `y`, the dummy `z`. -/
private def selBody (i : ℕ) (x y z : Label) : Build (ForInStep PUnit) := do
  let d ← lroll x
  emit [numOp d, .roll, .dup, .pick]
  lpush .copy
  let d ← lroll y
  emit ([numOp d, .roll] ++ openOps i ++ [.equalVerify, .roll])
  lpop 3
  let _ ← lroll z
  modify fun y => (.copy :: y.1.drop 1, y.2)
  pure (.yield ⟨⟩)

private theorem lroll_bind {β : Type} (x : Label) (f : ℕ → Build β) (l : List Label)
    (ops : List Op) :
    (lroll x >>= f).run (l, ops) = (f (l.idxOf x)).run (x :: l.eraseIdx (l.idxOf x), ops) :=
  rfl

private theorem emit_bind {β : Type} (o : List Op) (f : Unit → Build β) (l : List Label)
    (ops : List Op) : (emit o >>= f).run (l, ops) = (f ()).run (l, ops ++ o) := rfl

private theorem lpush_bind {β : Type} (x : Label) (f : Unit → Build β) (l : List Label)
    (ops : List Op) : (lpush x >>= f).run (l, ops) = (f ()).run (x :: l, ops) := rfl

private theorem lpop_bind {β : Type} (n : ℕ) (f : Unit → Build β) (l : List Label)
    (ops : List Op) : (lpop n >>= f).run (l, ops) = (f ()).run (l.drop n, ops) := rfl

private theorem modify_bind {β : Type} (g : List Label × List Op → List Label × List Op)
    (f : Unit → Build β) (s : List Label × List Op) :
    (modify g >>= f).run s = (f ()).run (g s) := rfl

private theorem idxOf_mid {a : Label} {A : List Label} (B : List Label) (h : a ∉ A) :
    (A ++ a :: B).idxOf a = A.length := by
  rw [List.idxOf_append]; simp [h]

private theorem eraseIdx_mid (A : List Label) (a : Label) (B : List Label) :
    (A ++ a :: B).eraseIdx A.length = A ++ B := by
  rw [List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self, List.eraseIdx_cons_zero]

/-- A selector on `U1 ++ z :: U2 ++ x :: V ++ y :: W`: it rolls `x` and `y` from the depths
    `d1`, `d2`, drops them with the copy, and takes `z` as the new copy. -/
private theorem body_run (i : ℕ) (x y z : Label) (U1 U2 V W : List Label) (ops : List Op)
    (d1 d2 : ℕ) (hx : x ∉ U1 ++ z :: U2) (hy : y ∉ U1 ++ z :: U2 ++ V) (hyx : y ≠ x)
    (hyc : y ≠ .copy) (hz : z ∉ U1) (h1 : U1.length + 1 + U2.length = d1)
    (h2 : d1 + V.length + 2 = d2) :
    (selBody i x y z).run (U1 ++ z :: U2 ++ x :: (V ++ y :: W), ops) =
      (.yield ⟨⟩, (.copy :: (U1 ++ U2 ++ V ++ W),
        ops ++ ([numOp d1, .roll, .dup, .pick, numOp d2, .roll] ++ openOps i ++
          [.equalVerify, .roll]))) := by
  have hy' : y ∉ .copy :: x :: (U1 ++ z :: U2 ++ V) := by
    simp only [List.mem_cons, not_or]; exact ⟨hyc, hyx, hy⟩
  have e1 : (U1 ++ z :: U2).length = d1 := by simp; omega
  have e2 : (Label.copy :: x :: (U1 ++ z :: U2 ++ V)).length = d2 := by simp; omega
  unfold selBody
  rw [lroll_bind, idxOf_mid _ hx, eraseIdx_mid, e1, emit_bind, lpush_bind, lroll_bind,
    show Label.copy :: x :: (U1 ++ z :: U2 ++ (V ++ y :: W)) =
      (Label.copy :: x :: (U1 ++ z :: U2 ++ V)) ++ y :: W by simp,
    idxOf_mid _ hy', eraseIdx_mid, e2, emit_bind, lpop_bind,
    show List.drop 3 (y :: ((Label.copy :: x :: (U1 ++ z :: U2 ++ V)) ++ W)) =
      U1 ++ z :: (U2 ++ V ++ W) by simp,
    lroll_bind, idxOf_mid _ hz, eraseIdx_mid, modify_bind]
  simp
  rfl

/-- The loop of `Legacy.repList`, one selector per step. -/
private theorem forIn_range (f : ℕ → PUnit → Build (ForInStep PUnit)) (lab : ℕ → List Label)
    (opsOf : ℕ → List Op) (n : ℕ)
    (hf : ∀ k < n, ∀ ops, (f k ⟨⟩).run (lab k, ops) =
      (.yield ⟨⟩, (lab (k + 1), ops ++ opsOf k))) :
    ∀ m s ops, s + m = n → (forIn (List.range' s m) ⟨⟩ f).run (lab s, ops) =
      (⟨⟩, (lab n, ops ++ (List.range' s m).flatMap opsOf)) := by
  intro m s ops hs
  have := forIn_run (List.range' s m) f (fun k => lab (s + k)) opsOf
    (fun k hk ops => by
      have hk' : k < m := by simpa using hk
      simpa [List.getElem_range', Nat.add_assoc] using hf (s + k) (by omega) ops) ops
  simpa [hs] using this

/-! ## The labels of the list -/

private theorem flatMap_congr' {l : List ℕ} {f g : ℕ → List Label} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

private theorem auxLab_not_mem {K g : ℕ} {x : Label} (hC : ∀ e, x ≠ .C e)
    (hJ : ∀ e, x ≠ .J e) : x ∉ auxLab K g := by
  unfold auxLab
  simp only [List.mem_flatMap, not_exists, not_and]
  intro e _
  split <;> simp [hC, hJ]

/-- Taking the dummy of entry `g` (`g < K`): `J (g + 1)` sits below the `g + 1` commitments
    `C 1 .. C (g + 1)`. -/
private theorem auxLab_split {K g : ℕ} (hg : g < K) :
    ∃ A1 A2 : List Label, auxLab K g = A1 ++ .J (g + 1) :: A2 ∧ auxLab K (g + 1) = A1 ++ A2 ∧
      A1.length = g + 1 ∧ A1.length + 1 + A2.length = 2 * K - g ∧ .J (g + 1) ∉ A1 := by
  obtain ⟨r, rfl⟩ : ∃ r, K = g + 1 + r := ⟨K - (g + 1), by omega⟩
  have key : ∀ g', g ≤ g' → g' ≤ g + 1 → auxLab (g + 1 + r) g' =
      (List.range g).map (fun e => Label.C (e + 1)) ++
        (if g < g' then [.C (g + 1)] else [.C (g + 1), .J (g + 1)]) ++
        (List.range r).flatMap (fun e => [.C (g + 1 + e + 1), .J (g + 1 + e + 1)]) := by
    intro g' h1 h2
    have e1 : (List.range g).flatMap (fun e => if e < g' then [Label.C (e + 1)] else
        [.C (e + 1), .J (e + 1)]) = (List.range g).map (fun e => Label.C (e + 1)) := by
      rw [List.map_eq_flatMap]
      exact flatMap_congr' fun a ha => by simp at ha; simp [show a < g' by omega]
    have e3 : ((List.range r).map (g + 1 + ·)).flatMap (fun e => if e < g' then
        [Label.C (e + 1)] else [.C (e + 1), .J (e + 1)]) =
        (List.range r).flatMap (fun e => [.C (g + 1 + e + 1), .J (g + 1 + e + 1)]) := by
      rw [List.flatMap_map]
      exact flatMap_congr' fun a _ => by simp [show ¬ g + 1 + a < g' by omega]
    unfold auxLab
    rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, e1, e3,
      List.flatMap_singleton]
  have hT : ∀ r', ((List.range r').flatMap
      (fun e => [Label.C (g + 1 + e + 1), .J (g + 1 + e + 1)])).length = 2 * r' := by
    intro r'
    induction r' with
    | zero => rfl
    | succ r' ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
  refine ⟨(List.range g).map (fun e => Label.C (e + 1)) ++ [.C (g + 1)],
    (List.range r).flatMap (fun e => [.C (g + 1 + e + 1), .J (g + 1 + e + 1)]),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [key g (Nat.le_refl _) (by omega)]; simp
  · rw [key (g + 1) (by omega) (Nat.le_refl _)]; simp
  · simp
  · rw [hT]; simp; omega
  · simp

/-- The indices (or openings) `k .. t - 1` of a slot: the last one, `k`, is at the bottom. -/
private theorem rev_split (f : ℕ → Label) (n k : ℕ) (h : k < n) :
    (List.range (n - k)).reverse.map (fun j => f (j + k)) =
      (List.range (n - (k + 1))).reverse.map (fun j => f (j + (k + 1))) ++ [f k] := by
  rw [show n - k = n - (k + 1) + 1 by omega, List.range_succ_eq_map]
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Nat.zero_add,
    List.map_reverse, List.map_map]
  congr 2
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  congr 1
  omega

/-- Selector `k` of slot `i` from `labSel i k`. -/
private theorem step_run (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) {k : ℕ}
    (hk : k < L.ti i) (ops : List Op) :
    (selBody i (.idx i k) (.opn i k) (.J (L.G i + k + 1))).run (L.labSel i k, ops) =
      (.yield ⟨⟩, (L.labSel i (k + 1), ops ++ selOpsG (L.zeta i) (L.ti i) i k)) := by
  have hGt : L.G i + L.ti i ≤ L.K := by
    have := hL.t_le
    simp only [tsum] at this
    interval_cases i <;> simp [G, ti, List.range_succ] <;> omega
  have hM : (L.scLab (i + 1)).length + L.p0Lab.length + (retLab i).length = L.S + 3 * i - 3 := by
    have := hL.N_pos 0; have := hL.N_pos 1; have := hL.N_pos 2; have := hL.N_pos 3
    interval_cases i <;> simp [scLab, p0Lab, retLab, Ni, Legacy.S] <;> omega
  obtain ⟨A1, A2, hA, hA', hA1, hlen, hJ⟩ := auxLab_split (K := L.K) (g := L.G i + k) (by omega)
  have hcx : ∀ x : Label, (∀ e, x ≠ .C e) → (∀ e, x ≠ .J e) → x ∉ A1 ∧ x ∉ A2 := by
    intro x h1 h2
    have := auxLab_not_mem (K := L.K) (g := L.G i + k) h1 h2
    rw [hA] at this
    simp only [List.mem_append, List.mem_cons, not_or] at this
    exact ⟨this.1, this.2.2⟩
  have hl0 : L.labSel i k =
      List.replicate (k + 2) .copy ++ A1 ++ .J (L.G i + k + 1) :: (A2 ++ .floor ::
        (L.scLab (i + 1) ++ L.p0Lab ++ retLab i ++ (List.range (L.ti i - (k + 1))).reverse.map
          (fun j => Label.idx i (j + (k + 1))))) ++ .idx i k ::
        ((List.range (L.ti i - (k + 1))).reverse.map (fun j => Label.opn i (j + (k + 1))) ++
          .opn i k :: ((List.range (L.ti i)).reverse.map (.pub i) ++ [.B i, .A i, .T i, .S i] ++
            (List.range (3 - i)).flatMap fun a => L.grpLab (a + i + 1))) := by
    unfold labSel
    rw [hA, rev_split (Label.idx i) _ _ hk, rev_split (Label.opn i) _ _ hk]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl1 : L.labSel i (k + 1) =
      .copy :: (List.replicate (k + 2) .copy ++ A1 ++ (A2 ++ .floor ::
        (L.scLab (i + 1) ++ L.p0Lab ++ retLab i ++ (List.range (L.ti i - (k + 1))).reverse.map
          (fun j => Label.idx i (j + (k + 1))))) ++
        (List.range (L.ti i - (k + 1))).reverse.map (fun j => Label.opn i (j + (k + 1))) ++
          ((List.range (L.ti i)).reverse.map (.pub i) ++ [.B i, .A i, .T i, .S i] ++
            (List.range (3 - i)).flatMap fun a => L.grpLab (a + i + 1))) := by
    have hr : List.replicate (k + 1 + 2) Label.copy = .copy :: List.replicate (k + 2) .copy := rfl
    have hA'' : auxLab L.K (L.G i + (k + 1)) = A1 ++ A2 := hA'
    unfold labSel
    rw [hr, hA'']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hsc : ∀ x : Label, (∀ a j, x ≠ .P a j) → x ∉ L.scLab (i + 1) := fun x hx h => by
    unfold scLab at h
    obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
    exact hx a j rfl
  have hze : L.zeta i = 2 * L.K + L.S + 2 + 3 * (i - 1) - L.G i := rfl
  rw [hl0, body_run i _ _ _ _ _ _ _ ops (L.zeta i + L.ti i - k)
    (L.zeta i + 2 * L.ti i + 1 - 2 * k) ?hx ?hy (by simp) (by simp) ?hz ?h1 ?h2, hl1]
  · rfl
  case hx =>
    have := hcx (.idx i k) (by simp) (by simp)
    simp [hsc (.idx i k) (by simp), p0Lab, retLab, this.1, this.2]
    intro j _; omega
  case hy =>
    have := hcx (.opn i k) (by simp) (by simp)
    simp [hsc (.opn i k) (by simp), p0Lab, retLab, this.1, this.2]
    intro j _; omega
  case hz => simp [hJ]
  case h1 =>
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map,
      List.length_reverse, List.length_range]
    omega
  case h2 =>
    simp only [List.length_map, List.length_reverse, List.length_range]
    omega

/-- The selectors of slot `i` write `listOpsG ζ_i t_i i` and leave `labSel i t_i`. -/
theorem repList_run (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (ops : List Op) :
    (L.repList i).run (L.labSel i 0, ops) =
      ((), (L.labSel i (L.ti i), ops ++ listOpsG (L.zeta i) (L.ti i) i)) := by
  unfold repList listOpsG
  dsimp only
  rw [StateT.run_bind, List.range_eq_range',
    forIn_range _ (L.labSel i) (selOpsG (L.zeta i) (L.ti i) i) (L.ti i) ?hf (L.ti i) 0 ops
      (Nat.zero_add _)]
  · rfl
  case hf => intro k hk ops; exact L.step_run hL hi1 hi3 hk ops

end Legacy

end Introspection.PQSB.Script
