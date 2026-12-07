import Introspection.Legacy.FavillaFirst.Basic

/-! Legacy: the first Favilla model (issue #7 of PQSB), the symmetry of the capped rejection
    sampler.

    Superseded by the sampler of the KEY model (`FavKey.firstTry` with a `Symmetric` decoding,
    `Chain/FavKeySample.lean`; `keyTry_symmetric` in `PQSB/FavillaKeyMask.lean`), which is the
    sampler of `pqv.c`: this file is about the sampler of issue #7, which returns a value when
    no try is accepted. Kept for traceability, with the same full names and statements as before
    the move (Axel's rule: superseded Lean is moved here, not deleted).

    * `scalars_const`: when every block lies inside or outside each free part (`hblk`), two
      vectors of scalars with the same blocks have the same probability.
    * `scalars_mass_le`: when every free part has at least `m` values, the scalar of entry
      `i` takes the value `y` with probability at most
      `Pr[y lies in the free part of the cell of i]/m + 1/|Y|`.

    Proof plan. Both by permuting the values of the scalar items (`permVals`), which keeps the
    cells (`cellsOf_permVals`) and the uniform law (`prEvent_uniform_perm`, `draw` is `$ᵗ`).
    * `scalars_const`: `σ i = Equiv.swap (s i) (s' i)` keeps every free part (`hblk` with
      `h`), so `scalars (permVals σ v) = fun i => σ i (scalars v i)` (`scalars_permVals`), and
      `scalars v = s ↔ scalars (permVals σ v) = s'` (`Equiv.swap_apply_left`,
      `Equiv.swap_apply_of_ne_of_ne` and injectivity of `σ i`).
    * `scalars_mass_le`: split on the cell `γ` of entry `i` (`prEvent_bind_eq_sum` on `Γ`, or
      `∑ γ, Pr[cellsOf v i = γ ∧ ...]`). For `y ∈ free γ`, swapping `y` with any `y' ∈ free γ`
      in the values of entry `i` alone shows
      `Pr[cellsOf v i = γ ∧ scalars v i = y] = Pr[cellsOf v i = γ ∧ scalars v i = y']`; these
      events are disjoint in `y'`, so each is at most `Pr[cellsOf v i = γ]/|free γ|
      ≤ Pr[cellsOf v i = γ]/m`, and the sum over `γ` with `y ∈ free γ` is
      `Pr[y ∈ free (cellsOf v i)]/m`. Off its free part a scalar is the value of the last
      item (`pick_eq_last`), so `Pr[y ∉ free (cellsOf v i) ∧ scalars v i = y]
      ≤ Pr[v (.inr (i, Fin.last C)) = y] = 1/|Y|` (`SampleableType.prEvent_uniformSample`,
      counting). -/

namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

variable {Y Γ I Λb : Type} [Fintype Y] [DecidableEq Y] [SampleableType Y] [Fintype I]
  {E C : ℕ} (free : Γ → Finset Y) (cells : (I → Y) → Fin E → Γ)

omit [Fintype Y] [SampleableType Y] in
/-- A transposition of two values both inside or both outside `F` keeps `F`. -/
private theorem swap_mem_iff {F : Finset Y} {a b : Y} (h : a ∈ F ↔ b ∈ F) (y : Y) :
    Equiv.swap a b y ∈ F ↔ y ∈ F := by
  rcases eq_or_ne y a with rfl | ha
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne y b with rfl | hb
  · rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

omit [Fintype Y] [SampleableType Y] [Fintype I] in
/-- A transposition that keeps the free part of the cell of entry `i` commutes with its
    scalar. -/
private theorem scalars_swap (v : Item I E C → Y) (i : Fin E) {a b : Y}
    (h : a ∈ free (cellsOf cells v i) ↔ b ∈ free (cellsOf cells v i)) :
    scalars free cells (permVals (fun _ => Equiv.swap a b) v) i =
      Equiv.swap a b (scalars free cells v i) :=
  pick_perm _ (swap_mem_iff h) _

omit [DecidableEq Y] in
/-- The draw of the values is invariant under a permutation. -/
private theorem prEvent_draw_perm (T : Equiv.Perm (Item I E C → Y))
    {p q : (Item I E C → Y) → Prop} (h : ∀ v, p v ↔ q (T v)) :
    Pr{let v ← draw (Item I E C) Y}[p v] = Pr{let v ← draw (Item I E C) Y}[q v] := by
  classical
  exact (prEvent_congr _ _ _ h).trans (prEvent_uniform_perm T q)

/-- Two vectors of scalars with the same blocks have the same probability. -/
theorem scalars_const (blk : Y → Λb)
    (hblk : ∀ γ y y', blk y = blk y' → (y ∈ free γ ↔ y' ∈ free γ))
    (s s' : Fin E → Y) (h : blkV blk s = blkV blk s') :
    Pr{let v ← draw (Item I E C) Y}[scalars free cells v = s] =
      Pr{let v ← draw (Item I E C) Y}[scalars free cells v = s'] := by
  refine prEvent_draw_perm (permVals fun i => Equiv.swap (s i) (s' i)) fun v => ?_
  simp only [funext_iff, scalars_permVals free cells (fun i => Equiv.swap (s i) (s' i)) v
    (fun i => swap_mem_iff (hblk _ _ _ (congrFun h i))), Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_right]

/-- A scalar takes a value with probability at most the probability that the value lies in
    the free part of its cell, over `m`, plus `1/|Y|`. -/
theorem scalars_mass_le [Fintype Γ] (m : ℕ) (hm : ∀ γ, m ≤ (free γ).card) (i : Fin E) (y : Y) :
    Pr{let v ← draw (Item I E C) Y}[scalars free cells v i = y] ≤
      Pr{let v ← draw (Item I E C) Y}[y ∈ free (cellsOf cells v i)] * (m : ℝ≥0∞)⁻¹ +
        (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  classical
  -- The value of the last item of entry `i` takes each value with the same probability.
  have hlast : Pr{let v ← draw (Item I E C) Y}[v (.inr (i, Fin.last C)) = y] ≤
      (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    have heq : ∀ y', Pr{let v ← draw (Item I E C) Y}[v (.inr (i, Fin.last C)) = y'] =
        Pr{let v ← draw (Item I E C) Y}[v (.inr (i, Fin.last C)) = y] := fun y' =>
      prEvent_draw_perm (permVals fun _ => Equiv.swap y y') fun v => by
        simp only [permVals_inr, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have hsum : ∑ y', Pr{let v ← draw (Item I E C) Y}[v (.inr (i, Fin.last C)) = y'] ≤ 1 := by
      rw [← prEvent_exists_finset_eq_sum Finset.univ _
        (fun y' (v : Item I E C → Y) => v (.inr (i, Fin.last C)) = y')
        fun _ _ _ _ _ h h' => h.symm.trans h']
      exact prEvent_le_one _
    rw [Finset.sum_congr rfl fun y' _ => heq y', Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    rwa [ENNReal.le_inv_iff_mul_le, mul_comm]
  -- Within a cell, the scalar takes each value of the free part with the same probability.
  have hcell : ∀ γ, y ∈ free γ → (m : ℝ≥0∞) *
      Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ ∧ scalars free cells v i = y] ≤
        Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ] := by
    intro γ hy
    have heq : ∀ y' ∈ free γ,
        Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ ∧ scalars free cells v i = y'] =
          Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ ∧ scalars free cells v i = y] :=
      fun y' hy' => prEvent_draw_perm (permVals fun _ => Equiv.swap y y') fun v => by
        refine and_congr_right fun hc => ?_
        have hc' : cellsOf cells v i = γ := hc
        rw [scalars_swap free cells v i (a := y) (b := y')
          (by rw [hc']; exact iff_of_true hy hy'), Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have hsum : ∑ y' ∈ free γ,
        Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ ∧ scalars free cells v i = y'] ≤
          Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ] := by
      rw [← prEvent_exists_finset_eq_sum _ _
        (fun y' v => cellsOf cells v i = γ ∧ scalars free cells v i = y')
        fun _ _ _ _ _ h h' => h.2.symm.trans h'.2]
      exact prEvent_mono _ _ _ fun v ⟨_, _, h⟩ => h.1
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul] at hsum
    exact le_trans (by gcongr; exact_mod_cast hm γ) hsum
  -- Summed over the cells whose free part holds `y`.
  have hin : (m : ℝ≥0∞) * Pr{let v ← draw (Item I E C) Y}[scalars free cells v i = y ∧
      y ∈ free (cellsOf cells v i)] ≤
        Pr{let v ← draw (Item I E C) Y}[y ∈ free (cellsOf cells v i)] := by
    let G := Finset.univ.filter fun γ => y ∈ free γ
    calc (m : ℝ≥0∞) * Pr{let v ← draw (Item I E C) Y}[scalars free cells v i = y ∧
          y ∈ free (cellsOf cells v i)]
        ≤ (m : ℝ≥0∞) * ∑ γ ∈ G,
          Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ ∧ scalars free cells v i = y] := by
          gcongr
          refine (prEvent_mono _ _ (fun v => ∃ γ ∈ G,
            cellsOf cells v i = γ ∧ scalars free cells v i = y) fun v h => ⟨_,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩, rfl, h.1⟩).trans ?_
          exact prEvent_exists_finset_le _ _ _
      _ = ∑ γ ∈ G, (m : ℝ≥0∞) *
          Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ ∧ scalars free cells v i = y] :=
          Finset.mul_sum ..
      _ ≤ ∑ γ ∈ G, Pr{let v ← draw (Item I E C) Y}[cellsOf cells v i = γ] :=
          Finset.sum_le_sum fun γ hγ => hcell γ (Finset.mem_filter.1 hγ).2
      _ = Pr{let v ← draw (Item I E C) Y}[∃ γ ∈ G, cellsOf cells v i = γ] :=
          (prEvent_exists_finset_eq_sum _ _ (fun γ v => cellsOf cells v i = γ)
            fun _ _ _ _ _ h h' => h.symm.trans h').symm
      _ ≤ Pr{let v ← draw (Item I E C) Y}[y ∈ free (cellsOf cells v i)] :=
          prEvent_mono _ _ _ fun v ⟨γ, hγ, h⟩ => by rw [h]; exact (Finset.mem_filter.1 hγ).2
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not _ (fun v => scalars free cells v i = y)
    fun v => y ∈ free (cellsOf cells v i)]
  refine add_le_add ?_ ((prEvent_mono _ _ _ fun v h => ?_).trans hlast)
  · have hx := prEvent_mono (draw (Item I E C) Y)
      (fun v => scalars free cells v i = y ∧ y ∈ free (cellsOf cells v i))
      (fun v => y ∈ free (cellsOf cells v i)) fun _ h => h.2
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [Nat.cast_zero, ENNReal.inv_zero]
      exact hx.trans (le_mul_of_one_le_right' le_top)
    · rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hm0.ne'))
        (Or.inl (ENNReal.natCast_ne_top m)), mul_comm]
      exact hin
  · have hs : scalars free cells v i ∉ free (cellsOf cells v i) := h.1 ▸ h.2
    exact (pick_eq_last _ hs).symm.trans h.1

end Fav

end Introspection.Malleable.Chain
