import Introspection.Malleable.Chain.FavBasic

/-! Favilla: the average guessing probability of a scalar given its block.

    * `sum_epsBlock_le`: when a scalar takes each value `y` with probability at most
      `Pr[y in its free part]/m + 1/|Y|` (`hmass`, `FavSymm.scalars_mass_le`), at most `nIn`
      blocks meet a free part and there are at most `nAll` blocks, the average of `epsBlock`
      under `blockLaw` is at most `E·(nIn/m + nAll/|Y|)`. Blocks need not lie inside or
      outside the free parts.

    Proof. Write every probability as a sum of point masses over the values `v`
    (`sum_prEvent_mul`) and exchange the sums: the average is
    `∑ i, ∑ y, Pr[scalars v i = y]/|fibre (blk y)|`. Bound each point mass by `hmass`. The
    values of a set `F`, each weighted by one over the size of its block, weigh at most
    `|F.image blk|` (`sum_inv_card_fibre_le`): with `F = univ` this gives `nAll/|Y|`, and with
    `F` the free part of the cell of `i` for each `v` it gives `nIn/m` after averaging over
    `v`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

/-- After a draw from a finite type, an event is the sum of the point masses where it holds. -/
private theorem prEvent_eq_sum {α : Type} [Fintype α] (mx : ProbComp α) (p : α → Prop)
    [DecidablePred p] :
    Pr{let x ← mx}[p x] = ∑ a, Pr{let x ← mx}[x = a] * if p a then 1 else 0 := by
  simpa only [bind_pure, prEvent_pure] using prEvent_bind_eq_sum_fintype mx pure p

/-- Linearity: a weighted sum of event probabilities is the average of the weighted sum of the
    events that hold. -/
private theorem sum_prEvent_mul {α β : Type} [Fintype α] [Fintype β] (mx : ProbComp α)
    (p : β → α → Prop) [∀ b a, Decidable (p b a)] (g : β → ℝ≥0∞) :
    ∑ b, Pr{let x ← mx}[p b x] * g b =
      ∑ a, Pr{let x ← mx}[x = a] * ∑ b, if p b a then g b else 0 := by
  calc _ = ∑ b, ∑ a, Pr{let x ← mx}[x = a] * if p b a then g b else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [prEvent_eq_sum mx (p b), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- The point masses of a computation sum to at most one. -/
private theorem sum_prEvent_eq_le {α : Type} [Fintype α] (mx : ProbComp α) :
    ∑ a, Pr{let x ← mx}[x = a] ≤ 1 := by
  have h := prEvent_eq_sum mx fun _ => True
  simp only [ite_true, mul_one] at h
  rw [← h]
  exact prEvent_le_one _

variable {Y Γ I Λb : Type} [Fintype Y] [DecidableEq Y] [SampleableType Y] [Fintype I]
  [Fintype Λb] [DecidableEq Λb] {E C : ℕ} (blk : Y → Λb) (free : Γ → Finset Y)
  (cells : (I → Y) → Fin E → Γ)

omit [DecidableEq Y] [SampleableType Y] [Fintype Λb] in
/-- The values of a set `F` weighted by one over the size of their block weigh at most the
    number of blocks that meet `F`. -/
private theorem sum_inv_card_fibre_le (F : Finset Y) :
    ∑ y ∈ F, ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ ≤ (F.image blk).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := F.image blk)
    fun y hy => Finset.mem_image_of_mem blk hy]
  refine (Finset.sum_le_sum fun c _ => ?_).trans (b := ∑ _c ∈ F.image blk, (1 : ℝ≥0∞)) ?_
  · calc _ = ∑ y ∈ F with blk y = c, ((fibre blk c).card : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
      _ ≤ ∑ y ∈ fibre blk c, ((fibre blk c).card : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ F))
      _ ≤ 1 := by rw [Finset.sum_const, nsmul_eq_mul]; exact ENNReal.mul_inv_le_one _
  · simp

/-- The average of `epsBlock` under the law of the blocks of the scalars. -/
theorem sum_epsBlock_le
    (m nIn nAll : ℕ)
    (hmass : ∀ i y, Pr{let v ← draw (Item I E C) Y}[scalars free cells v i = y] ≤
      Pr{let v ← draw (Item I E C) Y}[y ∈ free (cellsOf cells v i)] * (m : ℝ≥0∞)⁻¹ +
        (Fintype.card Y : ℝ≥0∞)⁻¹)
    (hnIn : ∀ γ, ((free γ).image blk).card ≤ nIn)
    (hnAll : (Finset.univ.image blk).card ≤ nAll) :
    ∑ b, Pr{let b' ← blockLaw blk free cells C}[b' = b] * epsBlock blk b ≤
      (E : ℝ≥0∞) * ((nIn : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ +
        (nAll : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹) := by
  classical
  simp only [blockLaw, prEvent_map]
  rw [sum_prEvent_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, epsBlock, blkV, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hs := sum_prEvent_mul (draw (Item I E C) Y) (fun y v => scalars free cells v i = y)
    fun y => ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
  rw [← hs]
  have hin : ∑ y, Pr{let v ← draw (Item I E C) Y}[y ∈ free (cellsOf cells v i)] *
      ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ ≤ nIn := by
    rw [sum_prEvent_mul]
    refine (Finset.sum_le_sum fun v _ => ?_).trans
      (b := ∑ v, Pr{let x ← draw (Item I E C) Y}[x = v] * (nIn : ℝ≥0∞)) ?_
    · gcongr
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact (sum_inv_card_fibre_le blk _).trans (by exact_mod_cast hnIn _)
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left zero_le (sum_prEvent_eq_le _)
  have hall : ∑ y, ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ ≤ nAll :=
    (sum_inv_card_fibre_le blk _).trans (by exact_mod_cast hnAll)
  calc _ ≤ ∑ y, (Pr{let v ← draw (Item I E C) Y}[y ∈ free (cellsOf cells v i)] *
          (m : ℝ≥0∞)⁻¹ + (Fintype.card Y : ℝ≥0∞)⁻¹) * ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun y _ => by gcongr; exact hmass i y
    _ = (m : ℝ≥0∞)⁻¹ * ∑ y, Pr{let v ← draw (Item I E C) Y}[y ∈ free (cellsOf cells v i)] *
          ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ +
        (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (m : ℝ≥0∞)⁻¹ * nIn + (Fintype.card Y : ℝ≥0∞)⁻¹ * nAll := by gcongr
    _ = _ := by ring

end Fav

end Introspection.Malleable.Chain
