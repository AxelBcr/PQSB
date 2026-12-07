import Introspection.Legacy.FavillaFirst.Basic
import Introspection.Malleable.Chain.FavBlock

/-! Legacy: the first Favilla model (issue #7 of PQSB), the law of the blocks of the scalars.

    Superseded by the KEY model, whose block argument is `offGen_le` of
    `PQSB/FavillaKeyBlock.lean` (the offsets are uniform, so it needs neither the mixture nor
    the average over the block law). Kept for traceability, with the same full names and
    statements as before the move (Axel's rule: superseded Lean is moved here, not deleted).
    The lemmas that the KEY model also uses stay in `Chain/FavBlock.lean` (`eq_blockMix`,
    `guessBound_blockSecrets`, `leak_avg_le`, `sum_prEvent_mul`, `sum_inv_card_fibre_le`).

    * `favSecrets_eq_mix`: if the point mass of the scalars is constant on the blocks of the
      vectors of scalars (`scalars_const`, `Legacy/FavillaFirst/Symm.lean`), the secrets of
      Favilla are `blockLaw` followed by `blockSecrets`.
    * `not_injective_avg_le`: with `GuessBound (G l) (ε l)`, two secrets coincide with
      probability at most `(E choose 2)·∑ l, Pr[Lam = l]·ε l`.
    * `sum_epsBlock_le`: when a scalar takes each value `y` with probability at most
      `Pr[y in its free part]/m + 1/|Y|` (`hmass`, `scalars_mass_le`), at most `nIn` blocks meet a
      free part and there are at most `nAll` blocks, the average of `epsBlock` under
      `blockLaw` is at most `E·(nIn/m + nAll/|Y|)`. Blocks need not lie inside or outside the
      free parts.

    Proof plan. `favSecrets_eq_mix`: `eq_blockMix` for `μ = scalars free cells <$> draw` and
    `ψ = blkV blk` (`prEvent_map`), then map both sides by `fun s i => derive (s i)`
    (`EvalDistEq.map`) and `map_bind`, `Functor.map_map`. `not_injective_avg_le`: `hmix`
    (`EvalDistEq.prEvent_eq`), `prEvent_bind_eq_sum`, `CommitReveal.not_injective_le` for each
    `l` in the support, `Finset.mul_sum`. `sum_epsBlock_le`: write every probability as a sum of
    point masses over the values `v` (`sum_prEvent_mul`) and exchange the sums: the average is
    `∑ i, ∑ y, Pr[scalars v i = y]/|fibre (blk y)|`. Bound each point mass by `hmass`. The
    values of a set `F`, each weighted by one over the size of its block, weigh at most
    `|F.image blk|` (`sum_inv_card_fibre_le`): with `F = univ` this gives `nAll/|Y|`, and with
    `F` the free part of the cell of `i` for each `v` it gives `nIn/m` after averaging over
    `v`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

section mixture
variable {Y Γ I Λb B : Type} [Fintype Y] [DecidableEq Y] [SampleableType Y] [DecidableEq Λb]
  [Fintype I] {E : ℕ} (blk : Y → Λb) (free : Γ → Finset Y) (cells : (I → Y) → Fin E → Γ)

/-- The secrets of Favilla are the law of their blocks followed by uniform scalars in the
    blocks, when the point mass of the scalars is constant on blocks. -/
theorem favSecrets_eq_mix (C : ℕ) (derive : Y → B)
    (hconst : ∀ s s' : Fin E → Y, blkV blk s = blkV blk s' →
      Pr{let v ← draw (Item I E C) Y}[scalars free cells v = s] =
        Pr{let v ← draw (Item I E C) Y}[scalars free cells v = s']) :
    favSecrets free cells C derive =ᵈ
      (blockLaw blk free cells C >>= blockSecrets blk derive) := by
  have h := (eq_blockMix (scalars free cells <$> draw (Item I E C) Y) (blkV blk)
    fun s s' hs => by simpa only [prEvent_map] using hconst s s' hs).map fun s i => derive (s i)
  rw [map_bind, Functor.map_map, Functor.map_map] at h
  exact h

end mixture

section leak
variable {Λ Λ' B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B] [Fintype Λ']
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

omit [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B] in
/-- Two secrets of a mixture coincide with probability at most `(E choose 2)` times the
    average guessing probability. -/
theorem not_injective_avg_le [Fintype B] (secrets : ProbComp (Fin E → B)) (Lam : ProbComp Λ')
    (G : Λ' → ProbComp (Fin E → B)) (hmix : secrets =ᵈ (Lam >>= G)) (ε : Λ' → ℝ≥0∞)
    (hε : ∀ l ∈ support Lam, CommitReveal.GuessBound (G l) (ε l)) :
    Pr{let x ← secrets}[¬ Function.Injective x] ≤
      ((E.choose 2 : ℕ) : ℝ≥0∞) * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
  have h := hmix.prEvent_eq fun x => ¬ Function.Injective x
  simp only [prEvent_norm] at h
  rw [h, CommitReveal.prEvent_bind_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : l ∈ support Lam
  · rw [mul_left_comm]
    gcongr _ * ?_
    exact CommitReveal.not_injective_le _ _ (hε l hl)
  · simp [prEvent_eq_zero_of_not_mem_support Lam hl]

end leak

section mass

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

end mass

end Fav

end Introspection.Malleable.Chain
