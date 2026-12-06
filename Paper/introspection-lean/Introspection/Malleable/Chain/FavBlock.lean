import Introspection.Malleable.Chain.FavBasic

/-! Favilla: a law whose point mass is constant on blocks.

    * `eq_blockMix`: if `μ` gives the same probability to any two points with the same block
      `ψ a`, then `μ` is the law of drawing the block `ψ a` (`a ← μ`), then a uniform element
      of the block (`blockUniform ψ`).
    * `favSecrets_eq_mix`: if the point mass of the scalars is constant on the blocks of the
      vectors of scalars (`FavSymm.scalars_const`), the secrets of Favilla are `blockLaw`
      followed by `blockSecrets`.

    Proof plan. `eq_blockMix`: compare point masses (`evalDistEq_iff_evalDist_eq`,
    `Measure.ext_of_singleton`, or `EvalDistEq.of_forall_prEvent_eq` with events `· = a` on
    the finite type). The mass of `a` on the right is
    `∑ b, Pr[ψ a' = b] · Pr[blockUniform ψ b = a] = Pr[ψ a' = ψ a] / |fibre (ψ a)|`, and
    `Pr[ψ a' = ψ a] = |fibre (ψ a)| · Pr[a' = a]` (sum over the fibre, `hconst`). The uniform
    element of the fibre: `SampleableType.prEvent_uniformSample_eq_singleton` on the subtype
    (instance `SampleableType.ofFintype`), mapped by `Subtype.val`. `favSecrets_eq_mix`:
    `eq_blockMix` for `μ = scalars free cells <$> draw` and `ψ = blkV blk` (`prEvent_map`),
    then map both sides by `fun s i => derive (s i)` (`EvalDistEq.map` or `bind_left`) and
    `map_bind`, `Functor.map_map`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

/-- A law whose point mass is constant on the fibres of `ψ` is the law of the fibre followed
    by a uniform element of it. -/
theorem eq_blockMix {α Λ : Type} [Fintype α] [SampleableType α] [DecidableEq Λ]
    (μ : ProbComp α) (ψ : α → Λ)
    (hconst : ∀ a a', ψ a = ψ a' → Pr{let x ← μ}[x = a] = Pr{let x ← μ}[x = a']) :
    μ =ᵈ ((ψ <$> μ) >>= blockUniform ψ) := by
  let : MeasurableSpace α := ⊤
  -- the mass of `x` under a uniform element of the block of `a`
  have hu : ∀ a x, Pr{let y ← blockUniform ψ (ψ a)}[y = x] =
      if ψ a = ψ x then ((Finset.univ.filter fun a' => ψ a' = ψ x).card : ℝ≥0∞)⁻¹ else 0 := by
    intro a x
    let : Nonempty {a' // ψ a' = ψ a} := ⟨⟨a, rfl⟩⟩
    let : SampleableType {a' // ψ a' = ψ a} := SampleableType.ofFintype _
    let : MeasurableSpace {a' // ψ a' = ψ a} := ⊤
    have h : blockUniform ψ (ψ a) = Subtype.val <$> ($ᵗ {a' // ψ a' = ψ a}) := by
      rw [blockUniform, dite_eq_left_of_eq_true (eq_true ⟨a, rfl⟩)]
    rw [h, prEvent_eq_evalDist_singleton, evalDist_map_of_discrete,
      MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
    split_ifs with hx
    · have hpre : (Subtype.val ⁻¹' {x} : Set {a' // ψ a' = ψ a}) = {⟨x, hx.symm⟩} := by
        ext p
        simp [Subtype.ext_iff]
      rw [hpre, SampleableType.evalDist_uniformSample_singleton, Fintype.card_subtype, hx]
    · have hpre : (Subtype.val ⁻¹' {x} : Set {a' // ψ a' = ψ a}) = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hp
        exact hx (by rw [← hp]; exact p.2.symm)
      rw [hpre, MeasureTheory.measure_empty]
  refine evalDistEq_iff_forall_prEvent_eq_output.2 fun x => ?_
  have hn : ((Finset.univ.filter fun a => ψ a = ψ x).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
  have hs : ∀ a ∈ Finset.univ.filter fun a => ψ a = ψ x,
      Pr{let y ← μ}[y = a] * ((Finset.univ.filter fun a => ψ a = ψ x).card : ℝ≥0∞)⁻¹ =
        Pr{let y ← μ}[y = x] * ((Finset.univ.filter fun a => ψ a = ψ x).card : ℝ≥0∞)⁻¹ :=
    fun a ha => by rw [hconst x a (Finset.mem_filter.1 ha).2.symm]
  rw [bind_map_left, prEvent_bind_eq_sum_fintype]
  simp only [hu, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, mul_left_comm,
    ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _), mul_one]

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

end Fav

end Introspection.Malleable.Chain
