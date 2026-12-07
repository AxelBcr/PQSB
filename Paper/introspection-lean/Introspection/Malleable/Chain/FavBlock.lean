import Introspection.Malleable.Chain.FavBasic

/-! Favilla: facts about blocks, mixtures and weighted sums of point masses, which the proof
    files of the KEY model (`PQSB/FavillaKeyBasic.lean`, `PQSB/FavillaKeyBlock.lean`) use. The
    first model (`Legacy/FavillaFirst/`) uses them too.

    * `eq_blockMix`: if `μ` gives the same probability to any two points with the same block
      `ψ a`, then `μ` is the law of drawing the block `ψ a` (`a ← μ`), then a uniform element
      of the block (`blockUniform ψ`).
    * `guessBound_blockSecrets`: for an injective `derive` and blocks `b` that are all
      nonempty, the secrets of independent uniform scalars in the blocks `b` satisfy
      `GuessBound` with `epsBlock blk b`, the sum over the entries of one over the size of
      their block.
    * `leak_avg_le`: the secrets have the law of a variable `l ← Lam` (finite type) followed
      by secrets `x ← G l` whose leak `lam x` is `f l`. If the game against the secrets `G l`
      and the adversary `fun p => adv (p, f l)` is won with a key in `P` with probability at
      most `c₀ + c₁·ε l`, the leak game is won with a key in `P` with probability at most
      `c₀ + c₁·∑ l, Pr[Lam = l]·ε l`.
    * `prEvent_eq_sum`, `sum_prEvent_mul`: an event after a draw from a finite type is the sum
      of the point masses where it holds; a weighted sum of event probabilities is the average
      of the weighted sum of the events that hold.
    * `sum_inv_card_fibre_le`: the values of a set `F`, each weighted by one over the size of
      their block, weigh at most the number of blocks that meet `F`.

    Proof plans.
    * `eq_blockMix`: compare point masses (`evalDistEq_iff_forall_prEvent_eq_output`). The mass
      of `a` on the right is `∑ b, Pr[ψ a' = b] · Pr[blockUniform ψ b = a]
      = Pr[ψ a' = ψ a] / |fibre (ψ a)|`, and `Pr[ψ a' = ψ a] = |fibre (ψ a)| · Pr[a' = a]`
      (sum over the fibre, `hconst`). The uniform element of the fibre:
      `SampleableType.prEvent_uniformSample_eq_singleton` on the subtype (instance
      `SampleableType.ofFintype`), mapped by `Subtype.val`.
    * `guessBound_blockSecrets`: the fibre of `blkV blk` over `b` is the product of the blocks
      `fibre blk (b i)`, and `blockUniform (blkV blk) b` is uniform on it. For `e` and `f`: if
      `f` is not `derive` of a point of the fibre, the left side is `0`; otherwise
      `Pr[g = f] = 1/|fibre|` and the event `∀ e' ≠ e, g e' = f e'` holds on the
      `|fibre blk (b e)|` points that agree with it off `e` (`hder`), so the ratio is
      `1/|fibre blk (b e)| ≤ epsBlock blk b` (`Finset.single_le_sum`).
    * `leak_avg_le` is `Kdf.leak_le` (`Chain/KdfLeak.lean`) with `prEvent_bind_eq_sum` over `l`
      in place of `CommitReveal.prEvent_bind_le`: the terms with `l ∉ support Lam` vanish
      (`prEvent_eq_zero_of_not_mem_support`), the others are at most `Pr[Lam = l]·(c₀ + c₁·ε l)`;
      `Finset.sum_add_distrib`, `Finset.mul_sum`, and `∑ l, Pr[Lam = l] ≤ 1`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

/-! ## A law whose point mass is constant on blocks -/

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

/-! ## Guessing a uniform scalar in its block -/

section guess
variable {Y Λb B : Type} [Fintype Y] [SampleableType Y] [DecidableEq Λb] [Fintype B] {E : ℕ}
  (blk : Y → Λb)

/-- Two points of the fibre have the same mass under `blockUniform`. -/
private theorem prEvent_blockUniform_eq {α Λ : Type} [Fintype α] [SampleableType α]
    [DecidableEq Λ] {ψ : α → Λ} {b : Λ} {a a' : α} (ha : ψ a = b) (ha' : ψ a' = b) :
    Pr{let x ← blockUniform ψ b}[x = a] = Pr{let x ← blockUniform ψ b}[x = a'] := by
  have hb : ∃ a, ψ a = b := ⟨a, ha⟩
  have : Nonempty {x // ψ x = b} := ⟨⟨a, ha⟩⟩
  let : SampleableType {x // ψ x = b} := SampleableType.ofFintype _
  have key : ∀ c (hc : ψ c = b), Pr{let x ← blockUniform ψ b}[x = c] =
      (Fintype.card {x // ψ x = b} : ℝ≥0∞)⁻¹ := by
    intro c hc
    rw [blockUniform, dite_eq_left_of_eq_true (eq_true hb)]
    simp only [prEvent_norm]
    rw [← SampleableType.prEvent_uniformSample_eq_singleton (⟨c, hc⟩ : {x // ψ x = b})]
    exact prEvent_congr _ _ _ fun z => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [key a ha, key a' ha']

omit [Fintype B] in
/-- Independent uniform scalars in nonempty blocks satisfy `GuessBound` with `epsBlock`. -/
theorem guessBound_blockSecrets {derive : Y → B} (hder : Function.Injective derive)
    (b : Fin E → Λb) (hb : ∃ s, blkV blk s = b) :
    CommitReveal.GuessBound (blockSecrets blk derive b) (epsBlock blk b) := by
  intro e f
  simp only [blockSecrets, prEvent_norm]
  by_cases h0 : ∃ s₀, blkV blk s₀ = b ∧ (fun i => derive (s₀ i)) = f
  · obtain ⟨s₀, rfl, rfl⟩ := h0
    set μ := blockUniform (blkV blk) (blkV blk s₀) with hμ
    set F := fibre blk (blkV blk s₀ e) with hF
    have hmem : s₀ e ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hn0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hmem)
    have hupd : ∀ y ∈ F, blkV blk (Function.update s₀ e y) = blkV blk s₀ := by
      intro y hy
      funext i
      by_cases hi : i = e
      · subst hi
        simpa [blkV] using (Finset.mem_filter.1 hy).2
      · simp [blkV, Function.update_of_ne hi]
    have hdisj : ∀ s, ∀ y ∈ F, ∀ y' ∈ F, s = Function.update s₀ e y →
        s = Function.update s₀ e y' → y = y' := fun s y _ y' _ h h' => by
      simpa using congrFun (h.symm.trans h') e
    calc _ = Pr{let s ← μ}[s = s₀] :=
          prEvent_congr _ _ _ fun s =>
            ⟨fun h => funext fun i => hder (congrFun h i), fun h => by rw [h]⟩
      _ = (F.card : ℝ≥0∞)⁻¹ * (F.card * Pr{let s ← μ}[s = s₀]) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _), one_mul]
      _ ≤ epsBlock blk (blkV blk s₀) * (F.card * Pr{let s ← μ}[s = s₀]) := by
          gcongr
          exact Finset.single_le_sum
            (f := fun i => ((fibre blk (blkV blk s₀ i)).card : ℝ≥0∞)⁻¹)
            (fun _ _ => zero_le) (Finset.mem_univ e)
      _ = epsBlock blk (blkV blk s₀) *
            ∑ y ∈ F, Pr{let s ← μ}[s = Function.update s₀ e y] := by
          rw [Finset.sum_congr rfl fun y hy => prEvent_blockUniform_eq (hupd y hy) rfl,
            Finset.sum_const, nsmul_eq_mul]
      _ = epsBlock blk (blkV blk s₀) *
            Pr{let s ← μ}[∃ y ∈ F, s = Function.update s₀ e y] :=
          congrArg _ (prEvent_exists_finset_eq_sum F μ
            (fun y s => s = Function.update s₀ e y) hdisj).symm
      _ ≤ epsBlock blk (blkV blk s₀) *
            Pr{let s ← μ}[∀ e', e' ≠ e → derive (s e') = derive (s₀ e')] := by
          gcongr _ * ?_
          exact prEvent_mono _ _ _ fun s ⟨y, _, hs⟩ e' he' => by
            rw [hs, Function.update_of_ne he']
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun s hs h =>
      h0 ⟨s, mem_support_blockUniform hb hs, h⟩]
    exact zero_le

end guess

/-! ## The leak game as a mixture -/

section leak
variable {Λ Λ' B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B] [Fintype Λ']
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The point masses of a law on a finite type sum to at most `1`. -/
private theorem sum_prEvent_le_one (Lam : ProbComp Λ') :
    ∑ l, Pr{let l' ← Lam}[l' = l] ≤ 1 := by
  have h := CommitReveal.prEvent_bind_eq_sum Lam fun _ => (pure True : ProbComp Prop)
  simp at h
  exact h.symm.le

/-- Bounds `c₀ + c₁·ε l` on the game for each value `l` of the mixture bound the leak game by
    their average. -/
theorem leak_avg_le (secrets : ProbComp (Fin E → B)) (Lam : ProbComp Λ')
    (G : Λ' → ProbComp (Fin E → B)) (hmix : secrets =ᵈ (Lam >>= G))
    (lam : (Fin E → B) → Λ) (f : Λ' → Λ)
    (hlam : ∀ l ∈ support Lam, ∀ x ∈ support (G l), lam x = f l)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (P : (Fin E → B) × (Fin E → B) → Prop) (c₀ c₁ : ℝ≥0∞) (ε : Λ' → ℝ≥0∞)
    (hc : ∀ l ∈ support Lam,
      Pr{let w ← experiment (Chain.scheme len enc dec (G l) allowed adm ht)
          (fun p => adv (p, f l))}[
        wins (Chain.scheme len enc dec (G l) allowed adm ht) w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤
        c₀ + c₁ * ε l) :
    Pr{let w ← experimentLeak (Chain.scheme len enc dec secrets allowed adm ht)
        (fun k => lam k.1) adv}[
      wins (Chain.scheme len enc dec secrets allowed adm ht) w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤
      c₀ + c₁ * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
  have hk : ∀ (s : ProbComp (Fin E → B)) (H : D → Y),
      (Chain.scheme len enc dec s allowed adm ht).keygen H =
        (do let x ← s; return (x, pkOf len enc dec H x)) := fun _ _ => rfl
  have hpk : ∀ (s : ProbComp (Fin E → B)) (k : (Fin E → B) × (Fin E → B)),
      (Chain.scheme len enc dec s allowed adm ht).pk k = k.2 := fun _ _ => rfl
  have hm : ∀ f : (Fin E → B) → ProbComp Prop,
      prEvent (secrets >>= f) = prEvent (Lam >>= G >>= f) :=
    fun f => by simpa only [id_map] using (hmix.bind_left f).prEvent_eq id
  simp only [experimentLeak, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap, hm, bind_assoc, CommitReveal.prEvent_bind_eq_sum]
  calc _ ≤ ∑ l, Pr{let l' ← Lam}[l' = l] * (c₀ + c₁ * ε l) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : l ∈ support Lam
        · gcongr _ * ?_
          have hcl := hc l hl
          simp only [experiment, hk, hpk, prEvent_norm] at hcl
          refine le_of_eq_of_le ?_ hcl
          rw [prEvent_bind_bind_swap]
          refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
          refine prEvent_bind_congr_of_support _ _ _ fun x hx => ?_
          rw [hlam l hl x hx]
          simp only [Kdf.wins_scheme_secrets len enc dec allowed adm ht secrets (G l)]
        · simp [prEvent_eq_zero_of_not_mem_support Lam hl]
    _ = c₀ * ∑ l, Pr{let l' ← Lam}[l' = l] + c₁ * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ c₀ * 1 + c₁ * ∑ l, Pr{let l' ← Lam}[l' = l] * ε l := by
        gcongr
        exact sum_prEvent_le_one Lam
    _ = _ := by rw [mul_one]

end leak

/-! ## Weighted sums of point masses -/

/-- After a draw from a finite type, an event is the sum of the point masses where it holds. -/
theorem prEvent_eq_sum {α : Type} [Fintype α] (mx : ProbComp α) (p : α → Prop)
    [DecidablePred p] :
    Pr{let x ← mx}[p x] = ∑ a, Pr{let x ← mx}[x = a] * if p a then 1 else 0 := by
  simpa only [bind_pure, prEvent_pure] using prEvent_bind_eq_sum_fintype mx pure p

/-- Linearity: a weighted sum of event probabilities is the average of the weighted sum of the
    events that hold. -/
theorem sum_prEvent_mul {α β : Type} [Fintype α] [Fintype β] (mx : ProbComp α)
    (p : β → α → Prop) [∀ b a, Decidable (p b a)] (g : β → ℝ≥0∞) :
    ∑ b, Pr{let x ← mx}[p b x] * g b =
      ∑ a, Pr{let x ← mx}[x = a] * ∑ b, if p b a then g b else 0 := by
  calc _ = ∑ b, ∑ a, Pr{let x ← mx}[x = a] * if p b a then g b else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [prEvent_eq_sum mx (p b), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

section fibre
variable {Y Λb : Type} [Fintype Y] [DecidableEq Λb] (blk : Y → Λb)

/-- The values of a set `F` weighted by one over the size of their block weigh at most the
    number of blocks that meet `F`. -/
theorem sum_inv_card_fibre_le (F : Finset Y) :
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

end fibre

end Fav

end Introspection.Malleable.Chain
