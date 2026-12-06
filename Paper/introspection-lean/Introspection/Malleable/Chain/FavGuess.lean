import Introspection.Malleable.Chain.FavBasic

/-! Favilla: guessing a uniform scalar in its block.

    * `guessBound_blockSecrets`: for an injective `derive` and blocks `b` that are all
      nonempty, the secrets of independent uniform scalars in the blocks `b` satisfy
      `GuessBound` with `epsBlock blk b`, the sum over the entries of one over the size of
      their block.

    Proof plan. The fibre of `blkV blk` over `b` is the product of the blocks `fibre blk (b i)`
    (`Fintype.card_pi` on the subtype, or count the filter of `Fintype.piFinset`), and
    `blockUniform (blkV blk) b` is uniform on it (`SampleableType.prEvent_uniformSample` on
    the subtype). For `e` and `f`: if `f` is not `derive` of a point of the fibre, the left
    side is `0`; otherwise `Pr[g = f] = 1/|fibre|` and the event `∀ e' ≠ e, g e' = f e'` holds
    on the `|fibre blk (b e)|` points that agree with it off `e` (`hder`), so the ratio is
    `1/|fibre blk (b e)| ≤ epsBlock blk b` (`Finset.single_le_sum`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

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

end Fav

end Introspection.Malleable.Chain
