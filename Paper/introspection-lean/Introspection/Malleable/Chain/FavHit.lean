import Introspection.Malleable.Chain.FavBasic

/-! Favilla: a query at a point of the seed.

    * `hit_le`: in `swapGame`, the adversary queries a point `pt s j` of the seed with
      probability at most `Q·κ`, when the seed takes each value with probability at most `κ`.

    Proof plan (as `Chain/KdfHit.lean`). Nothing but the event reads the seed `s`: move its
    draw after the tree (`prEvent_bind_bind_swap`, `CommitReveal.prEvent_bind_congr'`), fix
    `H`, `u` and a tree `a` in the support of the adversary (`CommitReveal.prEvent_bind_le`).
    The list `queries (Chain.scheme ...) H (K u H) a Requests.empty` has at most `Q` points
    (`queries_length`, private in `Chain/KdfHit.lean`: copy it). Union bound over the list
    (induction on the list, `prEvent_or_le`); each point `y` is a point of at most one seed
    (`hpt`), so `Pr{let s ← seed}[∃ j, pt s j = y] ≤ κ` (`prEvent_kdfPt_le` there). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

variable {S J Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [Fintype J] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B)) (seed : ProbComp S) (pt : S → J → D)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- A run queries at most as many points as the tree allows. -/
private theorem queries_length {X V K P N S : Type} (sch : Scheme X V K P N S t)
    (H : X → V) (k : K) (a : Tree X V N S t) (τ : Requests N S t) (q : ℕ) (hq : a.Within q) :
    (queries sch H k a τ).length ≤ q := by
  induction a generalizing τ q with
  | done n s => simp [queries]
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [queries, List.length_cons]
      exact Nat.succ_le_succ (ih _ τ q (hq _))
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [queries]
      split
      · exact ih _ _ _ (hq _)
      · simp

omit [Fintype D] [DecidableEq D] [Fintype J] in
/-- A point is a point of at most one seed. -/
private theorem prEvent_pt_le (hpt : Function.Injective (Function.uncurry pt))
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (y : D) :
    Pr{let s ← seed}[∃ j, pt s j = y] ≤ κ := by
  by_cases h : ∃ s₀ j₀, pt s₀ j₀ = y
  · obtain ⟨s₀, j₀, rfl⟩ := h
    refine (prEvent_mono _ _ (fun s => s = s₀) fun s ⟨j, hj⟩ => ?_).trans (hκ s₀)
    exact congrArg Prod.fst (hpt (a₁ := (s, j)) (a₂ := (s₀, j₀)) hj)
  · exact (prEvent_eq_zero_of_forall_not _ _ fun s ⟨j, hj⟩ => h ⟨s, j, hj⟩).le.trans zero_le

omit [Fintype D] [DecidableEq D] [Fintype J] in
/-- A list of points meets the points of the seed with probability at most its length
    times `κ`. -/
private theorem prEvent_pt_mem_le (hpt : Function.Injective (Function.uncurry pt))
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (l : List D) :
    Pr{let s ← seed}[∃ j, pt s j ∈ l] ≤ l.length * κ := by
  calc Pr{let s ← seed}[∃ j, pt s j ∈ l]
      ≤ Pr{let s ← seed}[∃ n : Fin l.length, ∃ j, pt s j = l.get n] :=
        prEvent_mono _ _ _ fun s ⟨j, hj⟩ =>
          (List.mem_iff_get.mp hj).imp fun _ hn => ⟨j, hn.symm⟩
    _ ≤ Fintype.card (Fin l.length) * κ :=
        prEvent_exists_le_card_mul _ _ fun n => prEvent_pt_le seed pt hpt κ hκ _
    _ = l.length * κ := by rw [Fintype.card_fin]

/-- The adversary queries a point of the seed with probability at most `Q·κ`. -/
theorem hit_le (hpt : Function.Injective (Function.uncurry pt)) (κ : ℝ≥0∞)
    (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ)
    (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B))
    (leak : (Fin E → B) × (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← swapGame seed K leak adv}[
      SwapHit len enc dec secrets allowed adm ht pt K w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * κ := by
  simp only [swapGame, SwapHit, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun H _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun u _ => ?_
  rw [prEvent_bind_map_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
  refine (prEvent_pt_mem_le seed pt hpt κ hκ _).trans ?_
  gcongr
  exact_mod_cast queries_length _ _ _ _ _ _ (hQ _ a ha)

end Fav

end Introspection.Malleable.Chain
