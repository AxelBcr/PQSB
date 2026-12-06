import Introspection.Malleable.Chain.KdfBasic

/-! Secrets derived from a seed: a query at a KDF point of the seed.

    * `kdfHit_le`: in `kdfGame`, the adversary queries a KDF point of the seed with
      probability at most `Q·κ`, when the seed takes each value with probability at most
      `κ`.

    Proof plan. In `kdfGame` nothing but the event reads the seed `s`. Move its draw after
    the tree (`prEvent_bind_bind_swap` three times, or `CommitReveal.prEvent_bind_congr'`
    and one swap at each level). Fix `H`, `u` and a tree `a` in the support of the
    adversary (`CommitReveal.prEvent_bind_le`); the list
    `queries (Chain.scheme ...) H (secretsOf derive u, pkOf ...) a Requests.empty` has
    length at most `Q` (induction on `Tree.Within`, as the private `queries_length` of
    `Chain/RedrawHidden.lean`). The event is `∃ y ∈ list, ∃ i, kdfPt s i = y`; a union
    bound over the list (`prEvent_exists_le` on `Fin list.length`, or induction on the
    list) leaves `Pr{let s ← seed}[∃ i, kdfPt s i = y] ≤ κ` for each `y`: two seeds with a
    KDF point at `y` are equal (`hkdf`), so the event is empty or `s = s₀`
    (`prEvent_mono`, `hκ`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Kdf

variable {S Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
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

omit [Fintype D] [DecidableEq D] in
/-- A point is a KDF point of at most one seed. -/
private theorem prEvent_kdfPt_le (hkdf : Function.Injective (Function.uncurry kdfPt))
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (y : D) :
    Pr{let s ← seed}[∃ i, kdfPt s i = y] ≤ κ := by
  by_cases h : ∃ s₀ i₀, kdfPt s₀ i₀ = y
  · obtain ⟨s₀, i₀, rfl⟩ := h
    refine (prEvent_mono _ _ (fun s => s = s₀) fun s ⟨i, hi⟩ => ?_).trans (hκ s₀)
    exact congrArg Prod.fst (hkdf (a₁ := (s, i)) (a₂ := (s₀, i₀)) hi)
  · exact (prEvent_eq_zero_of_forall_not _ _ fun s ⟨i, hi⟩ => h ⟨s, i, hi⟩).le.trans zero_le

omit [Fintype D] [DecidableEq D] in
/-- A list of points meets the KDF points of the seed with probability at most its length
    times `κ`. -/
private theorem prEvent_kdfPt_mem_le (hkdf : Function.Injective (Function.uncurry kdfPt))
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (l : List D) :
    Pr{let s ← seed}[∃ i, kdfPt s i ∈ l] ≤ l.length * κ := by
  calc Pr{let s ← seed}[∃ i, kdfPt s i ∈ l]
      ≤ Pr{let s ← seed}[∃ n : Fin l.length, ∃ i, kdfPt s i = l.get n] :=
        prEvent_mono _ _ _ fun s ⟨i, hi⟩ =>
          (List.mem_iff_get.mp hi).imp fun _ hn => ⟨i, hn.symm⟩
    _ ≤ Fintype.card (Fin l.length) * κ :=
        prEvent_exists_le_card_mul _ _ fun n => prEvent_kdfPt_le kdfPt seed hkdf κ hκ _
    _ = l.length * κ := by rw [Fintype.card_fin]

/-- Each adversary query is a KDF point of at most one seed: the adversary queries a KDF
    point of the drawn seed with probability at most `Q·κ`. -/
theorem kdfHit_le (hkdf : Function.Injective (Function.uncurry kdfPt)) (κ : ℝ≥0∞)
    (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (lam : (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← kdfGame len enc dec seed derive lam adv}[
      KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * κ := by
  simp only [kdfGame, KdfHit, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun H _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun u _ => ?_
  rw [prEvent_bind_map_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
  refine (prEvent_kdfPt_mem_le kdfPt seed hkdf κ hκ _).trans ?_
  gcongr
  exact_mod_cast queries_length _ _ _ _ _ _ (hQ _ a ha)

end Kdf

end Introspection.Malleable.Chain
