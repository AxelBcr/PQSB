import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains: the cases of a win, and keys with distinct commitments.

    The plain theorems (`CommitRevealChain.lean`), the theorems with alias openings
    (`CommitRevealChainAlias.lean`, `Chain/AliasWins.lean` for `wins_impA`) and the builders
    that draw the secrets again (`Chain/RedrawBasic.lean`) share these.

    * `wins_imp`: with distinct chain values, a win of the ideal game is `AdvHit`, `VerHit`
      or `GuessHit` (the proof is described in `CommitRevealChain.lean`).
    * `top_ne_low`, `distinct_of_low`: when a last link never gives the value of an inner
      link or of a secret, distinct values below the commitments and distinct commitments
      make all the chain values distinct.
    * `ideal_le_marginal`: an event of the secrets and the links has in the ideal game at
      most its probability over the secrets and the links.
    * `advantageDistinct`: the advantage on keys with pairwise distinct commitments. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

section imp
variable [DecidableEq B] [DecidableEq D] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- With distinct chain values, a win of the ideal game is one of the three events. -/
theorem wins_imp (hL : ∀ e, len e ≤ L)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {g : D → Y} {a : Tree D Y (Sel E) B t}
    (hD : Distinct len dec x ℓ)
    (hw : wins (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g)
      (x, pkOf len enc dec (table len enc dec x ℓ g) x) a) :
    AdvHit len enc dec secrets allowed adm ht x ℓ g a ∨
      VerHit len enc dec secrets allowed adm ht x ℓ g a ∨
      GuessHit len enc dec secrets allowed adm ht x ℓ g a := by
  classical
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have hlow := hD.low
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := hw
  have hV : Valid len enc dec (table len enc dec x ℓ g)
      (pkOf len enc dec (table len enc dec x ℓ g) x) n s := by
    have h := hver
    simp only [scheme, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hnf : ∃ i, ¬ Follows enc dec (table len enc dec x ℓ g) τ (n i) (s i) := by
    by_contra hall
    push Not at hall
    exact hmall ⟨hver, hall⟩
  obtain ⟨i₀, hdec⟩ : ∃ i₀, decisive enc dec (table len enc dec x ℓ g) n s τ = some i₀ := by
    obtain ⟨i, hi⟩ := hnf
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨i, List.mem_finRange i, ?_⟩)
    simpa using hi
  have hsel : decSel len enc dec secrets allowed adm ht x ℓ g a = some (n i₀, s i₀) := by
    unfold decSel outcome
    rw [hrun]
    simp [hdec]
  rcases hn : n i₀ with ⟨e, d⟩
  have hVi := hV i₀
  rw [hn] at hVi hsel
  obtain ⟨hd, hver₀⟩ := hVi
  have htop : walk enc dec (table len enc dec x ℓ g) e d (len e - d) (s i₀) =
      chainVal dec x ℓ e (d + (len e - d)) := by
    rw [hver₀, Nat.add_sub_cancel' hd.le, pkOf_table len dec henc hlow hL g]
  have hex : ∃ k, k ≤ len e - d ∧
      walk enc dec (table len enc dec x ℓ g) e d k (s i₀) = chainVal dec x ℓ e (d + k) :=
    ⟨_, le_rfl, htop⟩
  obtain ⟨hk, hkv⟩ := Nat.find_spec hex
  rcases hk0 : Nat.find hex with _ | j
  · right; right
    refine ⟨e, d, hd, ?_⟩
    rw [hk0] at hkv
    have hs : s i₀ = chainVal dec x ℓ e d := by simpa using hkv
    rw [hsel, hs]
  · rw [hk0] at hk hkv
    have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
    have hne : walk enc dec (table len enc dec x ℓ g) e d j (s i₀) ≠ chainVal dec x ℓ e (d + j) :=
      fun h => hmin ⟨by omega, h⟩
    have hstep : dec e (d + j) (table len enc dec x ℓ g
        (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀)))) =
        chainVal dec x ℓ e (d + j + 1) := by
      have h := hkv
      rw [walk_succ] at h
      exact h
    have hnp : ¬ Programmed len enc dec x ℓ
        (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀))) := by
      rintro ⟨e', k', hk', hkL', hy⟩
      obtain ⟨hb, hdd⟩ := hcoh _ _ _ _ _ _ hy
      have h1 := dec_table_chainVal len dec henc hlow g hk' hkL'
      rw [hy, hdd, hstep] at h1
      obtain ⟨rfl, hkk⟩ := hD e' (k' + 1) e (d + j + 1) hk' (by omega) h1.symm
      exact hne (by rw [← hb]; congr 1; omega)
    have hg : dec e (d + j)
        (g (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀)))) =
        chainVal dec x ℓ e (d + j + 1) := by
      rw [← table_of_not_programmed len enc dec x ℓ g hnp]
      exact hstep
    by_cases hq : enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀)) ∈
        advQueries len enc dec secrets allowed adm ht x ℓ g a
    · exact Or.inl ⟨_, hq, hnp, e, d + j, by omega, hg⟩
    · exact Or.inr (Or.inl ⟨e, d, s i₀, j, hsel, by omega, hq, hnp, hg⟩)

end imp

/-- With every chain having a link, a last link never gives the value of an
    inner link or of a secret: a commitment differs from every value below the
    commitments. -/
theorem top_ne_low (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hdisj : ∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y')
    {x : Fin E → B} (hx : ∀ e e' y, dec e (len e - 1) y ≠ x e') {ℓ : Fin E → Fin L → Y}
    {e e' : Fin E} {k' : ℕ} (hk' : k' < len e') :
    chainVal dec x ℓ e (len e) ≠ chainVal dec x ℓ e' k' := by
  obtain ⟨m, hm⟩ : ∃ m, len e = m + 1 := ⟨len e - 1, by have := hlen e; omega⟩
  have hmL : m < L := by have := hL e; omega
  have hsub : len e - 1 = m := by omega
  rw [hm]
  rcases k' with _ | j
  · simp only [chainVal, hmL, ↓reduceDIte]
    have := hx e e' (ℓ e ⟨m, hmL⟩)
    rwa [hsub] at this
  · have hjL : j < L := by have := hL e'; omega
    simp only [chainVal, hmL, hjL, ↓reduceDIte]
    have := hdisj e e' j (ℓ e ⟨m, hmL⟩) (ℓ e' ⟨j, hjL⟩) hk'
    rwa [hsub] at this

/-- Under `hdisj`, distinct values below the commitments and distinct commitments
    make all the chain values distinct. -/
theorem distinct_of_low (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hdisj : ∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y')
    {x : Fin E → B} (hx : ∀ e e' y, dec e (len e - 1) y ≠ x e') {ℓ : Fin E → Fin L → Y}
    (hlow : DistinctLow len dec x ℓ)
    (htop : Function.Injective fun e => chainVal dec x ℓ e (len e)) :
    Distinct len dec x ℓ := by
  intro e k e' k' hk hk' heq
  rcases Nat.lt_or_eq_of_le hk with hk | rfl <;> rcases Nat.lt_or_eq_of_le hk' with hk' | rfl
  · exact hlow e k e' k' hk hk' heq
  · exact absurd heq.symm (top_ne_low len dec hL hlen hdisj hx hk)
  · exact absurd heq (top_ne_low len dec hL hlen hdisj hx hk')
  · obtain rfl := htop heq
    exact ⟨rfl, rfl⟩

/-- An event of the secrets and the links has in the ideal game at most its
    probability over the secrets and the links. -/
theorem ideal_le_marginal [Fintype D] [DecidableEq D] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (P : (Fin E → B) → (Fin E → Fin L → Y) → Prop) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[P w.1 w.2.1] ≤
      Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[P x ℓ] := by
  classical
  simp only [idealGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  conv_rhs => rw [← bind_pure_comp]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
  by_cases h : P x ℓ
  · exact le_of_le_of_eq (prEvent_le_one _) (by simp [h])
  · simp [h]

/-- The advantage on keys with pairwise distinct commitments. -/
noncomputable def advantageDistinct [Fintype D] [DecidableEq D] [SampleableType Y] {K : Type}
    (sch : Scheme D Y K (Fin E → B) (Sel E) B t)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) : ℝ≥0∞ :=
  Pr{let w ← experiment sch adv}[wins sch w.1 w.2.1 w.2.2 ∧ Function.Injective (sch.pk w.2.1)]

end Introspection.Malleable.Chain
