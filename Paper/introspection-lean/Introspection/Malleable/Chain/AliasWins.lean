import Introspection.Malleable.Chain.AliasBasic

/-! Hash chains with alias openings: a win is one of four events.

    `wins_impA` is `wins_imp` (`CommitRevealChain.lean`) for `schemeA`. With distinct
    chain values, a win against `schemeA` is `AdvHit`, `VerHit`, `AliasVerHit` or
    `GuessHit`. The first component `i₀` of the output whose opening does not follow
    from the replies is valid, so it is a regular opening or an alias opening.

    * A regular opening: the proof of `wins_imp` (`Nat.find` on the walk of `s i₀`, the
      first value that is the chain value of its depth), unchanged. It uses `hV i₀`
      only, and the depth `d < len e` of the regular disjunct.
    * An alias opening `(e, len e)` with the value `s`: write `q = al.enc e s` and
      `T` for `table len enc dec x ℓ g`. Validity says `al.dec e (T q) = pkOf T x e`,
      which is `chainVal e (len e)` (`pkOf_table`). Three cases.
      1. `q` is programmed, `q = enc e' k' (chainVal e' k')` with `k' < len e'`. By
         `hal.prog` (with `b' := chainVal e' k'`), `dec e' k' = al.dec e` and
         `¬ (e' = e ∧ k' + 1 = len e)`. The table answers `q` with the link
         `ℓ e' k'` (`table_chainVal`, from `Distinct.low` and `henc`), which `dec e' k'`
         reads as `chainVal e' (k' + 1)`. So `chainVal e' (k' + 1) = chainVal e (len e)`,
         and `Distinct` (`k' + 1 ≤ len e'`) gives `e' = e ∧ k' + 1 = len e`. Contradiction.
      2. `q` is not programmed and the adversary queried it: `AdvHit`. The table answers
         `q` with `g q` (`table_of_not_programmed`), `al.dec e = dec e (len e - 1)`
         (`hal.dec_last`), and `len e ≥ 1`, so `Lands (g q)` holds with the link
         `k = len e - 1`, and `chainVal e (len e - 1 + 1) = chainVal e (len e)`.
      3. `q` is not programmed and the adversary did not query it: `AliasVerHit`, with
         `decSel = some ((e, len e), s i₀)` as in the regular case. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (al : Alias E B D Y)

section imp
variable [DecidableEq B] [DecidableEq D] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- With distinct chain values, a win against `schemeA` is one of the four events. -/
theorem wins_impA (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (hal : AliasOK len enc dec al)
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {g : D → Y} {a : Tree D Y (Sel E) B t}
    (hD : Distinct len dec x ℓ)
    (hw : wins (schemeA len enc dec al secrets allowed adm ht) (table len enc dec x ℓ g)
      (x, pkOf len enc dec (table len enc dec x ℓ g) x) a) :
    AdvHit len enc dec secrets allowed adm ht x ℓ g a ∨
      VerHit len enc dec secrets allowed adm ht x ℓ g a ∨
      AliasVerHit len enc dec al secrets allowed adm ht x ℓ g a ∨
      GuessHit len enc dec secrets allowed adm ht x ℓ g a := by
  classical
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have hlow := hD.low
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := hw
  rw [run_schemeA] at hrun
  have hV : ValidA len enc dec al (table len enc dec x ℓ g)
      (pkOf len enc dec (table len enc dec x ℓ g) x) n s := by
    have h : (adm n && decide (ValidA len enc dec al (table len enc dec x ℓ g)
        (pkOf len enc dec (table len enc dec x ℓ g) x) n s)) = true := hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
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
  rcases hVi with ⟨hd, hver₀⟩ | ⟨hd, hs, hrd⟩
  · -- A regular opening: the proof of `wins_imp`.
    have htop : walk enc dec (table len enc dec x ℓ g) e d (len e - d) (s i₀) =
        chainVal dec x ℓ e (d + (len e - d)) := by
      rw [hver₀, Nat.add_sub_cancel' hd.le, pkOf_table len dec henc hlow hL g]
    have hex : ∃ k, k ≤ len e - d ∧
        walk enc dec (table len enc dec x ℓ g) e d k (s i₀) = chainVal dec x ℓ e (d + k) :=
      ⟨_, le_rfl, htop⟩
    obtain ⟨hk, hkv⟩ := Nat.find_spec hex
    rcases hk0 : Nat.find hex with _ | j
    · right; right; right
      refine ⟨e, d, hd, ?_⟩
      rw [hk0] at hkv
      have hs : s i₀ = chainVal dec x ℓ e d := by simpa using hkv
      rw [hsel, hs]
    · rw [hk0] at hk hkv
      have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
      have hne : walk enc dec (table len enc dec x ℓ g) e d j (s i₀) ≠
          chainVal dec x ℓ e (d + j) :=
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
  · -- An alias opening.
    have hd' : d = len e := hd
    have hs' : al.has e = true := hs
    have hrd' : al.dec e (table len enc dec x ℓ g (al.enc e (s i₀))) =
        pkOf len enc dec (table len enc dec x ℓ g) x e := hrd
    subst hd'
    clear hd hs hrd
    have hpk : pkOf len enc dec (table len enc dec x ℓ g) x e = chainVal dec x ℓ e (len e) :=
      congrFun (pkOf_table len dec henc hlow hL g) e
    rw [hpk] at hrd'
    by_cases hP : Programmed len enc dec x ℓ (al.enc e (s i₀))
    · exfalso
      obtain ⟨e', k', hk', hkL', hy⟩ := hP
      obtain ⟨-, hdc, hne⟩ := hal.prog e hs' (s i₀) e' k' (chainVal dec x ℓ e' k') hk' hy.symm
      have h1 := dec_table_chainVal len dec henc hlow g hk' hkL'
      rw [hy, hdc, hrd'] at h1
      obtain ⟨h2, h3⟩ := hD e (len e) e' (k' + 1) le_rfl (by omega) h1
      exact hne ⟨h2.symm, h3.symm⟩
    · have hg0 : al.dec e (g (al.enc e (s i₀))) = chainVal dec x ℓ e (len e) := by
        rw [← table_of_not_programmed len enc dec x ℓ g hP]
        exact hrd'
      by_cases hq : al.enc e (s i₀) ∈ advQueries len enc dec secrets allowed adm ht x ℓ g a
      · refine Or.inl ⟨_, hq, hP, e, len e - 1, by have := hlen e; omega, ?_⟩
        rw [← hal.dec_last e hs', Nat.sub_add_cancel (hlen e)]
        exact hg0
      · exact Or.inr (Or.inr (Or.inl ⟨e, s i₀, hsel, hs', hq, hP, hg0⟩))

end imp

end Introspection.Malleable.Chain
