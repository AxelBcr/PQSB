import Introspection.Malleable.Chain.RealBasic

/-! The real PQSB-legacy builder: the selection read from a table of candidates.

    * `scanUpTo_of_not_exhausted`: when no entry has its `N + 1` candidates refused,
      `scanUpTo` over all entries keeps the candidates of `Redraw.sel`, the key of
      `Redraw.deployedKey`.
    * `scanUpTo_of_exhausted`: otherwise it returns `none`.

    Proof. Induction on the number `k` of entries scanned (`scanUpTo_prefix`), for the two
    statements at once. When the entries before `k` are not exhausted, the commitments
    `seenOf` of the kept prefix are those of `Redraw.sel` for the earlier entries, so the
    test `fresh` of entry `k` is the predicate of `Redraw.sel_eq`; `firstOk` and `sel` then
    pick the same first accepted candidate (`Redraw.find_finRange`), and there is none
    exactly when entry `k` is exhausted. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Unbounded

variable {B D Y : Type} {E N : ℕ} [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)

/-- After the candidates of `Redraw.sel` for the entries before `k`, the test `fresh` of the
    candidate `j` of entry `k` is the predicate of `Redraw.sel_eq`. -/
theorem fresh_seenOf_sel (H : D → Y) (x : Fin (E * (N + 1)) → B) {k : ℕ} (hk : k + 1 ≤ E)
    (j : Fin (N + 1)) :
    fresh Dset (seenOf len enc dec H (Nat.le_of_succ_le hk) fun j' : Fin k =>
        x (Redraw.idx (Fin.castLE (Nat.le_of_succ_le hk) j')
          (Redraw.sel Dset (Redraw.comOf len enc dec H x) (Fin.castLE (Nat.le_of_succ_le hk) j'))))
      (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) (x (Redraw.idx ⟨k, hk⟩ j))) =
    (!decide (Redraw.comOf len enc dec H x ⟨k, hk⟩ j ∈ Dset) &&
      !decide (∃ i' < (⟨k, hk⟩ : Fin E), Redraw.comOf len enc dec H x ⟨k, hk⟩ j =
        Redraw.comOf len enc dec H x i' (Redraw.sel Dset (Redraw.comOf len enc dec H x) i'))) := by
  unfold fresh
  congr 2
  refine decide_eq_decide.mpr ?_
  simp only [seenOf, List.mem_ofFn]
  constructor
  · rintro ⟨j', hj'⟩
    exact ⟨Fin.castLE _ j', by simp [Fin.lt_def], hj'.symm⟩
  · rintro ⟨i', hi', he⟩
    exact ⟨⟨i', by simpa [Fin.lt_def] using hi'⟩, he.symm⟩

/-- The scan of the entries before `k`: the candidates of `Redraw.sel` when none of these
    entries is exhausted, `none` when one is. -/
theorem scanUpTo_prefix (H : D → Y) (x : Fin (E * (N + 1)) → B) :
    ∀ (k : ℕ) (hk : k ≤ E),
      ((∀ i : Fin E, (i : ℕ) < k → ¬ ∀ j, Redraw.Rej Dset (Redraw.comOf len enc dec H x)
          (Redraw.sel Dset (Redraw.comOf len enc dec H x)) i j) →
        scanUpTo len enc dec Dset H x k hk = some fun j => x (Redraw.idx (Fin.castLE hk j)
          (Redraw.sel Dset (Redraw.comOf len enc dec H x) (Fin.castLE hk j)))) ∧
      ((∃ i : Fin E, (i : ℕ) < k ∧ ∀ j, Redraw.Rej Dset (Redraw.comOf len enc dec H x)
          (Redraw.sel Dset (Redraw.comOf len enc dec H x)) i j) →
        scanUpTo len enc dec Dset H x k hk = none) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun _ => ?_, fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
    simp only [scanUpTo]
    congr 1
    funext j
    exact j.elim0
  | succ k ih =>
    intro hk
    obtain ⟨ihP, ihQ⟩ := ih (Nat.le_of_succ_le hk)
    -- The scan of entry `k` after the prefix kept by `Redraw.sel` picks as `Redraw.sel` does.
    have hfirst : ∀ p : Fin (N + 1) → Bool,
        (p = fun j => !decide (Redraw.comOf len enc dec H x ⟨k, hk⟩ j ∈ Dset) &&
          !decide (∃ i' < (⟨k, hk⟩ : Fin E), Redraw.comOf len enc dec H x ⟨k, hk⟩ j =
            Redraw.comOf len enc dec H x i' (Redraw.sel Dset (Redraw.comOf len enc dec H x) i'))) →
        firstOk (fun y => fresh Dset (seenOf len enc dec H (Nat.le_of_succ_le hk)
            fun j' : Fin k => x (Redraw.idx (Fin.castLE (Nat.le_of_succ_le hk) j')
              (Redraw.sel Dset (Redraw.comOf len enc dec H x)
                (Fin.castLE (Nat.le_of_succ_le hk) j'))))
            (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) y))
          (fun j => x (Redraw.idx ⟨k, hk⟩ j)) =
        ((List.finRange (N + 1)).find? p).map fun j => x (Redraw.idx ⟨k, hk⟩ j) := by
      rintro p rfl
      simp only [firstOk, fresh_seenOf_sel]
    refine ⟨fun hP => ?_, fun hQ => ?_⟩
    · obtain ⟨j, hj⟩ := not_forall.mp (hP ⟨k, hk⟩ (Nat.lt_succ_self k))
      obtain ⟨j0, hf, -, -⟩ := Redraw.find_finRange (fun j =>
        !decide (Redraw.comOf len enc dec H x ⟨k, hk⟩ j ∈ Dset) &&
          !decide (∃ i' < (⟨k, hk⟩ : Fin E), Redraw.comOf len enc dec H x ⟨k, hk⟩ j =
            Redraw.comOf len enc dec H x i' (Redraw.sel Dset (Redraw.comOf len enc dec H x) i')))
        (by simpa [Redraw.Rej, not_or] using hj)
      have hs : Redraw.sel Dset (Redraw.comOf len enc dec H x) ⟨k, hk⟩ = j0 := by
        rw [Redraw.sel_eq, hf, Option.getD_some]
      simp only [scanUpTo]
      rw [ihP fun i hi => hP i (Nat.lt_succ_of_lt hi), Option.bind_some, hfirst _ rfl, hf]
      refine congrArg some (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]
        show _ = x (Redraw.idx ⟨k, hk⟩ (Redraw.sel Dset (Redraw.comOf len enc dec H x) ⟨k, hk⟩))
        rw [hs]
      · rw [Fin.snoc_castSucc]
        rfl
    · obtain ⟨i', hi', hX⟩ := hQ
      by_cases hpre : ∃ i : Fin E, (i : ℕ) < k ∧ ∀ j, Redraw.Rej Dset
          (Redraw.comOf len enc dec H x) (Redraw.sel Dset (Redraw.comOf len enc dec H x)) i j
      · simp only [scanUpTo]
        rw [ihQ hpre]
        rfl
      · have hik : i' = ⟨k, hk⟩ := by
          refine Fin.ext ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
          · exact absurd ⟨i', h, hX⟩ hpre
          · exact h
        subst hik
        have hnone : (List.finRange (N + 1)).find? (fun j =>
            !decide (Redraw.comOf len enc dec H x ⟨k, hk⟩ j ∈ Dset) &&
              !decide (∃ i' < (⟨k, hk⟩ : Fin E), Redraw.comOf len enc dec H x ⟨k, hk⟩ j =
                Redraw.comOf len enc dec H x i'
                  (Redraw.sel Dset (Redraw.comOf len enc dec H x) i'))) = none :=
          List.find?_eq_none.mpr fun j _ => by
            have h := hX j
            simp only [Redraw.Rej] at h
            simpa [or_iff_not_imp_left] using h
        simp only [scanUpTo]
        rw [ihP fun i hi hall => hpre ⟨i, hi, hall⟩, Option.bind_some, hfirst _ rfl, hnone]
        rfl

theorem scanUpTo_of_not_exhausted (H : D → Y) (x : Fin (E * (N + 1)) → B)
    (h : ¬ Redraw.Exhausted Dset (Redraw.comOf len enc dec H x)) :
    scanUpTo len enc dec Dset H x E le_rfl =
      some (Redraw.pick x (Redraw.sel Dset (Redraw.comOf len enc dec H x))) := by
  rw [(scanUpTo_prefix len enc dec Dset H x E le_rfl).1 fun i _ hi => h ⟨i, hi⟩]
  rfl

theorem scanUpTo_of_exhausted (H : D → Y) (x : Fin (E * (N + 1)) → B)
    (h : Redraw.Exhausted Dset (Redraw.comOf len enc dec H x)) :
    scanUpTo len enc dec Dset H x E le_rfl = none := by
  obtain ⟨i, hi⟩ := h
  exact (scanUpTo_prefix len enc dec Dset H x E le_rfl).2 ⟨i, i.isLt, hi⟩

end Unbounded

end Introspection.Malleable.Chain
