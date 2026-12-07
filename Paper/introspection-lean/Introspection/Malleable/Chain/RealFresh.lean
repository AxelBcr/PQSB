import Introspection.Malleable.Chain.RealBasic

/-! A key that the PQSB-legacy builder with fuel returns has accepted commitments.

    `redrawFuel` returns `some (x, pkOf x)` only when every entry's draw was accepted by
    `fresh`, which refuses a commitment in `Dset` (`legacy_four.py`: `is_strict_der`). So no
    commitment of a returned key is in `Dset`; the extraction of `PQSB/LegacyImpl.lean` needs
    that no commitment reads as a strict DER signature.

    Plan of the proof. `untilOk` returns `some x` only for `ok x = true` (induction on the
    fuel); induction on `k` in `drawUpTo` with `Fin.snoc`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec

namespace Unbounded

private theorem untilOk_ok {α : Type} (draw : ProbComp α) (ok : α → Bool) :
    ∀ (n : ℕ) (x : α), some x ∈ support (untilOk draw ok n) → ok x = true
  | 0, x, h => by
    simp only [untilOk, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
    obtain ⟨y, -, hy⟩ := h
    by_cases hok : ok y = true <;> simp_all
  | n + 1, x, h => by
    simp only [untilOk, support_bind, Set.mem_iUnion] at h
    obtain ⟨y, -, hy⟩ := h
    by_cases hok : ok y = true
    · simp_all
    · simp only [hok, Bool.false_eq_true, ite_false] at hy
      exact untilOk_ok draw ok n x hy

private theorem drawUpTo_fresh {A R B D Y : Type} {E : ℕ} [SampleableType R] [DecidableEq B]
    (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
    (f : A → Fin E → R → B) (H : D → Y) (a : A) (N : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ E) (xs : Fin k → B),
      some xs ∈ support (drawUpTo len enc dec Dset f H a N k hk) →
      ∀ j : Fin k, walk enc dec H (Fin.castLE hk j) 0 (len (Fin.castLE hk j)) (xs j) ∉ Dset
  | 0, _, xs, _, j => j.elim0
  | k + 1, hk, xs, h, j => by
    simp only [drawUpTo, support_bind, Set.mem_iUnion] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => simp at h
    | some ys =>
      simp only [support_bind, Set.mem_iUnion] at h
      obtain ⟨ox, hox, h⟩ := h
      cases ox with
      | none => simp at h
      | some x =>
        simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
        have hx := untilOk_ok _ _ N x hox
        subst h
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [fresh, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
          simp only [Fin.snoc_last]
          exact hx.1
        · have := drawUpTo_fresh len enc dec Dset f H a N k _ ys ho i
          simpa using this

/-- The commitments of a key that `redrawFuel` returns are its walks, and none is in `Dset`. -/
theorem redrawFuel_fresh {A R B D Y : Type} {E : ℕ} [SampleableType R] [DecidableEq B]
    (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
    (aux : ProbComp A) (f : A → Fin E → R → B) (N : ℕ) (H : D → Y)
    {k : (Fin E → B) × (Fin E → B)}
    (hk : some k ∈ support (redrawFuel len enc dec Dset aux f N H)) :
    k.2 = pkOf len enc dec H k.1 ∧ ∀ e, k.2 e ∉ Dset := by
  simp only [redrawFuel, support_bind, Set.mem_iUnion] at hk
  obtain ⟨a, -, o, ho, hk⟩ := hk
  cases o with
  | none => simp at hk
  | some x =>
    simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hk
    subst hk
    exact ⟨rfl, fun e => by simpa [pkOf] using drawUpTo_fresh len enc dec Dset f H a N E _ x ho e⟩

end Unbounded

end Introspection.Malleable.Chain
