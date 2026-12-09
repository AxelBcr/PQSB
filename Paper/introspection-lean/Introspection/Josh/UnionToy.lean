import Introspection.Josh.Union

/-! `ForgerBound.union` is not vacuous and its factor `n` cannot be dropped.

    A toy construction with `m` challenges and `n ≤ m` payloads in which payload `i` is the
    search's answer at the challenge `i`, and a payload passes the puzzle checks exactly at its
    own challenge. The variants of a released payload are the pairs with the same selection, so
    only the released payload itself is a variant:

    * `forgerBound`: the forger's bound holds with `α = 1 / m` (one answer, one challenge).
    * `union_tight`: for the `n` payloads together, a uniform challenge admits a passing variant
      of one of them with probability exactly `n * (1 / m)`.

    So the hypotheses of `ForgerBound.union` hold together with `α < 1`, the events of different
    candidates can be disjoint, and the probability of the union reaches the bound: Theorem 2's
    `α` for one released answer says nothing better than `n * α` for a searcher that may pick
    among `n`. -/
namespace Introspection.Josh.UnionToy
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

/-- The base scheme: one component with `n` selections and one signature, always valid. The
    variants of the answered requests `τ` are the pairs whose selection is the answered one. -/
def base (n : ℕ) : Malleable.Scheme Unit Unit Unit Unit (Fin n) Unit 1 where
  keygen := fun _ => pure ()
  pk := id
  sign := fun _ _ _ _ => ()
  allowed := fun _ _ _ => true
  verify := fun _ _ _ _ => true
  mall := fun _ _ τ => {x | ∃ s, τ 0 = some (x.1 0, s)}
  mall_mono := by
    rintro H p τ τ' h x ⟨s, hs⟩
    exact ⟨s, h 0 _ hs⟩
  mall_empty := by
    intro H p
    ext x
    simp [Requests.empty]
  mall_self := by
    intro H k n' _
    exact ⟨(), rfl⟩

/-- The toy construction: `m` challenges, `n` payloads; the search returns payload `i` at the
    challenge `i` (and nothing at the others), and payload `g` passes the checks exactly at the
    challenge `g`. -/
def toy (n m : ℕ) : Construction Unit Unit Unit Unit (Fin n) Unit 1 (Fin m) (Fin n) where
  base := base n
  search := fun _ _ w => if h : w.val < n then some ⟨w.val, h⟩ else none
  baseOf := fun g => (fun _ => g, fun _ => ())
  check := fun _ w g => decide (w.val = g.val)
  search_sign := by
    intro H k w g _
    rfl

/-- A payload that passes at `w` and is a variant of the released `g₀` is `g₀`, and `w` is its
    challenge. -/
theorem passes_iff (n m : ℕ) (H : Unit → Unit) (k : Unit) (g₀ g : Fin n) (w : Fin m) :
    (toy n m).check ((toy n m).base.pk k) w g = true ∧
      (toy n m).baseOf g ∈ (toy n m).base.mall H ((toy n m).base.pk k)
        ((toy n m).full g₀) ↔ w.val = g₀.val ∧ g = g₀ := by
  constructor
  · rintro ⟨hc, s, hs⟩
    have hc' : w.val = g.val := of_decide_eq_true hc
    have hs' : g₀ = g := by
      simpa only [toy, Construction.full, Option.some.injEq, Prod.mk.injEq, and_true] using hs
    subst hs'
    exact ⟨hc', rfl⟩
  · rintro ⟨hw, rfl⟩
    refine ⟨?_, (), rfl⟩
    exact decide_eq_true hw

/-- The forger's bound of Theorem 2 holds with `α = 1 / m`. -/
theorem forgerBound (n m : ℕ) [NeZero m] (hnm : n ≤ m) :
    (toy n m).ForgerBound ((m : ℝ≥0∞)⁻¹) := by
  intro H k g₀ _
  have h := SampleableType.prEvent_uniformSample_eq_singleton
    (⟨g₀.val, lt_of_lt_of_le g₀.2 hnm⟩ : Fin m)
  rw [Fintype.card_fin] at h
  rw [← h]
  refine prEvent_mono _ _ _ fun w hw => ?_
  obtain ⟨g, hc, -, hm⟩ := hw
  exact Fin.ext ((passes_iff n m H k g₀ g w).mp ⟨hc, hm⟩).1

/-- **The union bound is attained.** For the `n` payloads `0, ..., n - 1`, each released at some
    challenge, a uniform challenge admits a passing variant of one of them with probability
    exactly `n * (1 / m)`, the bound of `ForgerBound.union` at `α = 1 / m`. -/
theorem union_tight (n m : ℕ) [NeZero m] (hnm : n ≤ m) (H : Unit → Unit) (k : Unit) :
    Pr{let w ← $ᵗ (Fin m)}[∃ i : Fin n, ∃ g, (toy n m).check ((toy n m).base.pk k) w g = true ∧
      (toy n m).base.verify H ((toy n m).base.pk k) ((toy n m).baseOf g).1
        ((toy n m).baseOf g).2 = true ∧
      (toy n m).baseOf g ∈ (toy n m).base.mall H ((toy n m).base.pk k)
        ((toy n m).full (id i))] = n * (m : ℝ≥0∞)⁻¹ := by
  have hev : ∀ w : Fin m, (∃ i : Fin n, ∃ g, (toy n m).check ((toy n m).base.pk k) w g = true ∧
      (toy n m).base.verify H ((toy n m).base.pk k) ((toy n m).baseOf g).1
        ((toy n m).baseOf g).2 = true ∧
      (toy n m).baseOf g ∈ (toy n m).base.mall H ((toy n m).base.pk k)
        ((toy n m).full (id i))) ↔ w.val < n := by
    intro w
    constructor
    · rintro ⟨i, g, hc, -, hm⟩
      have h := ((passes_iff n m H k i g w).mp ⟨hc, hm⟩).1
      have := i.2
      omega
    · intro hw
      exact ⟨⟨w.val, hw⟩, ⟨w.val, hw⟩, decide_eq_true rfl, rfl,
        (passes_iff n m H k ⟨w.val, hw⟩ ⟨w.val, hw⟩ w).mpr ⟨rfl, rfl⟩ |>.2⟩
  rw [prEvent_congr _ _ _ hev, SampleableType.prEvent_uniformSample, Fin.card_filter_val_lt,
    Fintype.card_fin, min_eq_right hnm, div_eq_mul_inv]

/-- Every payload `i` is released at some challenge: the hypothesis `hgs` of
    `ForgerBound.union` for the candidates `0, ..., n - 1`. -/
theorem released (n m : ℕ) (hnm : n ≤ m) (H : Unit → Unit) (k : Unit) (i : Fin n) :
    ∃ w, (toy n m).search H k w = some i :=
  ⟨⟨i.val, lt_of_lt_of_le i.2 hnm⟩, by simp [toy]⟩

/-- `ForgerBound.union` applies to the toy, at `α = 1 / m` and the candidates `0, ..., n - 1`,
    and `union_tight` says that its bound is the probability. -/
theorem union_le (n m : ℕ) [NeZero m] (hnm : n ≤ m) (H : Unit → Unit) (k : Unit) :
    Pr{let w ← $ᵗ (Fin m)}[∃ i : Fin n, ∃ g, (toy n m).check ((toy n m).base.pk k) w g = true ∧
      (toy n m).base.verify H ((toy n m).base.pk k) ((toy n m).baseOf g).1
        ((toy n m).baseOf g).2 = true ∧
      (toy n m).baseOf g ∈ (toy n m).base.mall H ((toy n m).base.pk k)
        ((toy n m).full (id i))] ≤ n * (m : ℝ≥0∞)⁻¹ :=
  (forgerBound n m hnm).union H k id (released n m hnm H k)

end Introspection.Josh.UnionToy
