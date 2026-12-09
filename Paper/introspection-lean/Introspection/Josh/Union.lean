import Introspection.Script.Basic
import Introspection.Script.Prob

/-! A searcher that picks among `n` answers: the union bound over released payloads (answer 6 of
    the reply to issue 7).

    `Construction.ForgerBound α` bounds, for ONE released payload `g₀`, the probability that a
    uniform challenge `w` admits a payload that passes the puzzle checks, whose base signature is
    valid and a variant of the released one. A searcher that may release any of `n` payloads
    `gs 0, ..., gs (n - 1)`, each of them a payload that the search returns at some challenge,
    wins at `w` when a variant of any one of them passes:

    * `ForgerBound.union`: that probability is at most `n * α`. `Construction.PicksWin` names
      the event and `ForgerBound.union_picksWin` is the same statement for it.
    * `ForgerBound.union_tries`: for `Q` independent uniform challenges, at most `Q * (n * α)`.

    The candidates `gs` are fixed before the challenges are drawn, as the released answers of the
    signer are in Theorem 2. A searcher whose candidates depend on the challenge at which the
    other message is tried is outside these statements (and outside Theorem 2), which is the
    point of the reply's answer 6: `α` is a per-try bound for one answer, `n * α` for `n`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S W G : Type} {t : Nat}

namespace Construction

/-- **The union bound over released payloads.** If the search returns each of `gs 0, ..., gs
    (n - 1)` at some challenge, a uniform challenge admits a passing payload whose valid base
    signature is a variant of the released one of some `gs i` with probability at most `n * α`. -/
theorem ForgerBound.union [SampleableType W] {c : Construction X V K P N S t W G} {α : ℝ≥0∞}
    (hα : c.ForgerBound α) (H : X → V) (k : K) {n : ℕ} (gs : Fin n → G)
    (hgs : ∀ i, ∃ w, c.search H k w = some (gs i)) :
    Pr{let w ← $ᵗ W}[∃ i, ∃ g, c.check (c.base.pk k) w g = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
      c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full (gs i))] ≤ n * α := by
  have h := prEvent_exists_le_card_mul ($ᵗ W)
    (fun (i : Fin n) (w : W) => ∃ g, c.check (c.base.pk k) w g = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
      c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full (gs i)))
    (fun i => hα H k (gs i) (hgs i))
  simpa only [Fintype.card_fin] using h

/-- **`Q` tries.** For `Q` independent uniform challenges the probability that one of them
    admits a variant of one of `n` released payloads that passes is at most `Q * (n * α)`:
    a search that wants a constant success probability needs about `1 / (n * α)` tries. -/
theorem ForgerBound.union_tries [SampleableType W] {c : Construction X V K P N S t W G}
    {α : ℝ≥0∞} (hα : c.ForgerBound α) (H : X → V) (k : K) {n : ℕ} (gs : Fin n → G)
    (hgs : ∀ i, ∃ w, c.search H k w = some (gs i)) (Q : ℕ) :
    Pr{let ws ← $ᵗ (Fin Q → W)}[∃ j, ∃ i, ∃ g, c.check (c.base.pk k) (ws j) g = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
      c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full (gs i))] ≤ Q * (n * α) := by
  have h := prEvent_exists_le_card_mul ($ᵗ (Fin Q → W))
    (fun (j : Fin Q) (ws : Fin Q → W) => ∃ i, ∃ g, c.check (c.base.pk k) (ws j) g = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
      c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full (gs i)))
    (fun j => prEvent_uniformTable_cell_le j _ _ fun ws => by
      simpa only [Function.update_self] using hα.union H k gs hgs)
  simpa only [Fintype.card_fin] using h

/-- The event of `ForgerBound.union`: at the challenge `w`, some payload `g` passes the puzzle
    checks, has a valid base signature, and is a variant of the one released by some candidate
    `gs i`. -/
def PicksWin (c : Construction X V K P N S t W G) (H : X → V) (k : K) {n : ℕ} (gs : Fin n → G)
    (w : W) : Prop :=
  ∃ i, ∃ g, c.check (c.base.pk k) w g = true ∧
    c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
    c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full (gs i))

/-- `ForgerBound.union` for the event `PicksWin`: with the candidates fixed, a uniform challenge
    makes a searcher that picks among them win with probability at most `n * α`. -/
theorem ForgerBound.union_picksWin [SampleableType W] {c : Construction X V K P N S t W G}
    {α : ℝ≥0∞} (hα : c.ForgerBound α) (H : X → V) (k : K) {n : ℕ} (gs : Fin n → G)
    (hgs : ∀ i, ∃ w, c.search H k w = some (gs i)) :
    Pr{let w ← $ᵗ W}[c.PicksWin H k gs w] ≤ n * α :=
  hα.union H k gs hgs

end Construction
end Introspection.Script
