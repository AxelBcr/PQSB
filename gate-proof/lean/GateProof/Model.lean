/-
The hypotheses can be met. A theorem whose hypotheses contradict each other proves nothing, so this
file gives a first number for which they all hold: the square of the scalar. It is not a curve. It
has the two properties the argument uses: a point and its negative have the same first number, and
every first number has exactly one pair of points.
-/
import GateProof.Curve

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]

/-- With the square as first number, every `R0 = k G` has exactly one pair of points. -/
theorem onlyPair_sq (k : ZMod n) : OnlyPair (fun N : ZMod n => N ^ 2) (k ^ 2) k :=
  fun _ _ => sq_eq_sq_iff_eq_or_eq_neg

instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- All hypotheses of `gate_count` hold for `n = 67`, `k = 3`, `s0 = 10` and `L = 2`, with the
signatures whose second number is at most 2 as the set within the limit. -/
example :
    67 * (4 * 2) ≤ (univ.filter (fun p : ZMod 67 × ZMod 67 =>
      GatePass (fun N => N ^ 2) (3 ^ 2) 10 (univ.filter (fun w => w.2.val ≤ 2)) p.1 p.2)).card :=
  (gate_count (n := 67) (fn := fun N => N ^ 2) (k := 3) (r0 := 3 ^ 2) (s0 := 10) (L := 2)
    (W := univ.filter (fun w => w.2.val ≤ 2))
    (by decide) (by decide) (by decide) (by decide) (onlyPair_sq 3) (fun N => by ring)
    (by unfold InRange; decide) (fun s _ => by simp)).1

end Gate
