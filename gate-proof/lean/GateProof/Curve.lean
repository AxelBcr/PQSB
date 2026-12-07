/-
How the setting of `Basic.lean` sits on a curve.

1. Points and scalars: verification on a group of points is verification on scalars.
2. The first number as a first coordinate reduced modulo `n`: a first number `r0 ≥ p - n` has
   exactly one pair of points, which is the hypothesis `OnlyPair` of S2, S5 and S11.
3. S11 with the set of signatures that the byte limit of the script gives.
-/
import GateProof.Count

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]

/-! ### Points and scalars -/

section Points

variable {E : Type*} [AddCommGroup E] [Module (ZMod n) E]

/-- ECDSA verification on points. `G` is the generator, `fnPt` the first number of a point, `Q` the
key. -/
def VerifyPt (G : E) (fnPt : E → ZMod n) (Q : E) (z r s : ZMod n) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧ (z / s) • G + (r / s) • Q ≠ 0 ∧ fnPt ((z / s) • G + (r / s) • Q) = r

/-- Verification on points, for the key `q G`, is verification on scalars with the first number
`N ↦ fnPt (N G)`. -/
theorem verifyPt_iff {G : E} (hG : G ≠ 0) (fnPt : E → ZMod n) (q z r s : ZMod n) :
    VerifyPt G fnPt (q • G) z r s ↔ Verify (fun N => fnPt (N • G)) q z r s := by
  have h : (z / s) • G + (r / s) • q • G = noncePoint q z r s • G := by
    rw [noncePoint, add_smul, mul_smul]
  unfold VerifyPt Verify
  rw [h, smul_ne_zero_iff]
  simp [hG]

/-- If a point and its negative have the same first number, so do a scalar and its negative. -/
theorem fn_neg_of_points (G : E) {fnPt : E → ZMod n} (hneg : ∀ P, fnPt (-P) = fnPt P)
    (N : ZMod n) : fnPt ((-N) • G) = fnPt (N • G) := by
  rw [neg_smul, hneg]

end Points

/-! ### The first number as a first coordinate -/

/-- A curve like secp256k1, as far as the argument needs it. `x N` is the first coordinate of the
point `N G`, a number below the field prime `p`. Two points with the same first coordinate are
equal or opposite. The first number is the first coordinate reduced modulo `n`. -/
structure FirstCoord (n p : ℕ) (fn : ZMod n → ZMod n) where
  /-- the first coordinate -/
  x : ZMod n → ℕ
  x_lt : ∀ N, N ≠ 0 → x N < p
  x_neg : ∀ N, x (-N) = x N
  x_inj : ∀ N M, N ≠ 0 → M ≠ 0 → x N = x M → M = N ∨ M = -N
  fn_eq : ∀ N, N ≠ 0 → fn N = ((x N : ℕ) : ZMod n)

/-- A point and its negative have the same first number. -/
theorem FirstCoord.fn_neg {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn) (N : ZMod n)
    (hN : N ≠ 0) : fn (-N) = fn N := by
  rw [c.fn_eq N hN, c.fn_eq (-N) (neg_ne_zero.mpr hN), c.x_neg]

/-- The same for every scalar, the identity included, as the theorems on scalars ask for it. -/
theorem FirstCoord.fn_neg' {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn) (N : ZMod n) :
    fn (-N) = fn N := by
  by_cases hN : N = 0
  · rw [hN, neg_zero]
  · exact c.fn_neg N hN

/-- A point whose first number is at least `p - n` has that number as its first coordinate. -/
theorem FirstCoord.x_eq {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn) {r : ZMod n}
    (hlarge : p ≤ r.val + n) {N : ZMod n} (hN : N ≠ 0) (h : fn N = r) : c.x N = r.val := by
  have hn : 0 < n := (Fact.out : n.Prime).pos
  have h1 := c.x_lt N hN
  have h2 : r.val = c.x N % n := by rw [← h, c.fn_eq N hN, ZMod.val_natCast]
  have h3 := Nat.div_add_mod (c.x N) n
  have h4 : c.x N / n = 0 := by
    by_contra hne
    have : n ≤ n * (c.x N / n) := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hne)
    omega
  rw [h4] at h3
  omega

/-- **The hypothesis of S2, S5 and S11 from the size of `r0`.** If `r0 ≥ p - n` and `R0 = k G` has
first number `r0`, the points with first number `r0` are exactly `R0` and `-R0`. -/
theorem FirstCoord.onlyPair {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn)
    {k r0 : ZMod n} (hk : k ≠ 0) (hfk : fn k = r0) (hlarge : p ≤ r0.val + n) :
    OnlyPair fn r0 k := by
  intro N hN
  constructor
  · intro h
    exact c.x_inj k N hk hN ((c.x_eq hlarge hk hfk).trans (c.x_eq hlarge hN h).symm)
  · rintro (rfl | rfl)
    · exact hfk
    · rw [c.fn_neg k hk, hfk]

/-- A first number of at least `p - n` has at most two points. -/
theorem FirstCoord.lam_le_two {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn)
    {r : ZMod n} (hlarge : p ≤ r.val + n) : lam fn r ≤ 2 := by
  unfold lam
  rcases (points fn r).eq_empty_or_nonempty with h | ⟨N0, hN0⟩
  · rw [h]; simp
  · rw [mem_points] at hN0
    have hp := c.onlyPair hN0.1 hN0.2 hlarge
    refine (card_le_card (?_ : points fn r ⊆ {N0, -N0})).trans card_le_two
    intro N hN
    rw [mem_points] at hN
    rw [mem_insert, mem_singleton]
    exact (hp N hN.1).mp hN.2

/-- At most two points have a given first coordinate. -/
theorem FirstCoord.card_x_le_two {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn) (v : ℕ) :
    (univ.filter (fun N : ZMod n => N ≠ 0 ∧ c.x N = v)).card ≤ 2 := by
  rcases (univ.filter (fun N : ZMod n => N ≠ 0 ∧ c.x N = v)).eq_empty_or_nonempty with h | ⟨N0, hN0⟩
  · rw [h]; simp
  · rw [mem_filter] at hN0
    refine (card_le_card (?_ : _ ⊆ ({N0, -N0} : Finset (ZMod n)))).trans card_le_two
    intro N hN
    rw [mem_filter] at hN
    rw [mem_insert, mem_singleton]
    exact c.x_inj N0 N hN0.2.1 hN.2.1 (hN0.2.2.trans hN.2.2.symm)

/-- When `p ≤ 2n`, as on secp256k1, every first number has at most four points. -/
theorem FirstCoord.lam_le_four {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn)
    (hp : p ≤ 2 * n) (r : ZMod n) : lam fn r ≤ 4 := by
  have hn : 0 < n := (Fact.out : n.Prime).pos
  have hsub : points fn r ⊆ univ.filter (fun N : ZMod n => N ≠ 0 ∧ c.x N = r.val) ∪
      univ.filter (fun N : ZMod n => N ≠ 0 ∧ c.x N = r.val + n) := by
    intro N hN
    rw [mem_points] at hN
    have h1 := c.x_lt N hN.1
    have h2 : r.val = c.x N % n := by rw [← hN.2, c.fn_eq N hN.1, ZMod.val_natCast]
    have h3 := Nat.div_add_mod (c.x N) n
    have h4 : c.x N / n ≤ 1 := by
      by_contra hne
      have : n * 2 ≤ n * (c.x N / n) := Nat.mul_le_mul_left n (by omega)
      omega
    rw [mem_union, mem_filter, mem_filter]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with h0 | h1'
    · left; rw [h0] at h3; exact ⟨mem_univ _, hN.1, by omega⟩
    · right; rw [h1'] at h3; exact ⟨mem_univ _, hN.1, by omega⟩
  unfold lam
  calc (points fn r).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add (c.card_x_le_two _) (c.card_x_le_two _)

/-! ### S11 with the byte limit of the script -/

/-- **S11, for the script.** `r0` has 30 bytes, the limit is `cap` bytes, `L = lenBound cap`, and
the signatures within the limit are those of at most `cap` bytes. The number of pairs of digests
for which some signature of the type of `H` passes is between `n · 4L` and `n · 4L` plus the bound
on the other signatures. -/
theorem gate_count_script {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {cap : ℕ}
    (hn : n ≠ 2) (hk : k ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hneg : ∀ N, fn (-N) = fn N)
    (hr : derIntLen r0.val = 30) (hcap : 38 ≤ cap) (hrange : InRange (lenBound cap) s0) :
    n * (4 * lenBound cap) ≤
      (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ≤
      n * (4 * lenBound cap) +
        4 * ∑ w ∈ (shortSigs cap).filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 :=
  gate_count (two_ne_zero_of hn) hk (ne_zero_of_len hr) hs0 hpair hneg hrange
    (shortSigs_r0 hr hcap)

/-- **S11, for the script on a curve.** The same with the hypotheses of the construction: `r0` is
the first number of `R0 = k G`, it has 30 bytes, and it is at least `p - n`. -/
theorem gate_count_curve {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn)
    {k r0 s0 : ZMod n} {cap : ℕ} (hn : n ≠ 2) (hk : k ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0)
    (hlarge : p ≤ r0.val + n) (hr : derIntLen r0.val = 30) (hcap : 38 ≤ cap)
    (hrange : InRange (lenBound cap) s0) :
    n * (4 * lenBound cap) ≤
      (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ≤
      n * (4 * lenBound cap) +
        4 * ∑ w ∈ (shortSigs cap).filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 :=
  gate_count_script hn hk hs0 (c.onlyPair hk hfk hlarge) c.fn_neg' hr hcap hrange

/-- A signature with first number `r0` and a second number over `L` is not within the limit,
whatever else holds of it. This is the refused spend of the node runs: `T` one byte too long with
all four checks valid. -/
theorem not_short_of_long {r0 s : ZMod n} {cap : ℕ} (hr : derIntLen r0.val = 30)
    (hcap : 38 ≤ cap) (hs : lenBound cap < s.val) : (r0, s) ∉ shortSigs cap := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [shortSigs_r0 hr hcap s hs0]
  omega

end Gate
