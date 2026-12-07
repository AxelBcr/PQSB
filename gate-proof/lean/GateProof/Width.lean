/-
The lengths for a first number of any byte length.

`Length.lean`, `Count.lean`, `Curve.lean`, `Exact.lean` and `Secp.lean` state the link between
the byte limit of a signature and the limit `L` on its second number for a first number of 30
bytes: `L = 2^(8 (cap - 37) - 1) - 1`. This file states the same for a first number of `w` bytes,
`L = 2^(8 (cap - 7 - w) - 1) - 1`. The old statements are the case `w = 30` and stay as they are.

Everything else in the proof is already stated for a limit `L` and a set `W` of signatures,
whatever the bytes are: S1 to S11, `gate_chance`, `gate_chance_given`, `GateSetup`, the lock, the
tries, the pool. So nothing there changes with the width of the first number. What changes is
which `L` and which `W` a byte limit gives, and how large the sum over `W` in the bound is. That
sum is counted in `gate-proof/check/`, not in Lean, as it was for 30 bytes.

* `sigLen_le_iff_w`, `construction_len_iff_w`, `shortSigs_r0_w`, `exactSigs_r0_w`,
  `not_short_of_long_w`: the bytes.
* `gate_count_script_w`, `gate_count_curve_w`: S11 for the script.
* `secp_large_of_len_w`, `secp_neg_large_of_len_w`, `secp_onlyPair_w`, `secp_gate_count_w`: on
  secp256k1 a first number of 18 to 32 bytes is at least `p - n`, so it has one pair of points,
  and its negative has at most two.
* `halfGenR`, `halfGenR_len`: the first number of 21 bytes that a reader proposed, with its
  length. That it is the first number of `((n + 1) / 2) G` is a fact about the curve and is
  computed in `multisig/research/scripts/gate_half_chain.py`, not proved here.
* `lenBoundW_21_58`, `lenBoundW_21_59`: with 21 bytes the limits of 58 and 59 bytes give the same
  `L` as 67 and 68 with 30.
-/
import GateProof.Exact
import GateProof.SecpPrime

namespace Gate

open Finset
open scoped Classical

/-- The limit on the second number for a first number of `w` bytes and a signature of at most
`cap` bytes: `L = 2^(8 (cap - 7 - w) - 1) - 1`. -/
def lenBoundW (w cap : ℕ) : ℕ := 2 ^ (8 * (cap - (7 + w)) - 1) - 1

/-- `lenBound` is the case of 30 bytes. -/
theorem lenBound_eq_lenBoundW (cap : ℕ) : lenBound cap = lenBoundW 30 cap := rfl

/-- With a first number of 21 bytes, 58 bytes give the limit of 67 with 30, and 59 that of 68. -/
theorem lenBoundW_21_58 : lenBoundW 21 58 = lenBound 67 := by norm_num [lenBoundW, lenBound]

theorem lenBoundW_21_59 : lenBoundW 21 59 = lenBound 68 := by norm_num [lenBoundW, lenBound]

/-- With a first number of `w` bytes, a signature has at most `cap` bytes exactly when its second
number is at most `L`. -/
theorem sigLen_le_iff_w {r s w cap : ℕ} (hr : derIntLen r = w) (hcap : 8 + w ≤ cap) :
    sigLen r s ≤ cap ↔ s ≤ lenBoundW w cap := by
  unfold sigLen lenBoundW
  rw [hr]
  have h : 7 + w + derIntLen s ≤ cap ↔ derIntLen s ≤ cap - (7 + w) := by omega
  rw [h, derIntLen_le_iff (by omega)]
  have : 0 < 2 ^ (8 * (cap - (7 + w)) - 1) := Nat.pos_of_ne_zero (by positivity)
  omega

/-- The statement for 30 bytes is this one. -/
example {r s cap : ℕ} (hr : derIntLen r = 30) (hcap : 38 ≤ cap) :
    sigLen r s ≤ cap ↔ s ≤ lenBound cap := sigLen_le_iff_w hr hcap

variable {n : ℕ} [Fact n.Prime]

/-- **S9, the bytes, for `w` bytes.** -/
theorem construction_len_iff_w {r0 t : ZMod n} {w cap : ℕ} (hr : derIntLen r0.val = w)
    (hcap : 8 + w ≤ cap) (ht : t ≠ 0) :
    (sigLen r0.val t.val ≤ cap ∨ sigLen r0.val (-t).val ≤ cap) ↔ Near (lenBoundW w cap) t := by
  rw [sigLen_le_iff_w hr hcap, sigLen_le_iff_w hr hcap, ZMod.neg_val, if_neg ht]
  rfl

omit [Fact n.Prime] in
/-- A number of two bytes or more is not zero. -/
theorem ne_zero_of_len_w [NeZero n] {r0 : ZMod n} {w : ℕ} (hw : 2 ≤ w)
    (hr : derIntLen r0.val = w) : r0 ≠ 0 := by
  rintro rfl
  rw [ZMod.val_zero, derIntLen_eq_iff hw] at hr
  have h1 := hr.1
  have h2 : 0 < 2 ^ (8 * w - 9) := Nat.pos_of_ne_zero (by positivity)
  omega

/-- The hypothesis `hW` of the count, for a first number of `w` bytes. -/
theorem shortSigs_r0_w {r0 : ZMod n} {w cap : ℕ} (hw : 2 ≤ w) (hr : derIntLen r0.val = w)
    (hcap : 8 + w ≤ cap) (s : ZMod n) (hs : s ≠ 0) :
    (r0, s) ∈ shortSigs cap ↔ s.val ≤ lenBoundW w cap := by
  simp only [shortSigs, mem_filter, mem_univ, true_and]
  rw [sigLen_le_iff_w hr hcap]
  exact ⟨fun h => h.2.2, fun h => ⟨ne_zero_of_len_w hw hr, hs, h⟩⟩

/-- An exact length, for a first number of `w` bytes. -/
theorem exactSigs_r0_w {r0 : ZMod n} {w cap : ℕ} (hw : 2 ≤ w) (hr : derIntLen r0.val = w)
    (hcap : 9 + w ≤ cap) (s : ZMod n) (hs : s ≠ 0) :
    (r0, s) ∈ exactSigs cap ↔ lenBoundW w (cap - 1) < s.val ∧ s.val ≤ lenBoundW w cap := by
  simp only [exactSigs, mem_filter, mem_univ, true_and]
  have h1 := sigLen_le_iff_w (s := s.val) hr (show 8 + w ≤ cap by omega)
  have h2 := sigLen_le_iff_w (s := s.val) hr (show 8 + w ≤ cap - 1 by omega)
  constructor
  · rintro ⟨-, -, h⟩
    exact ⟨by rw [← not_le, ← h2]; omega, h1.mp h.le⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨ne_zero_of_len_w hw hr, hs, ?_⟩
    have := h1.mpr hhi
    have : ¬sigLen r0.val s.val ≤ cap - 1 := fun h => absurd (h2.mp h) (by omega)
    omega

theorem not_short_of_long_w {r0 s : ZMod n} {w cap : ℕ} (hw : 2 ≤ w) (hr : derIntLen r0.val = w)
    (hcap : 8 + w ≤ cap) (hs : lenBoundW w cap < s.val) : (r0, s) ∉ shortSigs cap := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [shortSigs_r0_w hw hr hcap s hs0]
  omega

/-- **S11, for the script, for a first number of `w` bytes.** -/
theorem gate_count_script_w {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {w cap : ℕ}
    (hn : n ≠ 2) (hk : k ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hneg : ∀ N, fn (-N) = fn N) (hw : 2 ≤ w)
    (hr : derIntLen r0.val = w) (hcap : 8 + w ≤ cap) (hrange : InRange (lenBoundW w cap) s0) :
    n * (4 * lenBoundW w cap) ≤
      (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ≤
      n * (4 * lenBoundW w cap) +
        4 * ∑ x ∈ (shortSigs cap).filter (fun x => x.1 ≠ r0), lam fn x.1 ^ 2 * wt r0 x.1 :=
  gate_count (two_ne_zero_of hn) hk (ne_zero_of_len_w hw hr) hs0 hpair hneg hrange
    (shortSigs_r0_w hw hr hcap)

/-- **S11, for the script on a curve, for a first number of `w` bytes.** -/
theorem gate_count_curve_w {p : ℕ} {fn : ZMod n → ZMod n} (c : FirstCoord n p fn)
    {k r0 s0 : ZMod n} {w cap : ℕ} (hn : n ≠ 2) (hk : k ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0)
    (hlarge : p ≤ r0.val + n) (hw : 2 ≤ w) (hr : derIntLen r0.val = w) (hcap : 8 + w ≤ cap)
    (hrange : InRange (lenBoundW w cap) s0) :
    n * (4 * lenBoundW w cap) ≤
      (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ≤
      n * (4 * lenBoundW w cap) +
        4 * ∑ x ∈ (shortSigs cap).filter (fun x => x.1 ≠ r0), lam fn x.1 ^ 2 * wt r0 x.1 :=
  gate_count_script_w hn hk hs0 (c.onlyPair hk hfk hlarge) c.fn_neg' hw hr hcap hrange

/-! ### secp256k1 -/

/-- A number of 18 bytes or more is at least `p - n`. -/
theorem secp_large_of_len_w {v w : ℕ} (hw : 18 ≤ w) (h : derIntLen v = w) :
    secpP ≤ v + secpN := by
  have h1 := ((derIntLen_eq_iff (by omega)).mp h).1
  have h2 := secpP_sub_lt
  have h3 : (2 : ℕ) ^ 129 ≤ 2 ^ (8 * w - 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- For a number `v` of 2 to 32 bytes, `n - v` is at least `p - n` too. -/
theorem secp_neg_large_of_len_w {v w : ℕ} (hw2 : 2 ≤ w) (hw : w ≤ 32) (h : derIntLen v = w) :
    secpP ≤ (secpN - v) + secpN := by
  have h1 := ((derIntLen_eq_iff hw2).mp h).2
  have h3 : (2 : ℕ) ^ (8 * w - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : secpP + 2 ^ 255 ≤ 2 * secpN := by norm_num [secpP, secpN]
  omega

/-- The first number that a reader proposed: that of `((n + 1) / 2) G`, as computed outside
Lean. -/
def halfGenR : ℕ := 0x3b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63

/-- It has 21 bytes. -/
theorem halfGenR_len : derIntLen halfGenR = 21 :=
  (derIntLen_eq_iff (by norm_num)).mpr ⟨by norm_num [halfGenR], by norm_num [halfGenR]⟩

/-- **A first number of 18 to 32 bytes on secp256k1** has exactly one pair of points, and its
negative has at most two. -/
theorem secp_onlyPair_w {fn : ZMod secpN → ZMod secpN} (c : FirstCoord secpN secpP fn)
    {k r0 : ZMod secpN} {w : ℕ} (hk : k ≠ 0) (hfk : fn k = r0) (hw : 18 ≤ w) (hw' : w ≤ 32)
    (hr : derIntLen r0.val = w) : OnlyPair fn r0 k ∧ lam fn (-r0) ≤ 2 := by
  refine ⟨c.onlyPair hk hfk (secp_large_of_len_w hw hr), c.lam_le_two ?_⟩
  rw [ZMod.neg_val, if_neg (ne_zero_of_len_w (by omega) hr)]
  exact secp_neg_large_of_len_w (by omega) hw' hr

/-- **S11 at the order of secp256k1, for a first number of 18 to 32 bytes.** -/
theorem secp_gate_count_w {fn : ZMod secpN → ZMod secpN} (c : FirstCoord secpN secpP fn)
    {k r0 s0 : ZMod secpN} {w cap : ℕ} (hk : k ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0)
    (hw : 18 ≤ w) (hr : derIntLen r0.val = w) (hcap : 8 + w ≤ cap)
    (hrange : InRange (lenBoundW w cap) s0) :
    secpN * (4 * lenBoundW w cap) ≤
      (univ.filter (fun p : ZMod secpN × ZMod secpN =>
        GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod secpN × ZMod secpN =>
        GatePass fn r0 s0 (shortSigs cap) p.1 p.2)).card ≤
      secpN * (4 * lenBoundW w cap) +
        4 * ∑ x ∈ (shortSigs cap).filter (fun x => x.1 ≠ r0), lam fn x.1 ^ 2 * wt r0 x.1 :=
  gate_count_curve_w c (by norm_num [secpN]) hk hs0 hfk (secp_large_of_len_w hw hr) (by omega)
    hr hcap hrange

/-! ### The chance of a gate, for a first number of any byte length -/

/-- **`gate_chance` for a first number of `w` bytes and a limit of `cap` bytes.** The signatures
counted are all of at most `cap` bytes, `shortSigs cap`, with any first number. The limit of the
second number of `T` is `lenBoundW w cap`. With `w = 21` and `cap` 58 or 59 these are the gates
of the short first number. `card_otherPairs_le`, `card_otherTypeTuples_le` and `gate_chance` are
stated for any set of signatures and any limit, and are used here as they stand. -/
theorem gate_chance_w {Ty : Type*} [Fintype Ty] {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n}
    {w cap : ℕ} (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hneg : ∀ N, fn (-N) = fn N) (hw : 2 ≤ w)
    (hr : derIntLen r0.val = w) (hcap : 8 + w ≤ cap) (hrange : InRange (lenBoundW w cap) s0) :
    (4 * lenBoundW w cap : ℚ) / n ≤ chance (txPass fn r0 s0 (shortSigs cap) h) ∧
    chance (txPass fn r0 s0 (shortSigs cap) h) ≤ (4 * lenBoundW w cap : ℚ) / n
      + (4 * ∑ x ∈ (shortSigs cap).filter (fun x => x.1 ≠ r0), lam fn x.1 ^ 2 * wt r0 x.1 : ℕ)
          / (n : ℚ) ^ 2
      + (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ x ∈ shortSigs cap, lam fn x.1 ^ 2 : ℕ) / (n : ℚ) ^ 2) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  exact gate_chance h h2 hk (ne_zero_of_len_w hw hr) hs0 hpair hneg hrange
    (fun s hs => shortSigs_r0_w hw hr hcap s hs)

/-! ### The public scalar -/

/-- The scalar `(n + 1) / 2` of the short first number, as a number. -/
def halfScalar : ℕ := (secpN + 1) / 2

/-- Twice the scalar is 1 modulo `n`. -/
theorem two_mul_halfScalar : 2 * halfScalar = secpN + 1 := by norm_num [halfScalar, secpN]

section

variable [Fact (Nat.Prime secpN)]

/-- A scalar `k` with `2 k = 1` is not zero. -/
theorem half_ne_zero {k : ZMod secpN} (h : 2 * k = 1) : k ≠ 0 := by
  rintro rfl
  simp at h

/-- **The public scalar meets what the proof asks of a scalar.** `k` is the scalar with
`2 k = 1`, and the first number of `k G` is `halfGenR`: that second fact is about the curve and is
a hypothesis here, checked in Python. Then `k` is not zero, the first number has exactly one pair
of points, and its negative has at most two. These are all the hypotheses that the theorems put
on a scalar and its first number. None of them says that the scalar is unknown to anyone, or that
two locks have different ones. -/
theorem half_setup {fn : ZMod secpN → ZMod secpN} (c : FirstCoord secpN secpP fn)
    {k : ZMod secpN} (h2k : 2 * k = 1) (hfk : fn k = (halfGenR : ZMod secpN)) :
    k ≠ 0 ∧ ((halfGenR : ZMod secpN)) ≠ 0 ∧ OnlyPair fn (halfGenR : ZMod secpN) k ∧
      lam fn (-(halfGenR : ZMod secpN)) ≤ 2 := by
  have hval : ((halfGenR : ℕ) : ZMod secpN).val = halfGenR :=
    ZMod.val_natCast_of_lt (by norm_num [halfGenR, secpN])
  have hlen : derIntLen ((halfGenR : ℕ) : ZMod secpN).val = 21 := by rw [hval, halfGenR_len]
  have hk := half_ne_zero h2k
  obtain ⟨h1, h2⟩ := secp_onlyPair_w c hk hfk (by norm_num) (by norm_num) hlen
  refine ⟨hk, ?_, h1, h2⟩
  intro h0
  rw [h0, ZMod.val_zero] at hval
  norm_num [halfGenR] at hval

end

end Gate
