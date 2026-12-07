/-
The length limit (S9) and a table of openings (S10).

The first part is about bytes: how long the encoding of a signature is. The second part is about
which second numbers are short, as numbers below `n`, and counts them.
-/
import GateProof.Cases

namespace Gate

/-! ### The encoding -/

/-- The bytes of a non-negative integer in DER: the least `w` with `v < 2^(8w - 1)`. The top bit of
the first byte is the sign, so a number of `b` bits takes `b / 8 + 1` bytes. -/
def derIntLen (v : ℕ) : ℕ := Nat.size v / 8 + 1

/-- **Encoding length.** A number below `2^(8w - 1)` encodes in at most `w` bytes, and one that is
not below it needs more. -/
theorem derIntLen_le_iff {v w : ℕ} (hw : 1 ≤ w) : derIntLen v ≤ w ↔ v < 2 ^ (8 * w - 1) := by
  unfold derIntLen
  rw [← Nat.size_le]
  omega

theorem derIntLen_eq_iff {v w : ℕ} (hw : 2 ≤ w) :
    derIntLen v = w ↔ 2 ^ (8 * w - 9) ≤ v ∧ v < 2 ^ (8 * w - 1) := by
  have h1 := derIntLen_le_iff (v := v) (w := w) (by omega)
  have h2 := derIntLen_le_iff (v := v) (w := w - 1) (by omega)
  have e : 8 * (w - 1) - 1 = 8 * w - 9 := by omega
  rw [e] at h2
  omega

/-- The bytes of a signature as the script sees it: 6 bytes of DER framing, the two numbers, and
the type byte. -/
def sigLen (r s : ℕ) : ℕ := 7 + derIntLen r + derIntLen s

/-- The limit on the second number: `L = 2^(8 (cap - 37) - 1) - 1`. -/
def lenBound (cap : ℕ) : ℕ := 2 ^ (8 * (cap - 37) - 1) - 1

/-- With a first number of 30 bytes, a signature has at most `cap` bytes exactly when its second
number is at most `L`. -/
theorem sigLen_le_iff {r s cap : ℕ} (hr : derIntLen r = 30) (hcap : 38 ≤ cap) :
    sigLen r s ≤ cap ↔ s ≤ lenBound cap := by
  unfold sigLen lenBound
  rw [hr]
  have h : 7 + 30 + derIntLen s ≤ cap ↔ derIntLen s ≤ cap - 37 := by omega
  rw [h, derIntLen_le_iff (by omega)]
  have : 0 < 2 ^ (8 * (cap - 37) - 1) := Nat.pos_of_ne_zero (by positivity)
  omega

example : lenBound 67 = 2 ^ 239 - 1 := by norm_num [lenBound]
example : lenBound 68 = 2 ^ 247 - 1 := by norm_num [lenBound]

/-! ### Short second numbers -/

variable {n : ℕ} [Fact n.Prime]

/-- `t` or `n - t` is at most `L`, as numbers below `n`. -/
def Near (L : ℕ) (t : ZMod n) : Prop := t.val ≤ L ∨ n - t.val ≤ L

/-- `t` is the second number of a signature, and `(r0, t)` or `(r0, n - t)` is within the limit. -/
def Fits (L : ℕ) (t : ZMod n) : Prop := t ≠ 0 ∧ Near L t

/-- The range of the second number of an opening that the statements below use:
`L < s0 < n / 2 - L`. The construction asks for more, `2L < s0 < n / 2 - 2L`. -/
def InRange (L : ℕ) (s0 : ZMod n) : Prop := L < s0.val ∧ 2 * s0.val + 2 * L < n

omit [Fact n.Prime] in
/-- The range of the construction is inside the range used here. -/
theorem inRange_of_construction {L : ℕ} {s0 : ZMod n} (h1 : 2 * L < s0.val)
    (h2 : s0.val < n / 2 - 2 * L) : InRange L s0 := by
  unfold InRange; omega

/-- Two second numbers are more than `2L` apart. -/
def Apart (L : ℕ) (a b : ZMod n) : Prop := a.val + 2 * L < b.val ∨ b.val + 2 * L < a.val

theorem near_iff {L : ℕ} {t : ZMod n} : Near L t ↔ ∃ i : ℤ, |i| ≤ L ∧ t = (i : ZMod n) := by
  have hn : 0 < n := (Fact.out : n.Prime).pos
  have hlt := ZMod.val_lt t
  constructor
  · rintro (h | h)
    · refine ⟨((t.val : ℕ) : ℤ), ?_, by simp⟩
      rw [abs_le]; omega
    · refine ⟨((t.val : ℕ) : ℤ) - n, ?_, by simp⟩
      rw [abs_le]; omega
  · rintro ⟨i, hi, rfl⟩
    rw [abs_le] at hi
    rcases le_or_gt 0 i with h0 | h0
    · left
      lift i to ℕ using h0
      rw [Int.cast_natCast, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -(m : ℤ) := ⟨i.natAbs, by omega⟩
      rw [Int.cast_neg, Int.cast_natCast]
      by_cases hm : (m : ZMod n) = 0
      · left; simp [hm]
      · right
        rw [ZMod.neg_val, if_neg hm, ZMod.val_natCast]
        have := Nat.mod_le m n
        have := Nat.mod_lt m hn
        omega

theorem near_neg {L : ℕ} {t : ZMod n} : Near L (-t) ↔ Near L t := by
  simp only [near_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨-i, by simpa using hi, by rw [Int.cast_neg, ← h, neg_neg]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨-i, by simpa using hi, by simp⟩

/-- If `a` and `b` are both within `L` of zero, their difference is within `2L`. -/
theorem near_sub {L : ℕ} {a b : ZMod n} (ha : Near L a) (hb : Near L b) : Near (2 * L) (a - b) := by
  rw [near_iff] at *
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  refine ⟨i - j, ?_, by simp⟩
  rw [abs_le] at *
  push_cast
  omega

/-- A number `m` with `L < m < n - L` is not within `L` of zero. -/
theorem not_near_natCast {L m : ℕ} (h1 : L < m) (h2 : m + L < n) : ¬ Near L ((m : ℕ) : ZMod n) := by
  unfold Near
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

/-- If `c` and `c'` are more than `2L` apart modulo `n`, no `d` has both `c + d` and `c' + d`
within `L` of zero. -/
theorem not_near_both {L : ℕ} {c c' : ZMod n} (hfar : ¬ Near (2 * L) (c - c')) (d : ZMod n) :
    ¬ (Near L (c + d) ∧ Near L (c' + d)) := by
  rintro ⟨h1, h2⟩
  apply hfar
  have := near_sub h1 h2
  rwa [add_sub_add_right_eq_sub] at this

omit [Fact n.Prime] in
/-- An opening in range is itself over the limit, and so is its negative. -/
theorem InRange.not_near {L : ℕ} {s0 : ZMod n} (h : InRange L s0) : ¬ Near L s0 := by
  unfold InRange at h
  unfold Near
  omega

omit [Fact n.Prime] in
theorem InRange.two_mul_lt {L : ℕ} {s0 : ZMod n} (h : InRange L s0) : 2 * L < n := by
  unfold InRange at h; omega

/-- For an opening in range, `2 s0` is more than `2L` from zero. -/
theorem InRange.far_self {L : ℕ} {s0 : ZMod n} (h : InRange L s0) : ¬ Near (2 * L) (s0 - -s0) := by
  have e : s0 - -s0 = ((2 * s0.val : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [e]
  unfold InRange at h
  exact not_near_natCast (by omega) (by omega)

/-- For two openings in range, `s0 + s0'` is more than `2L` from zero. -/
theorem InRange.far_add {L : ℕ} {a b : ZMod n} (ha : InRange L a) (hb : InRange L b) :
    ¬ Near (2 * L) (a + b) := by
  have e : a + b = ((a.val + b.val : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e]
  unfold InRange at ha hb
  exact not_near_natCast (by omega) (by omega)

/-- For two openings in range and more than `2L` apart, `s0 - s0'` is more than `2L` from zero. -/
theorem InRange.far_sub {L : ℕ} {a b : ZMod n} (ha : InRange L a) (hb : InRange L b)
    (hab : Apart L a b) : ¬ Near (2 * L) (a - b) := by
  have key : ∀ {a b : ZMod n}, InRange L a → b.val + 2 * L < a.val → ¬ Near (2 * L) (a - b) := by
    intro a b ha hlt
    have e : a - b = ((a.val - b.val : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [e]
    unfold InRange at ha
    exact not_near_natCast (by omega) (by omega)
  rcases hab with h | h
  · have := key hb h
    rwa [← near_neg, neg_sub] at this
  · exact key ha h

/-! ### Counting -/

open Finset
open scoped Classical

/-- The numbers within `L` of zero: `2L + 1` of them. -/
theorem card_near {L : ℕ} (hL : 2 * L < n) :
    (univ.filter (fun t : ZMod n => Near L t)).card = 2 * L + 1 := by
  have himg : univ.filter (fun t : ZMod n => Near L t)
      = (Icc (-(L : ℤ)) L).image (fun i : ℤ => (i : ZMod n)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_Icc, near_iff, abs_le]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [himg, card_image_of_injOn, Int.card_Icc]
  · omega
  · intro i hi j hj h
    rw [mem_coe, mem_Icc] at hi hj
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j n).mp h
    have : j - i = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    omega

/-- The second numbers of signatures within the limit: `2L` of them. -/
theorem card_fits {L : ℕ} (hL : 2 * L < n) :
    (univ.filter (fun t : ZMod n => Fits L t)).card = 2 * L := by
  have h : univ.filter (fun t : ZMod n => Fits L t)
      = (univ.filter (fun t : ZMod n => Near L t)).erase 0 := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_erase, Fits]
  have h0 : (0 : ZMod n) ∈ univ.filter (fun t : ZMod n => Near L t) := by
    simp [Near]
  rw [h, card_erase_of_mem h0, card_near hL]
  rfl

/-- The values of `d = (Y - X) / k` for which the `T` of the construction with sign `e` is a
signature within the limit. -/
noncomputable def passSet (L : ℕ) (s0 e : ZMod n) : Finset (ZMod n) :=
  univ.filter (fun d => Fits L (e * s0 + d))

/-- The values of `d` within `L` of `-e s0`. One more than `passSet`: it has `d = -e s0`, for which
`t = 0` and `T` is no signature. -/
noncomputable def nearSet (L : ℕ) (s0 e : ZMod n) : Finset (ZMod n) :=
  univ.filter (fun d => Near L (e * s0 + d))

/-- The values of `d` for which the `T` of the construction is within the limit for one of the
two signs. -/
noncomputable def passAll (L : ℕ) (s0 : ZMod n) : Finset (ZMod n) :=
  passSet L s0 1 ∪ passSet L s0 (-1)

theorem mem_passSet {L : ℕ} {s0 e d : ZMod n} : d ∈ passSet L s0 e ↔ Fits L (e * s0 + d) := by
  simp [passSet]

theorem mem_passAll {L : ℕ} {s0 d : ZMod n} :
    d ∈ passAll L s0 ↔ ∃ e, IsSign e ∧ Fits L (e * s0 + d) := by
  simp only [passAll, mem_union, mem_passSet, IsSign]
  constructor
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  · rintro ⟨e, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- **S9, the bytes.** With a first number of 30 bytes, one of the two forms `(r0, t)`, `(r0, n - t)`
of the `T` of the construction has at most `cap` bytes exactly when `t` or `n - t` is at most `L`. -/
theorem construction_len_iff {r0 t : ZMod n} {cap : ℕ} (hr : derIntLen r0.val = 30)
    (hcap : 38 ≤ cap) (ht : t ≠ 0) :
    (sigLen r0.val t.val ≤ cap ∨ sigLen r0.val (-t).val ≤ cap) ↔ Near (lenBound cap) t := by
  rw [sigLen_le_iff hr hcap, sigLen_le_iff hr hcap, ZMod.neg_val, if_neg ht]
  rfl

/-- **S9, the count as written.** For a fixed opening and sign, the values of `(Y - X) / k` within
`L` of `-e s0` are `2L + 1`. -/
theorem card_nearSet {L : ℕ} (hL : 2 * L < n) (s0 e : ZMod n) :
    (nearSet L s0 e).card = 2 * L + 1 := by
  have h : nearSet L s0 e
      = (univ.filter (fun t : ZMod n => Near L t)).image (fun t => t - e * s0) := by
    ext d
    simp only [nearSet, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨e * s0 + d, h, by ring⟩
    · rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [h, card_image_of_injective _ (sub_left_injective), card_near hL]

/-- **S9, the count of signatures.** For a fixed opening and sign, the `T` of the construction is
a signature within the limit for exactly `2L` values of `(Y - X) / k`. -/
theorem card_passSet {L : ℕ} (hL : 2 * L < n) (s0 e : ZMod n) :
    (passSet L s0 e).card = 2 * L := by
  have h : passSet L s0 e
      = (univ.filter (fun t : ZMod n => Fits L t)).image (fun t => t - e * s0) := by
    ext d
    simp only [passSet, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨e * s0 + d, h, by ring⟩
    · rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [h, card_image_of_injective _ (sub_left_injective), card_fits hL]

/-- **S9, the two signs.** For an opening in range, no value of `(Y - X) / k` is within the limit
for both signs. -/
theorem nearSet_disjoint {L : ℕ} {s0 : ZMod n} (h : InRange L s0) :
    Disjoint (nearSet L s0 1) (nearSet L s0 (-1)) := by
  rw [disjoint_left]
  intro d h1 h2
  simp only [nearSet, mem_filter, mem_univ, true_and, one_mul, neg_one_mul] at h1 h2
  exact not_near_both h.far_self d ⟨h1, h2⟩

theorem passSet_subset_nearSet (L : ℕ) (s0 e : ZMod n) : passSet L s0 e ⊆ nearSet L s0 e := by
  intro d hd
  simp only [passSet, nearSet, mem_filter, mem_univ, true_and] at hd ⊢
  exact hd.2

theorem passSet_disjoint {L : ℕ} {s0 : ZMod n} (h : InRange L s0) :
    Disjoint (passSet L s0 1) (passSet L s0 (-1)) :=
  (nearSet_disjoint h).mono (passSet_subset_nearSet _ _ _) (passSet_subset_nearSet _ _ _)

/-- One opening in range passes for exactly `4L` values of `(Y - X) / k`. -/
theorem card_passAll {L : ℕ} {s0 : ZMod n} (h : InRange L s0) : (passAll L s0).card = 4 * L := by
  unfold passAll
  rw [card_union_of_disjoint (passSet_disjoint h), card_passSet h.two_mul_lt,
    card_passSet h.two_mul_lt]
  omega

/-- **S10. Two openings.** If two openings in range have second numbers more than `2L` apart, no
value of `(Y - X) / k` is within `L` for both, whatever the signs. -/
theorem nearSet_disjoint_of_apart {L : ℕ} {a b : ZMod n} (ha : InRange L a) (hb : InRange L b)
    (hab : Apart L a b) {e e' : ZMod n} (he : IsSign e) (he' : IsSign e') :
    Disjoint (nearSet L a e) (nearSet L b e') := by
  rw [disjoint_left]
  intro d h1 h2
  simp only [nearSet, mem_filter, mem_univ, true_and] at h1 h2
  have far : ¬ Near (2 * L) (e * a - e' * b) := by
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · rw [show (1 : ZMod n) * a - 1 * b = a - b by ring]
      exact ha.far_sub hb hab
    · rw [show (1 : ZMod n) * a - -1 * b = a + b by ring]
      exact ha.far_add hb
    · rw [show (-1 : ZMod n) * a - 1 * b = -(a + b) by ring, near_neg]
      exact ha.far_add hb
    · rw [show (-1 : ZMod n) * a - -1 * b = -(a - b) by ring, near_neg]
      exact ha.far_sub hb hab
  exact not_near_both far d ⟨h1, h2⟩

theorem passAll_disjoint_of_apart {L : ℕ} {a b : ZMod n} (ha : InRange L a) (hb : InRange L b)
    (hab : Apart L a b) : Disjoint (passAll L a) (passAll L b) := by
  have key : ∀ {e e' : ZMod n}, IsSign e → IsSign e' → Disjoint (passSet L a e) (passSet L b e') :=
    fun he he' => (nearSet_disjoint_of_apart ha hb hab he he').mono
      (passSet_subset_nearSet _ _ _) (passSet_subset_nearSet _ _ _)
  have p : IsSign (1 : ZMod n) := Or.inl rfl
  have m : IsSign (-1 : ZMod n) := Or.inr rfl
  unfold passAll
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨key p p, key p m⟩, ⟨key m p, key m m⟩⟩

/-- **S10. A table.** `m` openings in range, with second numbers more than `2L` apart, pass for
exactly `m · 4L` values of `(Y - X) / k`. -/
theorem card_table {L : ℕ} (S : Finset (ZMod n)) (hS : ∀ a ∈ S, InRange L a)
    (hapart : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Apart L a b) :
    (S.biUnion (passAll L)).card = S.card * (4 * L) := by
  rw [card_biUnion (fun a ha b hb hab => passAll_disjoint_of_apart (hS a ha) (hS b hb)
    (hapart a ha b hb hab)), sum_congr rfl (fun a ha => card_passAll (hS a ha)), sum_const,
    smul_eq_mul]

end Gate
