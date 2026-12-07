/-
Search hints (`research/search-hints.md` on the branch `pqai-btc-tagfirst`): the high part of every
scalar, `s >> G`, is published so that the search needs no secret. Two lemmas of arithmetic, and the
one theorem of this project that counts the values of a hidden opening, for a party that has the
high parts.

* `apart_of_hints`, `hints_apart`, `inRange_of_hint`: **the setup rule from the high parts.** If the
  high parts, times `2^G`, are more than `2L + 2^G` apart, the scalars are more than `2L` apart
  (`Apart`); if the high part's range lies inside the range of the construction, so does the scalar
  (`InRange`). Anyone with the hints can check the setup.
* `fold`, `fold_step`, `lip_le`, `between_of_tight`, `hint_range`: **the search's test.** For a
  fixed digest difference `d` and a sign `e`, the folded value `min(t, N - t)` of `t = d + e s` moves
  by at most one when `s` moves by one. So if it lies in `[a, L]` at both ends of a hint's range and
  differs between the ends by the width of the range (no fold between them), it lies in `[a, L]` for
  every scalar of the range. This is the test `hint_sign` of `research/hints/hint_search.py`
  makes: `T` has exactly `D` bytes at both ends, with `(a, L) = predicate.bounds(D)`.
* `near_iff_fold`, `hint_exact`: the same in the model's terms, `Near` of `Length.lean`: no `Near L'`
  and `Near L` for every scalar of the range, with `L' = a - 1`, which is "exactly `D` bytes".
* `chance_hidden_hint_le`: `chance_hidden_le` of `Shown.lean` for a party that knows the hidden
  opening's cell and the high part of its offset: a guess is right with chance at most
  `q / 2^G`, where the secret draw over the cells and offsets gave `q / (cells * S)`.

What the model cannot state is in the README: how many values an opening has left for a party, and
what guessing one costs.
-/
import GateProof.Shown

namespace Gate

open Finset

/-! ### The setup rule from the high parts -/

section setup

variable {n : ℕ}

/-- The high parts, `2^G` apart and `2L` more, put the scalars more than `2L` apart. -/
theorem apart_of_hints (L G : ℕ) (a b : ℕ)
    (h : a / 2 ^ G * 2 ^ G + 2 ^ G + 2 * L ≤ b / 2 ^ G * 2 ^ G) : a + 2 * L < b := by
  have h1 := Nat.div_add_mod a (2 ^ G)
  have h2 := Nat.mod_lt a (Nat.two_pow_pos G)
  have h3 := Nat.div_mul_le_self b (2 ^ G)
  rw [Nat.mul_comm] at h1
  omega

/-- **The setup rule from the high parts.** Two scalars whose high parts are apart by `2L + 2^G`
after scaling are `Apart L`. -/
theorem hints_apart (L G : ℕ) (a b : ZMod n)
    (h : a.val / 2 ^ G * 2 ^ G + 2 ^ G + 2 * L ≤ b.val / 2 ^ G * 2 ^ G ∨
      b.val / 2 ^ G * 2 ^ G + 2 ^ G + 2 * L ≤ a.val / 2 ^ G * 2 ^ G) : Apart L a b := by
  rcases h with h | h
  · exact Or.inl (apart_of_hints L G _ _ h)
  · exact Or.inr (apart_of_hints L G _ _ h)

/-- The range of the construction from the high part: past `L`, and twice the top of the high
part's range, with `2L`, below `n`. -/
theorem inRange_of_hint (L G : ℕ) (s : ZMod n) (h1 : L < s.val / 2 ^ G * 2 ^ G)
    (h2 : 2 * (s.val / 2 ^ G * 2 ^ G + 2 ^ G) + 2 * L ≤ n) : InRange L s := by
  have e1 := Nat.div_add_mod s.val (2 ^ G)
  have e2 := Nat.mod_lt s.val (Nat.two_pow_pos G)
  rw [Nat.mul_comm] at e1
  unfold InRange
  omega

end setup

/-! ### The search's test over a hint's range -/

/-- The folded value of `x` modulo `N`: its distance to `0`, `min(x mod N, N - x mod N)`. -/
def fold (N x : ℤ) : ℤ := min (x % N) (N - x % N)

theorem fold_step (N : ℤ) (hN : 2 ≤ N) (x : ℤ) : |fold N (x + 1) - fold N x| ≤ 1 := by
  have hm0 : 0 ≤ x % N := Int.emod_nonneg _ (by omega)
  have hm1 : x % N < N := Int.emod_lt_of_pos _ (by omega)
  have hx1 : (x + 1) % N = (x % N + 1) % N := by
    rw [Int.add_emod, Int.emod_eq_of_lt (by norm_num : (0 : ℤ) ≤ 1) (by omega)]
  unfold fold
  rw [hx1]
  by_cases hc : x % N + 1 < N
  · rw [Int.emod_eq_of_lt (by omega) hc, abs_le]
    constructor <;> omega
  · have he : x % N + 1 = N := by omega
    rw [he, Int.emod_self, abs_le]
    constructor <;> omega

/-- A function that moves by at most one a step moves by at most `k` in `k` steps. -/
theorem lip_le (u : ℤ → ℤ) (hu : ∀ x, |u (x + 1) - u x| ≤ 1) (x : ℤ) :
    ∀ k : ℕ, |u (x + k) - u x| ≤ k
  | 0 => by simp
  | k + 1 => by
    have h1 := hu (x + k)
    have h2 := lip_le u hu x k
    have e : x + ((k + 1 : ℕ) : ℤ) = x + k + 1 := by push_cast; ring
    rw [e]
    calc |u (x + k + 1) - u x| = |(u (x + k + 1) - u (x + k)) + (u (x + k) - u x)| := by ring_nf
      _ ≤ |u (x + k + 1) - u (x + k)| + |u (x + k) - u x| := abs_add_le _ _
      _ ≤ 1 + k := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℤ) := by push_cast; ring

/-- **No fold between the ends.** If such a function differs between `lo` and `hi` by the width
`hi - lo`, it runs straight between them: every value in between lies between the two end values. -/
theorem between_of_tight (u : ℤ → ℤ) (hu : ∀ x, |u (x + 1) - u x| ≤ 1) (lo hi : ℤ)
    (ht : |u lo - u hi| = hi - lo) (s : ℤ) (h1 : lo ≤ s) (h2 : s ≤ hi) :
    min (u lo) (u hi) ≤ u s ∧ u s ≤ max (u lo) (u hi) := by
  have ha := lip_le u hu lo (s - lo).toNat
  have hb := lip_le u hu s (hi - s).toNat
  rw [Int.toNat_of_nonneg (by omega), show lo + (s - lo) = s by ring] at ha
  rw [Int.toNat_of_nonneg (by omega), show s + (hi - s) = hi by ring] at hb
  rw [abs_le] at ha hb
  rcases abs_cases (u lo - u hi) with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] at ht <;>
    constructor <;> omega

/-- **The search's test, for every scalar of a hint's range.** `t = d + e s` with `e = ±1`. If the
folded value lies in `[a, L]` at both ends of `[lo, hi]` and differs between them by `hi - lo`, it
lies in `[a, L]` for every `s` of the range. -/
theorem hint_range (N a L d e : ℤ) (hN : 2 ≤ N) (he : e = 1 ∨ e = -1) (lo hi : ℤ)
    (hlo : a ≤ fold N (d + e * lo) ∧ fold N (d + e * lo) ≤ L)
    (hhi : a ≤ fold N (d + e * hi) ∧ fold N (d + e * hi) ≤ L)
    (ht : |fold N (d + e * lo) - fold N (d + e * hi)| = hi - lo) (s : ℤ) (h1 : lo ≤ s)
    (h2 : s ≤ hi) : a ≤ fold N (d + e * s) ∧ fold N (d + e * s) ≤ L := by
  have hu : ∀ x, |fold N (d + e * (x + 1)) - fold N (d + e * x)| ≤ 1 := by
    intro x
    rcases he with rfl | rfl
    · have := fold_step N hN (d + 1 * x)
      rwa [show d + 1 * (x + 1) = d + 1 * x + 1 by ring]
    · have := fold_step N hN (d + -1 * (x + 1))
      rw [show d + -1 * (x + 1) + 1 = d + -1 * x by ring, abs_sub_comm] at this
      exact this
  obtain ⟨hm, hM⟩ := between_of_tight (fun x => fold N (d + e * x)) hu lo hi ht s h1 h2
  constructor
  · exact le_trans (le_min hlo.1 hhi.1) hm
  · exact le_trans hM (max_le hlo.2 hhi.2)

/-! ### The same in the model's terms -/

section model

variable {n : ℕ} [NeZero n]

theorem near_iff_fold (L : ℕ) (x : ℤ) : Near L ((x : ZMod n)) ↔ fold n x ≤ L := by
  have hv : (((x : ZMod n)).val : ℤ) = x % n := ZMod.val_intCast x
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hm0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hm1 : x % (n : ℤ) < n := Int.emod_lt_of_pos _ hn
  unfold Near fold
  constructor
  · rintro (h | h)
    · have : (((x : ZMod n)).val : ℤ) ≤ L := by exact_mod_cast h
      rw [hv] at this
      exact le_trans (min_le_left _ _) this
    · have hlt := ZMod.val_lt (x : ZMod n)
      have : (n : ℤ) - (((x : ZMod n)).val : ℤ) ≤ L := by
        have h' : ((n - (x : ZMod n).val : ℕ) : ℤ) ≤ L := by exact_mod_cast h
        rwa [Nat.cast_sub hlt.le] at h'
      rw [hv] at this
      exact le_trans (min_le_right _ _) this
  · intro h
    have hlt := ZMod.val_lt (x : ZMod n)
    rcases min_le_iff.mp h with h | h
    · left
      have : (((x : ZMod n)).val : ℤ) ≤ L := by rw [hv]; exact h
      exact_mod_cast this
    · right
      rw [← hv] at h
      omega

/-- **"`T` has exactly `D` bytes" for every scalar of a hint's range**, in the model's terms: with
`L'` the limit of `D - 1` bytes and `L` that of `D`, no `Near L'` and `Near L` at both ends and no
fold between them give no `Near L'` and `Near L` for every `s` of `[lo, hi]`. -/
theorem hint_exact (L' L : ℕ) (d e : ℤ) (hN : 2 ≤ n) (he : e = 1 ∨ e = -1) (lo hi : ℤ)
    (hlo : ¬ Near L' ((d + e * lo : ℤ) : ZMod n) ∧ Near L ((d + e * lo : ℤ) : ZMod n))
    (hhi : ¬ Near L' ((d + e * hi : ℤ) : ZMod n) ∧ Near L ((d + e * hi : ℤ) : ZMod n))
    (ht : |fold n (d + e * lo) - fold n (d + e * hi)| = hi - lo) (s : ℤ) (h1 : lo ≤ s)
    (h2 : s ≤ hi) :
    ¬ Near L' ((d + e * s : ℤ) : ZMod n) ∧ Near L ((d + e * s : ℤ) : ZMod n) := by
  rw [near_iff_fold, near_iff_fold] at hlo hhi ⊢
  push_neg at hlo hhi ⊢
  have := hint_range n (L' + 1) L d e (by exact_mod_cast hN) he lo hi
    ⟨by omega, hlo.2⟩ ⟨by omega, hhi.2⟩ ht s h1 h2
  exact ⟨by omega, this.2⟩

end model

/-! ### A guess at a hidden opening, with hints -/

/-- **`chance_hidden_le` for a party with the high parts.** The hint names the hidden opening's cell
and the high part of its offset; what is left is the low part, `S = 2^G` values. A set of guesses is
right with chance at most its size over `S`. The theorem is `chance_hidden_le` with one cell left:
it goes through, with `2^G` in the place of the cells left times the offsets. -/
theorem chance_hidden_hint_le (S c : ℕ) (guesses : Finset (ℕ × ℕ)) :
    chance (univ.filter (fun ω : {p // p ∈ ({c} : Finset ℕ) ×ˢ range S} => ω.val ∈ guesses)) ≤
      (guesses.card : ℚ) / S := by
  have := chance_hidden_le S {c} guesses
  simpa using this

end Gate
