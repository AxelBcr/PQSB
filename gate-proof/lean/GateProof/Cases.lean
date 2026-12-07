/-
Which signatures `T` pass, by first number: the same as the opening's (S5), any other (S6), the
opposite one (S7). And a `T` of another type (S8).
-/
import GateProof.Opening

namespace Gate

variable {n : ℕ} [Fact n.Prime]

/-- `s` times the nonce point of a check of `T` under a key that the opening fits. -/
theorem mul_noncePoint_key (ρ s0 k r0 X Y r : ZMod n) {s : ZMod n} (hs : s ≠ 0) :
    s * noncePoint (keyScalar ρ s0 k Y r0) X r s = X + r / r0 * (ρ * s0 * k - Y) := by
  rw [noncePoint_key]
  field_simp

/-- **S5. The same first number.** If `T = (r0, s)` passes both of its checks, under keys of signs
`σ` and `ρ`, then either `σ = -ρ` and `s` is `ρ s0 - (Y - X) / k` or its negative, which is the
`T` of the construction, or `σ = ρ`, `X = Y`, and `s` is `s0` or its negative. -/
theorem same_first_number {fn : ZMod n → ZMod n} {k r0 s0 σ ρ X Y s : ZMod n}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hσ : IsSign σ) (hρ : IsSign ρ)
    (hB : Verify fn (keyScalar ρ s0 k Y r0) X r0 s)
    (hA : Verify fn (keyScalar σ s0 k X r0) Y r0 s) :
    (σ = -ρ ∧ (s = ρ * s0 - (Y - X) / k ∨ s = -(ρ * s0 - (Y - X) / k))) ∨
    (σ = ρ ∧ X = Y ∧ (s = s0 ∨ s = -s0)) := by
  obtain ⟨-, hs, hN1, hf1⟩ := hB
  obtain ⟨-, -, hN2, hf2⟩ := hA
  have e1 := (hpair _ hN1).mp hf1
  have e2 := (hpair _ hN2).mp hf2
  have m1 := mul_noncePoint_key ρ s0 k r0 X Y r0 hs
  have m2 := mul_noncePoint_key σ s0 k r0 Y X r0 hs
  rw [div_self hr0, one_mul] at m1 m2
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1] at m1 <;> rw [e2] at m2 <;>
    rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> grind

/-- S5 for the gate: if a `T` with first number `r0` passes all four checks under any keys, then
either the keys and `T` are those of the construction for a sign `e`, or `X = Y` and `T` is the
opening or its negative. -/
theorem passes_same_first_number {fn : ZMod n → ZMod n} {k r0 s0 X Y A B s : ZMod n}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (h : Passes fn r0 s0 X Y A B r0 s) :
    (∃ e, IsSign e ∧ A = keyScalar e s0 k X r0 ∧ B = keyScalar (-e) s0 k Y r0 ∧
        (s = tScalar e s0 k X Y ∨ s = -tScalar e s0 k X Y)) ∨
    (X = Y ∧ (s = s0 ∨ s = -s0)) := by
  obtain ⟨h1, hB, h3, hA⟩ := h
  obtain ⟨σ, hσ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair A X).mp h1
  obtain ⟨ρ, hρ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair B Y).mp h3
  rcases same_first_number h2 hk hr0 hs0 hpair hσ hρ hB hA with ⟨rfl, hs⟩ | ⟨-, hXY, hs⟩
  · left
    refine ⟨-ρ, hρ.neg, rfl, by rw [neg_neg], ?_⟩
    unfold tScalar
    rcases hs with rfl | rfl
    · right; ring
    · left; ring
  · exact Or.inr ⟨hXY, hs⟩

/-- **S6. Any other first number: one pair of digests.** Fix `r` other than `r0` and `-r0`, and fix
`s`, the signs and the two nonce points. Exactly one pair `(X, Y)` gives the two checks of `T`
those nonce points. The two equations are linear in `(X, Y)` with determinant `1 - (r / r0)^2`.

Uses only `r0 ≠ 0`, `s ≠ 0` and the condition on `r`. The signs, `k` and `s0` are free. -/
theorem other_first_number_unique {r0 r s : ZMod n} (hr0 : r0 ≠ 0) (hs : s ≠ 0)
    (hr : r ≠ r0) (hr' : r ≠ -r0) (σ ρ s0 k N1 N2 : ZMod n) :
    ∃! p : ZMod n × ZMod n,
      noncePoint (keyScalar ρ s0 k p.2 r0) p.1 r s = N1 ∧
      noncePoint (keyScalar σ s0 k p.1 r0) p.2 r s = N2 := by
  have hu1 : r / r0 ≠ 1 := fun h => hr (by rw [div_eq_iff hr0] at h; simpa using h)
  have hu2 : r / r0 ≠ -1 := fun h => hr' (by rw [div_eq_iff hr0] at h; simpa using h)
  have hD : 1 - (r / r0) ^ 2 ≠ 0 := by
    intro h
    have h' : (1 - r / r0) * (1 + r / r0) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h' | h'
    · exact hu1 (by linear_combination -h')
    · exact hu2 (by linear_combination h')
  set u := r / r0 with hu
  set c1 := s * N1 - u * (ρ * s0 * k) with hc1
  set c2 := s * N2 - u * (σ * s0 * k) with hc2
  -- the equations, cleared of the division by `s`
  have key : ∀ X Y : ZMod n,
      (noncePoint (keyScalar ρ s0 k Y r0) X r s = N1 ∧
        noncePoint (keyScalar σ s0 k X r0) Y r s = N2) ↔ (X - u * Y = c1 ∧ Y - u * X = c2) := by
    intro X Y
    rw [noncePoint_key, noncePoint_key, div_eq_iff hs, div_eq_iff hs]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [hc1]; linear_combination h1, by rw [hc2]; linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [hc1] at h1; linear_combination h1, by rw [hc2] at h2; linear_combination h2⟩
  refine ⟨((c1 + u * c2) / (1 - u ^ 2), (c2 + u * c1) / (1 - u ^ 2)), ?_, ?_⟩
  · refine (key _ _).mpr ⟨?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨X, Y⟩ h
    obtain ⟨h1, h2⟩ := (key X Y).mp h
    refine Prod.ext ?_ ?_
    · rw [eq_div_iff hD]; linear_combination h1 + u * h2
    · rw [eq_div_iff hD]; linear_combination h2 + u * h1

/-- **S7. The opposite first number.** For `T = (-r0, s)` the two checks fix only `X + Y`: each
names one value for it. When the nonce points are equal, the keys have the same sign. When they
are opposite, the keys have opposite signs and `X + Y = 0`.

Needs no hypothesis on how many points have the first number `-r0`: the first two conclusions hold
for any two nonce points. -/
theorem opposite_first_number {k r0 s0 σ ρ X Y s : ZMod n}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hs : s ≠ 0)
    (hσ : IsSign σ) (hρ : IsSign ρ) (N1 N2 : ZMod n)
    (hN1 : noncePoint (keyScalar ρ s0 k Y r0) X (-r0) s = N1)
    (hN2 : noncePoint (keyScalar σ s0 k X r0) Y (-r0) s = N2) :
    X + Y = s * N1 + ρ * s0 * k ∧ X + Y = s * N2 + σ * s0 * k ∧
    (N1 = N2 → σ = ρ) ∧ (N1 = -N2 → N1 ≠ 0 → σ = -ρ ∧ X + Y = 0) := by
  have m1 := mul_noncePoint_key ρ s0 k r0 X Y (-r0) hs
  have m2 := mul_noncePoint_key σ s0 k r0 Y X (-r0) hs
  rw [neg_div, div_self hr0, hN1] at m1
  rw [neg_div, div_self hr0, hN2] at m2
  have a1 : X + Y = s * N1 + ρ * s0 * k := by linear_combination -m1
  have a2 : X + Y = s * N2 + σ * s0 * k := by linear_combination -m2
  refine ⟨a1, a2, ?_, ?_⟩
  · rintro rfl
    rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> grind
  · rintro rfl hN
    rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> grind

/-- **S8. A signature of another type.** Its checks use other digests. For a fixed key and fixed
`r`, `s` and nonce point, the digest has exactly one value, `s N - r Q`. -/
theorem other_type_unique {s : ZMod n} (hs : s ≠ 0) (Q r N : ZMod n) :
    ∃! z : ZMod n, noncePoint Q z r s = N := by
  refine ⟨s * N - r * Q, ?_, ?_⟩
  · unfold noncePoint; field_simp; ring
  · intro z hz
    rw [← hz]
    unfold noncePoint; field_simp; ring

/-- S8 for the two checks: one pair `(X', Y')`. -/
theorem other_type_unique_pair {s : ZMod n} (hs : s ≠ 0) (A B r N1 N2 : ZMod n) :
    ∃! p : ZMod n × ZMod n, noncePoint B p.1 r s = N1 ∧ noncePoint A p.2 r s = N2 := by
  obtain ⟨x, hx, hx'⟩ := other_type_unique hs B r N1
  obtain ⟨y, hy, hy'⟩ := other_type_unique hs A r N2
  exact ⟨(x, y), ⟨hx, hy⟩, fun p hp => Prod.ext (hx' _ hp.1) (hy' _ hp.2)⟩

/-! ### Two remarks on the keys -/

/-- A key that the opening fits is the identity for one digest only. The model lets the identity
be a key and Bitcoin does not, so on Bitcoin the spend of S4 also needs `X ≠ e s0 k` and
`Y ≠ -e s0 k`. -/
theorem keyScalar_eq_zero_iff {r0 : ZMod n} (hr0 : r0 ≠ 0) (σ s0 k z : ZMod n) :
    keyScalar σ s0 k z r0 = 0 ↔ z = σ * s0 * k := by
  unfold keyScalar
  rw [div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exact absurd h hr0
  · intro h; exact Or.inl h.symm

/-- The keys of the construction, exchanged, do not fit the opening, except for `X = Y` and for
one more value of `Y - X`. This is the refused spend of the node runs with the keys exchanged. -/
theorem exchanged_keys {fn : ZMod n → ZMod n} {k r0 s0 e X Y : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hpair : OnlyPair fn r0 k) (he : IsSign e)
    (h : Verify fn (keyScalar (-e) s0 k Y r0) X r0 s0) : X = Y ∨ Y - X = -(2 * e * s0 * k) := by
  obtain ⟨σ, hσ, hkey⟩ := (opening_verify_iff hk hr0 hs0 hpair _ X).mp h
  unfold keyScalar at hkey
  rw [div_left_inj' hr0] at hkey
  rcases he with rfl | rfl <;> rcases hσ with rfl | rfl
  · right; linear_combination -hkey
  · left; linear_combination hkey
  · left; linear_combination hkey
  · right; linear_combination -hkey

end Gate
