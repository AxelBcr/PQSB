/-
The opening and the keys it fits (S2), the two checks of `T` as equations (S3), and the preparing
party's own spend (S4).
-/
import GateProof.Basic

namespace Gate

variable {n : ℕ} [Fact n.Prime]

/-- **S2. The opening fits two keys per digest.** `H = (r0, s0)` verifies for the digest `z`
exactly under the keys with scalar `(σ s0 k - z) / r0`, `σ = ±1`. -/
theorem opening_verify_iff {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hpair : OnlyPair fn r0 k) (Q z : ZMod n) :
    Verify fn Q z r0 s0 ↔ ∃ σ, IsSign σ ∧ Q = keyScalar σ s0 k z r0 := by
  rw [verify_iff_recover]
  constructor
  · rintro ⟨-, -, N, hN, hf, rfl⟩
    rcases (hpair N hN).mp hf with rfl | rfl
    · exact ⟨1, Or.inl rfl, by unfold keyScalar; ring⟩
    · exact ⟨-1, Or.inr rfl, by unfold keyScalar; ring⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨hr0, hs0, σ * k, mul_ne_zero hσ.ne_zero hk, ?_, by unfold keyScalar; ring⟩
    refine (hpair _ (mul_ne_zero hσ.ne_zero hk)).mpr ?_
    rcases hσ with rfl | rfl <;> simp

/-- S2 with the two keys written out. -/
theorem opening_verify_iff' {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hpair : OnlyPair fn r0 k) (Q z : ZMod n) :
    Verify fn Q z r0 s0 ↔ Q = (s0 * k - z) / r0 ∨ Q = (-(s0 * k) - z) / r0 := by
  rw [opening_verify_iff hk hr0 hs0 hpair]
  constructor
  · rintro ⟨σ, rfl | rfl, rfl⟩
    · left; unfold keyScalar; ring
    · right; unfold keyScalar; ring
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by unfold keyScalar; ring⟩
    · exact ⟨-1, Or.inr rfl, by unfold keyScalar; ring⟩

/-- The nonce point of the check of `T = (r, s)` under the key `B` with sign `ρ`, for the digest
`X`: the scalar `ν1 = (X + u (ρ s0 k - Y)) / s` with `u = r / r0`. By symmetry it is also `ν2`:
exchange `X` with `Y` and `ρ` with `σ`. -/
theorem noncePoint_key (ρ s0 k r0 X Y r s : ZMod n) :
    noncePoint (keyScalar ρ s0 k Y r0) X r s = (X + r / r0 * (ρ * s0 * k - Y)) / s := by
  unfold noncePoint keyScalar
  ring

/-- **S3. The two checks of `T` as equations.** With keys `A`, `B` of signs `σ`, `ρ`, the check of
`T = (r, s)` under `B` for `X` holds exactly when the point with scalar `ν1` has first number `r`,
and the check under `A` for `Y` exactly when the point with scalar `ν2` has. -/
theorem checks_T_iff (fn : ZMod n → ZMod n) (σ ρ s0 k r0 X Y r s : ZMod n) :
    (Verify fn (keyScalar ρ s0 k Y r0) X r s ↔
        r ≠ 0 ∧ s ≠ 0 ∧ (X + r / r0 * (ρ * s0 * k - Y)) / s ≠ 0 ∧
          fn ((X + r / r0 * (ρ * s0 * k - Y)) / s) = r) ∧
    (Verify fn (keyScalar σ s0 k X r0) Y r s ↔
        r ≠ 0 ∧ s ≠ 0 ∧ (Y + r / r0 * (σ * s0 * k - X)) / s ≠ 0 ∧
          fn ((Y + r / r0 * (σ * s0 * k - X)) / s) = r) := by
  unfold Verify
  rw [noncePoint_key, noncePoint_key]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The second number of the preparing party's `T`: `t = e s0 + (Y - X) / k`. -/
def tScalar (e s0 k X Y : ZMod n) : ZMod n := e * s0 + (Y - X) / k

/-- **S4. Completeness.** For every pair of digests with `t ≠ 0`, the keys `a`, `b` and the
signature `(r0, t)` of the construction pass all four checks, and so does `(r0, -t)`.

Uses only: `fn R0 = r0`, a point and its negative have the same first number, and `k`, `r0`, `s0`,
`t` are not zero. -/
theorem owner_passes {fn : ZMod n → ZMod n} {k r0 s0 e : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0) (hneg : ∀ N, fn (-N) = fn N)
    (he : IsSign e) (X Y : ZMod n) (ht : tScalar e s0 k X Y ≠ 0) :
    Passes fn r0 s0 X Y (keyScalar e s0 k X r0) (keyScalar (-e) s0 k Y r0) r0 (tScalar e s0 k X Y) ∧
    Passes fn r0 s0 X Y (keyScalar e s0 k X r0) (keyScalar (-e) s0 k Y r0) r0
      (-tScalar e s0 k X Y) := by
  have hfk' : fn (-k) = r0 := by rw [hneg, hfk]
  have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
  have hfe : ∀ N, N = k ∨ N = -k → N ≠ 0 ∧ fn N = r0 := by
    rintro N (rfl | rfl)
    · exact ⟨hk, hfk⟩
    · exact ⟨hnk, hfk'⟩
  have hek : e * k = k ∨ e * k = -k := by rcases he with rfl | rfl <;> simp
  have hek' : -e * k = k ∨ -e * k = -k := by rcases he with rfl | rfl <;> simp
  -- the nonce points of the two checks of `H`
  have c1 : noncePoint (keyScalar e s0 k X r0) X r0 s0 = e * k := by
    unfold noncePoint keyScalar; field_simp; ring
  have c3 : noncePoint (keyScalar (-e) s0 k Y r0) Y r0 s0 = -e * k := by
    unfold noncePoint keyScalar; field_simp; ring
  have v1 : Verify fn (keyScalar e s0 k X r0) X r0 s0 :=
    ⟨hr0, hs0, by rw [c1]; exact (hfe _ hek).1, by rw [c1]; exact (hfe _ hek).2⟩
  have v3 : Verify fn (keyScalar (-e) s0 k Y r0) Y r0 s0 :=
    ⟨hr0, hs0, by rw [c3]; exact (hfe _ hek').1, by rw [c3]; exact (hfe _ hek').2⟩
  -- the nonce points of the two checks of `T`
  have key : tScalar e s0 k X Y * k = e * s0 * k + (Y - X) := by
    unfold tScalar; field_simp
  have c2 : noncePoint (keyScalar (-e) s0 k Y r0) X r0 (tScalar e s0 k X Y) = -k := by
    rw [noncePoint_key, div_self hr0, div_eq_iff ht]
    linear_combination key
  have c4 : noncePoint (keyScalar e s0 k X r0) Y r0 (tScalar e s0 k X Y) = k := by
    rw [noncePoint_key, div_self hr0, div_eq_iff ht]
    linear_combination -key
  have c2' : noncePoint (keyScalar (-e) s0 k Y r0) X r0 (-tScalar e s0 k X Y) = k := by
    have : noncePoint (keyScalar (-e) s0 k Y r0) X r0 (-tScalar e s0 k X Y)
        = -noncePoint (keyScalar (-e) s0 k Y r0) X r0 (tScalar e s0 k X Y) := by
      unfold noncePoint; ring
    rw [this, c2, neg_neg]
  have c4' : noncePoint (keyScalar e s0 k X r0) Y r0 (-tScalar e s0 k X Y) = -k := by
    have : noncePoint (keyScalar e s0 k X r0) Y r0 (-tScalar e s0 k X Y)
        = -noncePoint (keyScalar e s0 k X r0) Y r0 (tScalar e s0 k X Y) := by
      unfold noncePoint; ring
    rw [this, c4]
  have hnt : -tScalar e s0 k X Y ≠ 0 := neg_ne_zero.mpr ht
  exact ⟨⟨v1, ⟨hr0, ht, by rw [c2]; exact hnk, by rw [c2]; exact hfk'⟩, v3,
            ⟨hr0, ht, by rw [c4]; exact hk, by rw [c4]; exact hfk⟩⟩,
         ⟨v1, ⟨hr0, hnt, by rw [c2']; exact hk, by rw [c2']; exact hfk⟩, v3,
            ⟨hr0, hnt, by rw [c4']; exact hnk, by rw [c4']; exact hfk'⟩⟩⟩

end Gate
