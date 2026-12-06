import Introspection.PQSB.Der
import Introspection.PQSB.Layout
import Introspection.Malleable.CommitRevealChainRedraw

/-! The secrets of the PQSB builders (`legacy_four.Lock.generate`,
    `p2wsh.Lock.generate`).

    A scalar lies in a cell. With `L = predicate.bounds(max D)[1]` (`Lw` here),
    `lo = L + 1` and `hi = (q - 1)/2 - L`, a vector of `n` scalars cuts
    `[lo, hi]` into `n` cells of `width = (hi - lo + 1)/n`; the scalar in cell `c`
    is `lo + c·width + o` (`scalar`) for an offset `o` uniform below
    `width - 2L - 1` (`freeWidth`), which the builders check to be at least
    `2^200` before drawing. The cells of a vector are a secret permutation drawn
    once. The secret of a scalar entry is its opening `Σ = (r, s)` (`opening`),
    the secret of a list entry 32 uniform bytes.

    * PQSB-legacy: `S` scalar entries, the vectors one after the other, entry `j`
      in a vector of `n j` cells, then `K` list entries. `legacyF a i r` is the
      secret of entry `i` for the auxiliary choices `a` (the cells, kept abstract:
      `cell a j`) and the seed `r : LegacySeed`, which holds an offset for every
      scalar entry and 32 bytes; a candidate reads its own part. The secrets drawn
      once are `Redraw.oneShot aux (legacyF Lw n cell)`, the shape of
      `Redraw.advantage_redraw_le_paper`.
    * PQSB-segwit: `E` entries, one vector; the cells are a permutation `a`, and
      `segwitF a j o` is the secret of entry `j` with offset `o`. The secrets are
      `Redraw.oneShot aux (segwitF Lw)`.

    Facts: a secret equals a given value with probability at most `2^-200` given
    the auxiliary choices (`legacy_hguess`, `segwit_hguess`), so `GuessBound` holds
    with `2^-200` (`legacy_guessBound`, `segwit_guessBound`); no secret has 20 bytes
    (`legacy_length_ne`, `segwit_length_ne`), which gives `hdisj` (`legacy_hdisj`,
    `segwit_hdisj`); the segwit secrets are pairwise distinct, being in distinct
    cells (`segwit_injective`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- `ecc.N`: the order `q` of the group of secp256k1. -/
def curveOrder : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-! ## Cells -/

section cells
variable (Lw : ℕ)

/-- `lo = L + 1`, for the half-width `L` of the acceptance windows. -/
def lo : ℕ := Lw + 1

/-- `hi = (q - 1)/2 - L`. -/
def hi : ℕ := (curveOrder - 1) / 2 - Lw

/-- `width = (hi - lo + 1)/n`: the width of each of `n` cells. -/
def width (n : ℕ) : ℕ := (hi Lw - lo Lw + 1) / n

/-- `width - 2L - 1`: the free part of a cell, where the offset of its scalar lies. -/
def freeWidth (n : ℕ) : ℕ := width Lw n - 2 * Lw - 1

/-- The scalar with the offset `o` in cell `c` of `n`: `lo + c·width + o`. -/
def scalar (n c o : ℕ) : ℕ := lo Lw + c * width Lw n + o

theorem neZero_freeWidth {n : ℕ} (h : 2 ^ 200 ≤ freeWidth Lw n) : NeZero (freeWidth Lw n) :=
  ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by positivity) h)⟩

/-- A scalar lies below `hi < 2^256`. -/
theorem scalar_lt {n c o : ℕ} (hc : c < n) (ho : o < freeWidth Lw n) :
    scalar Lw n c o < 2 ^ 256 := by
  have h1 : (c + 1) * width Lw n ≤ n * width Lw n := Nat.mul_le_mul_right _ hc
  have h2 : n * width Lw n ≤ hi Lw - lo Lw + 1 := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have h3 : hi Lw ≤ (curveOrder - 1) / 2 := Nat.sub_le _ _
  have h4 : (curveOrder - 1) / 2 < 2 ^ 256 := by norm_num [curveOrder]
  rw [Nat.succ_mul] at h1
  unfold freeWidth at ho
  unfold scalar
  omega

/-- Scalars of distinct cells are distinct. -/
theorem scalar_cell_eq {n c c' o o' : ℕ} (ho : o < freeWidth Lw n) (ho' : o' < freeWidth Lw n)
    (h : scalar Lw n c o = scalar Lw n c' o') : c = c' := by
  have hw : o < width Lw n := lt_of_lt_of_le ho (by unfold freeWidth; omega)
  have hw' : o' < width Lw n := lt_of_lt_of_le ho' (by unfold freeWidth; omega)
  have h' : o + width Lw n * c = o' + width Lw n * c' := by
    unfold scalar at h; rw [Nat.mul_comm _ c, Nat.mul_comm _ c']; omega
  have hd := congrArg (· / width Lw n) h'
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < width Lw n), Nat.div_eq_of_lt hw,
    Nat.div_eq_of_lt hw', zero_add] at hd
  exact hd

/-- In a fixed cell, the opening determines the offset. -/
theorem opening_scalar_injective {n c : ℕ} (hc : c < n) :
    Function.Injective fun o : Fin (freeWidth Lw n) => opening (scalar Lw n c o) := by
  intro o o' h
  have := opening_injOn (scalar_lt Lw hc o.2) (scalar_lt Lw hc o'.2) h
  unfold scalar at this
  exact Fin.ext (by omega)

end cells

/-! ## Guessing a uniform seed -/

/-- An event of a uniform `r` whose outcomes, each paired with any `m : M`, inject
    into the seeds has probability at most `1/|M|`. -/
theorem prEvent_uniform_le {R M : Type} [SampleableType R] [Fintype R] [Fintype M]
    (p : R → Prop) (g : M × {r // p r} → R) (hg : Function.Injective g) :
    Pr{let r ← $ᵗ R}[p r] ≤ (Fintype.card M : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_subtype] at hc
  rcases Nat.eq_zero_or_pos (Fintype.card M) with h0 | h0
  · simp [h0]
  refine ENNReal.div_le_of_le_mul ?_
  have hM : (Fintype.card M : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0.ne'
  calc ((Finset.univ.filter p).card : ℝ≥0∞) =
        (Fintype.card M : ℝ≥0∞)⁻¹ * (Fintype.card M * (Finset.univ.filter p).card) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hM (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := by gcongr; exact_mod_cast hc

/-- A point of the support of a key drawn once is `i ↦ f a i (r i)`. -/
theorem mem_support_oneShot {A R B : Type} {E : ℕ} [SampleableType R] {aux : ProbComp A}
    {f : A → Fin E → R → B} {x : Fin E → B} (hx : x ∈ support (Redraw.oneShot aux f)) :
    ∃ (a : A) (r : Fin E → R), x = fun i => f a i (r i) := by
  simp only [Redraw.oneShot] at hx
  rw [mem_support_bind_iff] at hx
  obtain ⟨a, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx
  obtain ⟨r, _, hx⟩ := hx
  simp only [support_pure, Set.mem_singleton_iff] at hx
  exact ⟨a, r, hx⟩

/-! ## PQSB-legacy -/

section legacy
variable {A : Type} {S K : ℕ} (Lw : ℕ) (n : Fin S → ℕ)

/-- An offset for each scalar entry, in the free part of its cell. -/
abbrev Offsets := (j : Fin S) → Fin (freeWidth Lw (n j))

/-- The seed of a PQSB-legacy candidate: an offset for each scalar entry and 32
    bytes. A candidate reads the part of its own entry. -/
abbrev LegacySeed := Offsets Lw n × (Fin 32 → Byte)

/-- The PQSB-legacy secret of entry `i` with the cells `cell a` and the seed `r`:
    the opening of the scalar in its cell for a scalar entry, 32 bytes for a list
    entry. -/
def legacyF (cell : A → (j : Fin S) → Fin (n j)) (a : A) (i : Fin (S + K))
    (r : LegacySeed Lw n) : Bytes :=
  if h : (i : ℕ) < S then opening (scalar Lw (n ⟨i, h⟩) (cell a ⟨i, h⟩) (r.1 ⟨i, h⟩))
  else ⟨List.ofFn r.2, by simp⟩

/-- A scalar secret has at least 29 bytes, a list secret 32. -/
theorem length_legacyF (cell : A → (j : Fin S) → Fin (n j)) (a : A) (i : Fin (S + K))
    (r : LegacySeed Lw n) :
    if (i : ℕ) < S then 29 ≤ (legacyF Lw n cell a i r).val.length
    else (legacyF Lw n cell a i r).val.length = 32 := by
  unfold legacyF
  split_ifs
  · exact length_opening _
  · simp

/-- `hguess` with `c0 = 2^-200`. -/
theorem legacy_hguess [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (cell : A → (j : Fin S) → Fin (n j)) :
    ∀ a i v, Pr{let r ← $ᵗ (LegacySeed Lw n)}[legacyF (K := K) Lw n cell a i r = v] ≤
      (2 ^ 200 : ℝ≥0∞)⁻¹ := by
  intro a i v
  by_cases h : (i : ℕ) < S
  · refine (prEvent_uniform_le (R := LegacySeed Lw n) (M := Fin (freeWidth Lw (n ⟨i, h⟩))) _
      (fun p => ((Function.update p.2.1.1 ⟨i, h⟩ p.1 : Offsets Lw n), p.2.1.2)) ?_).trans ?_
    · rintro ⟨o, r, hr⟩ ⟨o', r', hr'⟩ heq
      have h1 : Function.update r.1 ⟨i, h⟩ o = Function.update r'.1 ⟨i, h⟩ o' := by
        have := congrArg Prod.fst heq; exact this
      have h2 : r.2 = r'.2 := by have := congrArg Prod.snd heq; exact this
      have hj : r.1 ⟨i, h⟩ = r'.1 ⟨i, h⟩ := by
        simp only [legacyF, h, ↓reduceDIte] at hr hr'
        exact opening_scalar_injective Lw (cell a ⟨i, h⟩).2 (hr.trans hr'.symm)
      obtain rfl : o = o' := by simpa using congrFun h1 ⟨i, h⟩
      have hr1 : r.1 = r'.1 := funext fun k => by
        by_cases hk : k = ⟨i, h⟩
        · subst hk; exact hj
        · simpa [hk] using congrFun h1 k
      obtain rfl : r = r' := Prod.ext hr1 h2
      rfl
    · rw [Fintype.card_fin]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hm ⟨i, h⟩)
  · refine (prEvent_uniform_le (R := LegacySeed Lw n) (M := Fin 32 → Byte) _
      (fun p => (p.2.1.1, p.1)) ?_).trans ?_
    · rintro ⟨w, r, hr⟩ ⟨w', r', hr'⟩ heq
      have h1 : r.1 = r'.1 := by have := congrArg Prod.fst heq; exact this
      obtain rfl : w = w' := by have := congrArg Prod.snd heq; exact this
      have hr2 : r.2 = r'.2 := by
        simp only [legacyF, h, ↓reduceDIte] at hr hr'
        exact List.ofFn_injective (congrArg Subtype.val (hr.trans hr'.symm))
      obtain rfl : r = r' := Prod.ext h1 hr2
      rfl
    · rw [show Fintype.card (Fin 32 → Byte) = 2 ^ 256 from card_answer]
      exact ENNReal.inv_le_inv.mpr
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- `GuessBound` with `2^-200` for the PQSB-legacy secrets drawn once. -/
theorem legacy_guessBound [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j)) :
    CommitReveal.GuessBound (Redraw.oneShot aux (legacyF (K := K) Lw n cell))
      (2 ^ 200 : ℝ≥0∞)⁻¹ :=
  Redraw.guessBound_oneShot aux _ _ (legacy_hguess Lw n hm cell)

/-- No PQSB-legacy secret has 20 bytes. -/
theorem legacy_length_ne [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j)) :
    ∀ x ∈ support (Redraw.oneShot aux (legacyF (K := K) Lw n cell)), ∀ e,
      (x e).val.length ≠ 20 := by
  intro x hx e
  obtain ⟨a, r, rfl⟩ := mem_support_oneShot hx
  have := length_legacyF Lw n cell a e (r e)
  show (legacyF Lw n cell a e (r e)).val.length ≠ 20
  split_ifs at this <;> omega

/-- `hdisj` for PQSB-legacy. -/
theorem legacy_hdisj [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j)) :
    (∀ e e' j y y', j + 1 < legacyLen S K e' →
        dec (legacyTag S K) e (legacyLen S K e - 1) y ≠ dec (legacyTag S K) e' j y') ∧
      ∀ x ∈ support (Redraw.oneShot aux (legacyF (K := K) Lw n cell)), ∀ e e' y,
        dec (legacyTag S K) e (legacyLen S K e - 1) y ≠ x e' :=
  hdisj_of (legacy_shaped S K) _ (legacy_length_ne Lw n aux cell)

end legacy

/-! ## PQSB-segwit -/

section segwit
variable {E : ℕ} (Lw : ℕ)

/-- The PQSB-segwit secret of entry `j` with the cell order `a` and the offset `o`. -/
def segwitF (a : Equiv.Perm (Fin E)) (j : Fin E) (o : Fin (freeWidth Lw E)) : Bytes :=
  opening (scalar Lw E (a j) o)

/-- `hguess` with `c0 = 2^-200`. -/
theorem segwit_hguess [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E) :
    ∀ a j v, Pr{let o ← $ᵗ (Fin (freeWidth Lw E))}[segwitF Lw a j o = v] ≤
      (2 ^ 200 : ℝ≥0∞)⁻¹ := by
  intro a j v
  refine (prEvent_uniform_le (M := Fin (freeWidth Lw E)) _ (fun p => p.1) ?_).trans ?_
  · rintro ⟨o, r, hr⟩ ⟨o', r', hr'⟩ heq
    obtain rfl : o = o' := heq
    obtain rfl : r = r' := opening_scalar_injective Lw (a j).2 (hr.trans hr'.symm)
    rfl
  · rw [Fintype.card_fin]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hm)

/-- `GuessBound` with `2^-200` for the PQSB-segwit secrets. -/
theorem segwit_guessBound [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) :
    CommitReveal.GuessBound (Redraw.oneShot aux (segwitF Lw)) (2 ^ 200 : ℝ≥0∞)⁻¹ :=
  Redraw.guessBound_oneShot aux _ _ (segwit_hguess Lw hm)

/-- The PQSB-segwit secrets are pairwise distinct: their scalars lie in distinct cells. -/
theorem segwit_injective [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) :
    ∀ x ∈ support (Redraw.oneShot aux (segwitF Lw)), Function.Injective x := by
  intro x hx j j' h
  obtain ⟨a, r, rfl⟩ := mem_support_oneShot hx
  have := opening_injOn (scalar_lt Lw (a j).2 (r j).2) (scalar_lt Lw (a j').2 (r j').2) h
  exact a.injective (Fin.ext (scalar_cell_eq Lw (r j).2 (r j').2 this))

/-- No PQSB-segwit secret has 20 bytes. -/
theorem segwit_length_ne [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) :
    ∀ x ∈ support (Redraw.oneShot aux (segwitF Lw)), ∀ e, (x e).val.length ≠ 20 := by
  intro x hx e
  obtain ⟨a, r, rfl⟩ := mem_support_oneShot hx
  have := length_opening (scalar Lw E (a e) (r e))
  simp only [segwitF]
  omega

/-- `hdisj` for PQSB-segwit. -/
theorem segwit_hdisj [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) :
    (∀ (e e' : Fin E) j y y', j + 1 < segwitLen e' →
        dec segwitTag e (segwitLen e - 1) y ≠ dec segwitTag e' j y') ∧
      ∀ x ∈ support (Redraw.oneShot aux (segwitF Lw)), ∀ (e e' : Fin E) y,
        dec segwitTag e (segwitLen e - 1) y ≠ x e' :=
  hdisj_of segwit_shaped _ (segwit_length_ne Lw aux)

end segwit

end Introspection.PQSB
