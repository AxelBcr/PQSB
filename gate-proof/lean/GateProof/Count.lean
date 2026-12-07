/-
The count (S11): for how many pairs of digests some signature within the length limit passes a
gate.

`W` is the set of signatures `(r, s)` within the limit. The theorems take it as a parameter, with
one hypothesis: a signature with first number `r0` is in it exactly when its second number is at
most `L`. `shortSigs` at the end is the set that the byte limit of the script gives.
-/
import GateProof.Length

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]

/-! ### Definitions -/

/-- The points other than the identity with first number `r`. -/
noncomputable def points (fn : ZMod n → ZMod n) (r : ZMod n) : Finset (ZMod n) :=
  univ.filter (fun N => N ≠ 0 ∧ fn N = r)

/-- `λ(r)`: how many points have first number `r`. -/
noncomputable def lam (fn : ZMod n → ZMod n) (r : ZMod n) : ℕ := (points fn r).card

/-- The two signs. -/
def signs : Finset (ZMod n) := {1, -1}

/-- Some signature `T` in `W`, of the type of `H`, passes the gate for the digests `X`, `Y`, with
some pair of keys. -/
def GatePass (fn : ZMod n → ZMod n) (r0 s0 : ZMod n) (W : Finset (ZMod n × ZMod n))
    (X Y : ZMod n) : Prop :=
  ∃ A B r s, (r, s) ∈ W ∧ Passes fn r0 s0 X Y A B r s

/-- Some signature `T` in `W`, of another type with digests `X'`, `Y'`, passes the gate. -/
def GatePassOther (fn : ZMod n → ZMod n) (r0 s0 : ZMod n) (W : Finset (ZMod n × ZMod n))
    (X Y X' Y' : ZMod n) : Prop :=
  ∃ A B r s, (r, s) ∈ W ∧ Checks fn r0 s0 X Y X' Y' A B r s

/-- The pairs of digests for which the `T` of the construction is a signature within the limit,
for one of the two signs. -/
noncomputable def intendedPairs (L : ℕ) (k s0 : ZMod n) : Finset (ZMod n × ZMod n) :=
  univ.filter (fun p => (p.2 - p.1) / k ∈ passAll L s0)

/-- The pairs of digests that give the two checks of `T = (r, s)` the nonce points `N1`, `N2`,
under keys of signs `σ`, `ρ`. -/
noncomputable def solSet (r0 s0 k σ ρ r s N1 N2 : ZMod n) : Finset (ZMod n × ZMod n) :=
  univ.filter (fun p => noncePoint (keyScalar ρ s0 k p.2 r0) p.1 r s = N1 ∧
    noncePoint (keyScalar σ s0 k p.1 r0) p.2 r s = N2)

/-- For how many pairs of digests one choice of `T`, signs and nonce points can pass: `n` when the
first number is `-r0`, one otherwise. -/
def wt (r0 r : ZMod n) : ℕ := if r = -r0 then n else 1

/-- The pairs of digests for which a signature in `W` with a first number other than `r0` passes,
for some signs and nonce points. -/
noncomputable def otherPairs (fn : ZMod n → ZMod n) (r0 s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) : Finset (ZMod n × ZMod n) :=
  (W.filter (fun w => w.1 ≠ r0 ∧ w.2 ≠ 0)).biUnion fun w =>
    signs.biUnion fun σ => signs.biUnion fun ρ =>
      (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
        solSet r0 s0 k σ ρ w.1 w.2 N1 N2

/-- The digests `((X, Y), (X', Y'))` for which a signature in `W` of another type passes, for some
signs and nonce points. -/
noncomputable def otherTypeTuples (fn : ZMod n → ZMod n) (r0 s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) : Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)) :=
  univ.biUnion fun xy : ZMod n × ZMod n =>
    (W.filter (fun w => w.2 ≠ 0)).biUnion fun w =>
      signs.biUnion fun σ => signs.biUnion fun ρ =>
        (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
          {(xy, (w.2 * N1 - w.1 * keyScalar ρ s0 k xy.2 r0,
                 w.2 * N2 - w.1 * keyScalar σ s0 k xy.1 r0))}

theorem mem_points {fn : ZMod n → ZMod n} {r N : ZMod n} :
    N ∈ points fn r ↔ N ≠ 0 ∧ fn N = r := by
  simp [points]

theorem mem_signs {σ : ZMod n} : σ ∈ signs ↔ IsSign σ := by
  simp [signs, IsSign]

theorem card_signs_le : (signs : Finset (ZMod n)).card ≤ 2 := card_le_two

/-! ### The intended signature -/

/-- The `T` of the construction passes for every pair in `intendedPairs`. -/
theorem gatePass_of_intended {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0) (hneg : ∀ N, fn (-N) = fn N)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) {p : ZMod n × ZMod n}
    (hp : p ∈ intendedPairs L k s0) : GatePass fn r0 s0 W p.1 p.2 := by
  simp only [intendedPairs, mem_filter, mem_univ, true_and, mem_passAll] at hp
  obtain ⟨e, he, ht, hnear⟩ := hp
  have own := owner_passes hk hr0 hs0 hfk hneg he p.1 p.2 ht
  rcases hnear with h | h
  · exact ⟨_, _, r0, _, (hW _ ht).mpr h, own.1⟩
  · refine ⟨_, _, r0, _, (hW _ (neg_ne_zero.mpr ht)).mpr ?_, own.2⟩
    change (-tScalar e s0 k p.1 p.2).val ≤ L
    rw [ZMod.neg_val, if_neg (show tScalar e s0 k p.1 p.2 ≠ 0 from ht)]
    exact h

/-- **The intended pairs are `n · 4L`.** -/
theorem card_intendedPairs {k s0 : ZMod n} {L : ℕ} (hk : k ≠ 0) (hs0 : InRange L s0) :
    (intendedPairs L k s0).card = n * (4 * L) := by
  have h : intendedPairs L k s0
      = ((univ : Finset (ZMod n)) ×ˢ passAll L s0).image (fun q => (q.1, q.1 + k * q.2)) := by
    ext p
    simp only [intendedPairs, mem_filter, mem_univ, true_and, mem_image, mem_product]
    constructor
    · intro hp
      refine ⟨(p.1, (p.2 - p.1) / k), hp, Prod.ext rfl ?_⟩
      simp only
      field_simp
      ring
    · rintro ⟨q, hq, rfl⟩
      have : (q.1 + k * q.2 - q.1) / k = q.2 := by field_simp; ring
      show (q.1 + k * q.2 - q.1) / k ∈ passAll L s0
      rw [this]
      exact hq
  rw [h, card_image_of_injective, card_product, card_univ, ZMod.card, card_passAll hs0]
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have : d = d' := mul_left_cancel₀ hk (add_left_cancel h2)
  rw [this]

/-- A signature within the limit with first number `r0` passes only for the intended pairs. -/
theorem intended_of_passes_r0 {fn : ZMod n → ZMod n} {k r0 s0 X Y A B s : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) (hmem : (r0, s) ∈ W)
    (h : Passes fn r0 s0 X Y A B r0 s) : (X, Y) ∈ intendedPairs L k s0 := by
  have hs : s ≠ 0 := h.2.1.2.1
  have hsL : s.val ≤ L := (hW s hs).mp hmem
  simp only [intendedPairs, mem_filter, mem_univ, true_and, mem_passAll]
  rcases passes_same_first_number h2 hk hr0 hs0 hpair h with ⟨e, he, -, -, hst⟩ | ⟨-, hst⟩
  · refine ⟨e, he, ?_⟩
    change Fits L (tScalar e s0 k X Y)
    rcases hst with rfl | hst
    · exact ⟨hs, Or.inl hsL⟩
    · have ht : tScalar e s0 k X Y ≠ 0 := by
        intro h0; rw [h0, neg_zero] at hst; exact hs hst
      refine ⟨ht, Or.inr ?_⟩
      rw [hst, ZMod.neg_val, if_neg ht] at hsL
      exact hsL
  · exfalso
    unfold InRange at hrange
    rcases hst with rfl | rfl
    · omega
    · rw [ZMod.neg_val, if_neg hs0] at hsL
      omega

/-! ### Other signatures of the type of `H` -/

/-- One choice of `T`, signs and nonce points passes for at most one pair of digests, or for at
most `n` pairs when the first number is `-r0`. -/
theorem card_solSet_le {r0 r s : ZMod n} (hr0 : r0 ≠ 0) (hs : s ≠ 0) (hr : r ≠ r0)
    (σ ρ s0 k N1 N2 : ZMod n) : (solSet r0 s0 k σ ρ r s N1 N2).card ≤ wt r0 r := by
  unfold wt
  split_ifs with h
  · subst h
    refine (card_le_card (?_ : _ ⊆ (univ : Finset (ZMod n)).image
      (fun X => (X, s * N1 + ρ * s0 * k - X)))).trans ?_
    · intro p hp
      simp only [solSet, mem_filter, mem_univ, true_and] at hp
      have m1 := mul_noncePoint_key ρ s0 k r0 p.1 p.2 (-r0) hs
      rw [hp.1, neg_div, div_self hr0] at m1
      rw [mem_image]
      exact ⟨p.1, mem_univ _, Prod.ext rfl (by simp only; linear_combination m1)⟩
    · exact card_image_le.trans (by simp [ZMod.card])
  · rw [card_le_one]
    intro a ha b hb
    obtain ⟨p, -, hp⟩ := other_first_number_unique hr0 hs hr h σ ρ s0 k N1 N2
    simp only [solSet, mem_filter, mem_univ, true_and] at ha hb
    rw [hp a ha, hp b hb]

/-- **The pairs of digests that pass are the intended ones or among `otherPairs`.** -/
theorem gatePass_subset {fn : ZMod n → ZMod n} {k r0 s0 X Y : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) (h : GatePass fn r0 s0 W X Y) :
    (X, Y) ∈ intendedPairs L k s0 ∨ (X, Y) ∈ otherPairs fn r0 s0 k W := by
  obtain ⟨A, B, r, s, hmem, hpass⟩ := h
  by_cases hr : r = r0
  · subst hr
    exact Or.inl (intended_of_passes_r0 h2 hk hr0 hs0 hpair hrange hW hmem hpass)
  · right
    obtain ⟨h1, hB, h3, hA⟩ := hpass
    obtain ⟨σ, hσ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair A X).mp h1
    obtain ⟨ρ, hρ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair B Y).mp h3
    simp only [otherPairs, mem_biUnion, mem_filter]
    exact ⟨(r, s), ⟨hmem, hr, hB.2.1⟩, σ, mem_signs.mpr hσ, ρ, mem_signs.mpr hρ,
      _, mem_points.mpr hB.2.2, _, mem_points.mpr hA.2.2,
      by simp only [solSet, mem_filter, mem_univ, and_self]⟩

/-- **The bound on `otherPairs`.** Four pairs of signs, and for each signature in `W` with a first
number other than `r0` the square of the number of points with that first number, times `n` for
the first number `-r0`. -/
theorem card_otherPairs_le (fn : ZMod n → ZMod n) {r0 : ZMod n} (hr0 : r0 ≠ 0) (s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) :
    (otherPairs fn r0 s0 k W).card ≤
      4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 := by
  have hterm : ∀ w ∈ W.filter (fun w => w.1 ≠ r0 ∧ w.2 ≠ 0),
      (signs.biUnion fun σ => signs.biUnion fun ρ =>
        (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
          solSet r0 s0 k σ ρ w.1 w.2 N1 N2).card ≤ 4 * (lam fn w.1 ^ 2 * wt r0 w.1) := by
    intro w hw
    rw [mem_filter] at hw
    have hsol : ∀ σ ρ N1 N2, (solSet r0 s0 k σ ρ w.1 w.2 N1 N2).card ≤ wt r0 w.1 :=
      fun σ ρ N1 N2 => card_solSet_le hr0 hw.2.2 hw.2.1 σ ρ s0 k N1 N2
    have h4 : ∀ σ ρ N1, ((points fn w.1).biUnion fun N2 =>
        solSet r0 s0 k σ ρ w.1 w.2 N1 N2).card ≤ lam fn w.1 * wt r0 w.1 :=
      fun σ ρ N1 => card_biUnion_le_card_mul _ _ _ (fun N2 _ => hsol σ ρ N1 N2)
    have h3 : ∀ σ ρ, ((points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
        solSet r0 s0 k σ ρ w.1 w.2 N1 N2).card ≤ lam fn w.1 * (lam fn w.1 * wt r0 w.1) :=
      fun σ ρ => card_biUnion_le_card_mul _ _ _ (fun N1 _ => h4 σ ρ N1)
    have h2 : ∀ σ, (signs.biUnion fun ρ => (points fn w.1).biUnion fun N1 =>
        (points fn w.1).biUnion fun N2 => solSet r0 s0 k σ ρ w.1 w.2 N1 N2).card
          ≤ 2 * (lam fn w.1 * (lam fn w.1 * wt r0 w.1)) :=
      fun σ => (card_biUnion_le_card_mul _ _ _ (fun ρ _ => h3 σ ρ)).trans
        (Nat.mul_le_mul_right _ card_signs_le)
    calc _ ≤ signs.card * (2 * (lam fn w.1 * (lam fn w.1 * wt r0 w.1))) :=
          card_biUnion_le_card_mul _ _ _ (fun σ _ => h2 σ)
      _ ≤ 2 * (2 * (lam fn w.1 * (lam fn w.1 * wt r0 w.1))) :=
          Nat.mul_le_mul_right _ card_signs_le
      _ = 4 * (lam fn w.1 ^ 2 * wt r0 w.1) := by ring
  calc (otherPairs fn r0 s0 k W).card
      ≤ ∑ w ∈ W.filter (fun w => w.1 ≠ r0 ∧ w.2 ≠ 0), 4 * (lam fn w.1 ^ 2 * wt r0 w.1) :=
        card_biUnion_le.trans (sum_le_sum hterm)
    _ ≤ ∑ w ∈ W.filter (fun w => w.1 ≠ r0), 4 * (lam fn w.1 ^ 2 * wt r0 w.1) :=
        sum_le_sum_of_subset (fun w hw => by
          rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)
    _ = 4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 := by
        rw [mul_sum]

/-- **S11 for a `T` of the type of `H`.** The number of pairs of digests for which some signature
within the limit passes is at least the `n · 4L` pairs of the construction, and at most that plus
the bound on the other signatures. -/
theorem gate_count {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hneg : ∀ N, fn (-N) = fn N) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) :
    n * (4 * L) ≤ (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 W p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 W p.1 p.2)).card ≤
      n * (4 * L) + 4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 := by
  have hfk : fn k = r0 := (hpair k hk).mpr (Or.inl rfl)
  constructor
  · rw [← card_intendedPairs hk hrange]
    refine card_le_card (fun p hp => ?_)
    rw [mem_filter]
    exact ⟨mem_univ _, gatePass_of_intended hk hr0 hs0 hfk hneg hW hp⟩
  · have hsub : univ.filter (fun p : ZMod n × ZMod n => GatePass fn r0 s0 W p.1 p.2)
        ⊆ intendedPairs L k s0 ∪ otherPairs fn r0 s0 k W := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_union]
      exact gatePass_subset h2 hk hr0 hs0 hpair hrange hW hp.2
    calc _ ≤ (intendedPairs L k s0 ∪ otherPairs fn r0 s0 k W).card := card_le_card hsub
      _ ≤ (intendedPairs L k s0).card + (otherPairs fn r0 s0 k W).card := card_union_le _ _
      _ ≤ _ := by
          rw [card_intendedPairs hk hrange]
          exact Nat.add_le_add_left (card_otherPairs_le fn hr0 s0 k W) _

/-! ### A `T` of another type -/

/-- If a signature of another type passes, its digests are among `otherTypeTuples`. -/
theorem gatePassOther_subset {fn : ZMod n → ZMod n} {k r0 s0 X Y X' Y' : ZMod n}
    {W : Finset (ZMod n × ZMod n)}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hpair : OnlyPair fn r0 k)
    (h : GatePassOther fn r0 s0 W X Y X' Y') :
    ((X, Y), (X', Y')) ∈ otherTypeTuples fn r0 s0 k W := by
  obtain ⟨A, B, r, s, hmem, h1, hB, h3, hA⟩ := h
  obtain ⟨σ, hσ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair A X).mp h1
  obtain ⟨ρ, hρ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair B Y).mp h3
  have hs : s ≠ 0 := hB.2.1
  simp only [otherTypeTuples, mem_biUnion, mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨(X, Y), (r, s), ⟨hmem, hs⟩, σ, mem_signs.mpr hσ, ρ, mem_signs.mpr hρ,
      _, mem_points.mpr hB.2.2, _, mem_points.mpr hA.2.2, ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [noncePoint]; field_simp; ring
  · simp only [noncePoint]; field_simp; ring

/-- **The bound for a `T` of another type.** Among the `n^4` values of `(X, Y, X', Y')`, at most
`n^2` times four pairs of signs times the sum of `λ(r)^2` over the signatures in `W`. -/
theorem card_otherTypeTuples_le (fn : ZMod n → ZMod n) (r0 s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) :
    (otherTypeTuples fn r0 s0 k W).card ≤ n ^ 2 * (4 * ∑ w ∈ W, lam fn w.1 ^ 2) := by
  have hterm : ∀ (xy : ZMod n × ZMod n) (w : ZMod n × ZMod n),
      (signs.biUnion fun σ => signs.biUnion fun ρ =>
        (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
          ({(xy, (w.2 * N1 - w.1 * keyScalar ρ s0 k xy.2 r0,
                  w.2 * N2 - w.1 * keyScalar σ s0 k xy.1 r0))} :
            Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)))).card ≤ 4 * lam fn w.1 ^ 2 := by
    intro xy w
    have h4 : ∀ σ ρ N1, ((points fn w.1).biUnion fun N2 =>
        ({(xy, (w.2 * N1 - w.1 * keyScalar ρ s0 k xy.2 r0,
                w.2 * N2 - w.1 * keyScalar σ s0 k xy.1 r0))} :
          Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)))).card ≤ lam fn w.1 * 1 :=
      fun σ ρ N1 => card_biUnion_le_card_mul _ _ _ (fun N2 _ => by rw [card_singleton])
    have h3 : ∀ σ ρ, ((points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
        ({(xy, (w.2 * N1 - w.1 * keyScalar ρ s0 k xy.2 r0,
                w.2 * N2 - w.1 * keyScalar σ s0 k xy.1 r0))} :
          Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)))).card
            ≤ lam fn w.1 * (lam fn w.1 * 1) :=
      fun σ ρ => card_biUnion_le_card_mul _ _ _ (fun N1 _ => h4 σ ρ N1)
    have h2 : ∀ σ, (signs.biUnion fun ρ => (points fn w.1).biUnion fun N1 =>
        (points fn w.1).biUnion fun N2 =>
        ({(xy, (w.2 * N1 - w.1 * keyScalar ρ s0 k xy.2 r0,
                w.2 * N2 - w.1 * keyScalar σ s0 k xy.1 r0))} :
          Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)))).card
            ≤ 2 * (lam fn w.1 * (lam fn w.1 * 1)) :=
      fun σ => (card_biUnion_le_card_mul _ _ _ (fun ρ _ => h3 σ ρ)).trans
        (Nat.mul_le_mul_right _ card_signs_le)
    calc _ ≤ signs.card * (2 * (lam fn w.1 * (lam fn w.1 * 1))) :=
          card_biUnion_le_card_mul _ _ _ (fun σ _ => h2 σ)
      _ ≤ 2 * (2 * (lam fn w.1 * (lam fn w.1 * 1))) := Nat.mul_le_mul_right _ card_signs_le
      _ = 4 * lam fn w.1 ^ 2 := by ring
  have hxy : ∀ xy : ZMod n × ZMod n, xy ∈ (univ : Finset (ZMod n × ZMod n)) →
      ((W.filter (fun w => w.2 ≠ 0)).biUnion fun w =>
        signs.biUnion fun σ => signs.biUnion fun ρ =>
          (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
            ({(xy, (w.2 * N1 - w.1 * keyScalar ρ s0 k xy.2 r0,
                    w.2 * N2 - w.1 * keyScalar σ s0 k xy.1 r0))} :
              Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)))).card
        ≤ 4 * ∑ w ∈ W, lam fn w.1 ^ 2 := by
    intro xy _
    calc _ ≤ ∑ w ∈ W.filter (fun w => w.2 ≠ 0), 4 * lam fn w.1 ^ 2 :=
          card_biUnion_le.trans (sum_le_sum (fun w _ => hterm xy w))
      _ ≤ ∑ w ∈ W, 4 * lam fn w.1 ^ 2 := sum_le_sum_of_subset (filter_subset _ _)
      _ = 4 * ∑ w ∈ W, lam fn w.1 ^ 2 := by rw [mul_sum]
  calc (otherTypeTuples fn r0 s0 k W).card
      ≤ (univ : Finset (ZMod n × ZMod n)).card * (4 * ∑ w ∈ W, lam fn w.1 ^ 2) :=
        card_biUnion_le_card_mul _ _ _ hxy
    _ = n ^ 2 * (4 * ∑ w ∈ W, lam fn w.1 ^ 2) := by
        rw [card_univ, Fintype.card_prod, ZMod.card, sq]

/-! ### A `T` of another type, when the spender holds one pair of digests fixed

The bound above counts all four digests together. A spender may be able to hold one pair fixed and
try values of the other: a `T` whose type covers no output keeps `(X', Y')` while the outputs, and
with them `(X, Y)`, change. The two theorems below give the same bound for each pair alone, with
the other pair fixed. -/

/-- For fixed `(X, Y)`: at most `4 Σ λ(r)^2` pairs `(X', Y')` let a signature of another type
pass. -/
theorem card_otherType_fixed_XY_le {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hpair : OnlyPair fn r0 k)
    (W : Finset (ZMod n × ZMod n)) (X Y : ZMod n) :
    (univ.filter (fun q : ZMod n × ZMod n => GatePassOther fn r0 s0 W X Y q.1 q.2)).card ≤
      4 * ∑ w ∈ W, lam fn w.1 ^ 2 := by
  have hsub : univ.filter (fun q : ZMod n × ZMod n => GatePassOther fn r0 s0 W X Y q.1 q.2) ⊆
      ((otherTypeTuples fn r0 s0 k W).filter (fun t => t.1 = (X, Y))).image (fun t => t.2) := by
    intro q hq
    rw [mem_filter] at hq
    rw [mem_image]
    exact ⟨((X, Y), q), mem_filter.mpr ⟨gatePassOther_subset hk hr0 hs0 hpair hq.2, rfl⟩, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  -- the tuples with first part `(X, Y)` are one term of the union that defines `otherTypeTuples`
  have hsub2 : (otherTypeTuples fn r0 s0 k W).filter (fun t => t.1 = (X, Y)) ⊆
      (W.filter (fun w => w.2 ≠ 0)).biUnion fun w =>
        signs.biUnion fun σ => signs.biUnion fun ρ =>
          (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
            ({((X, Y), (w.2 * N1 - w.1 * keyScalar ρ s0 k Y r0,
                        w.2 * N2 - w.1 * keyScalar σ s0 k X r0))} :
              Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n))) := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨ht, hfst⟩ := ht
    simp only [otherTypeTuples, mem_biUnion, mem_univ, true_and, mem_singleton] at ht
    obtain ⟨xy, w, hw, σ, hσ, ρ, hρ, N1, hN1, N2, hN2, rfl⟩ := ht
    simp only at hfst
    subst hfst
    simp only [mem_biUnion, mem_singleton]
    exact ⟨w, hw, σ, hσ, ρ, hρ, N1, hN1, N2, hN2, rfl⟩
  refine (card_le_card hsub2).trans ?_
  have hterm : ∀ w : ZMod n × ZMod n,
      (signs.biUnion fun σ => signs.biUnion fun ρ =>
        (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
          ({((X, Y), (w.2 * N1 - w.1 * keyScalar ρ s0 k Y r0,
                      w.2 * N2 - w.1 * keyScalar σ s0 k X r0))} :
            Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)))).card ≤ 4 * lam fn w.1 ^ 2 := by
    intro w
    refine (card_biUnion_le_card_mul _ _ (2 * (lam fn w.1 * (lam fn w.1 * 1))) (fun σ _ =>
      (card_biUnion_le_card_mul _ _ (lam fn w.1 * (lam fn w.1 * 1)) (fun ρ _ =>
        card_biUnion_le_card_mul _ _ (lam fn w.1 * 1) (fun N1 _ =>
          card_biUnion_le_card_mul _ _ 1 (fun N2 _ => by rw [card_singleton])))).trans
        (Nat.mul_le_mul_right _ card_signs_le))).trans ?_
    calc signs.card * (2 * (lam fn w.1 * (lam fn w.1 * 1)))
        ≤ 2 * (2 * (lam fn w.1 * (lam fn w.1 * 1))) := Nat.mul_le_mul_right _ card_signs_le
      _ = 4 * lam fn w.1 ^ 2 := by ring
  calc _ ≤ ∑ w ∈ W.filter (fun w => w.2 ≠ 0), 4 * lam fn w.1 ^ 2 :=
        card_biUnion_le.trans (sum_le_sum (fun w _ => hterm w))
    _ ≤ ∑ w ∈ W, 4 * lam fn w.1 ^ 2 := sum_le_sum_of_subset (filter_subset _ _)
    _ = 4 * ∑ w ∈ W, lam fn w.1 ^ 2 := by rw [mul_sum]

/-- For fixed `(X', Y')`: at most `4 Σ λ(r)^2` pairs `(X, Y)` let a signature of another type
pass. So a spender who keeps the digests of `T` and changes those of `H` gains nothing over the
bound. -/
theorem card_otherType_fixed_X'Y'_le {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hpair : OnlyPair fn r0 k)
    (W : Finset (ZMod n × ZMod n)) (X' Y' : ZMod n) :
    (univ.filter (fun p : ZMod n × ZMod n => GatePassOther fn r0 s0 W p.1 p.2 X' Y')).card ≤
      4 * ∑ w ∈ W, lam fn w.1 ^ 2 := by
  have hsub : univ.filter (fun p : ZMod n × ZMod n => GatePassOther fn r0 s0 W p.1 p.2 X' Y') ⊆
      W.biUnion fun w =>
        signs.biUnion fun σ => signs.biUnion fun ρ =>
          (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
            ({(σ * s0 * k - r0 * (w.2 * N2 - Y') / w.1,
               ρ * s0 * k - r0 * (w.2 * N1 - X') / w.1)} : Finset (ZMod n × ZMod n)) := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨A, B, r, s, hmem, h1, hB, h3, hA⟩ := hp.2
    obtain ⟨σ, hσ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair A p.1).mp h1
    obtain ⟨ρ, hρ, rfl⟩ := (opening_verify_iff hk hr0 hs0 hpair B p.2).mp h3
    have hr : r ≠ 0 := hB.1
    have hs : s ≠ 0 := hB.2.1
    simp only [mem_biUnion, mem_singleton]
    refine ⟨(r, s), hmem, σ, mem_signs.mpr hσ, ρ, mem_signs.mpr hρ,
      _, mem_points.mpr hB.2.2, _, mem_points.mpr hA.2.2, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [noncePoint, keyScalar]; field_simp; ring
    · simp only [noncePoint, keyScalar]; field_simp; ring
  refine (card_le_card hsub).trans ?_
  have hterm : ∀ w : ZMod n × ZMod n,
      (signs.biUnion fun σ => signs.biUnion fun ρ =>
        (points fn w.1).biUnion fun N1 => (points fn w.1).biUnion fun N2 =>
          ({(σ * s0 * k - r0 * (w.2 * N2 - Y') / w.1,
             ρ * s0 * k - r0 * (w.2 * N1 - X') / w.1)} : Finset (ZMod n × ZMod n))).card
        ≤ 4 * lam fn w.1 ^ 2 := by
    intro w
    refine (card_biUnion_le_card_mul _ _ (2 * (lam fn w.1 * (lam fn w.1 * 1))) (fun σ _ =>
      (card_biUnion_le_card_mul _ _ (lam fn w.1 * (lam fn w.1 * 1)) (fun ρ _ =>
        card_biUnion_le_card_mul _ _ (lam fn w.1 * 1) (fun N1 _ =>
          card_biUnion_le_card_mul _ _ 1 (fun N2 _ => by rw [card_singleton])))).trans
        (Nat.mul_le_mul_right _ card_signs_le))).trans ?_
    calc signs.card * (2 * (lam fn w.1 * (lam fn w.1 * 1)))
        ≤ 2 * (2 * (lam fn w.1 * (lam fn w.1 * 1))) := Nat.mul_le_mul_right _ card_signs_le
      _ = 4 * lam fn w.1 ^ 2 := by ring
  calc _ ≤ ∑ w ∈ W, 4 * lam fn w.1 ^ 2 := card_biUnion_le.trans (sum_le_sum (fun w _ => hterm w))
    _ = 4 * ∑ w ∈ W, lam fn w.1 ^ 2 := by rw [mul_sum]

/-! ### S11 for a transaction -/

/-- **S11.** A transaction gives, for every signature type `τ`, a pair of digests `dig τ`. `h` is
the type of the opening. If some signature within the limit passes the gate, of whatever type and
with whatever keys, then the digests for `h` are an intended pair, or they are among
`otherPairs`, or with the digests of another type they are among `otherTypeTuples`. The three
sets are counted by `card_intendedPairs`, `card_otherPairs_le` and `card_otherTypeTuples_le`. -/
theorem gate_transaction {Ty : Type*} (dig : Ty → ZMod n × ZMod n) (h : Ty)
    {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ} {W : Finset (ZMod n × ZMod n)}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L))
    (hpass : ∃ τ A B r s, (r, s) ∈ W ∧
      Checks fn r0 s0 (dig h).1 (dig h).2 (dig τ).1 (dig τ).2 A B r s) :
    dig h ∈ intendedPairs L k s0 ∨ dig h ∈ otherPairs fn r0 s0 k W ∨
      ∃ τ, τ ≠ h ∧ (dig h, dig τ) ∈ otherTypeTuples fn r0 s0 k W := by
  obtain ⟨τ, A, B, r, s, hmem, hc⟩ := hpass
  by_cases hτ : τ = h
  · subst hτ
    rcases gatePass_subset h2 hk hr0 hs0 hpair hrange hW ⟨A, B, r, s, hmem, hc⟩ with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨τ, hτ, gatePassOther_subset hk hr0 hs0 hpair ⟨A, B, r, s, hmem, hc⟩⟩)

/-- The converse for the intended pairs: the preparing party's spend passes. -/
theorem gate_transaction_intended {Ty : Type*} (dig : Ty → ZMod n × ZMod n) (h : Ty)
    {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ} {W : Finset (ZMod n × ZMod n)}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0) (hneg : ∀ N, fn (-N) = fn N)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) (hint : dig h ∈ intendedPairs L k s0) :
    ∃ τ A B r s, (r, s) ∈ W ∧
      Checks fn r0 s0 (dig h).1 (dig h).2 (dig τ).1 (dig τ).2 A B r s := by
  obtain ⟨A, B, r, s, hmem, hp⟩ := gatePass_of_intended hk hr0 hs0 hfk hneg hW hint
  exact ⟨h, A, B, r, s, hmem, hp⟩

/-! ### The set `W` of the script -/

/-- The signatures of at most `cap` bytes: pairs `(r, s)` of numbers from 1 to `n - 1` whose
encoding, with the type byte, has at most `cap` bytes. -/
noncomputable def shortSigs (cap : ℕ) : Finset (ZMod n × ZMod n) :=
  univ.filter (fun w => w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ sigLen w.1.val w.2.val ≤ cap)

omit [Fact n.Prime] in
/-- A number of 30 bytes is not zero. -/
theorem ne_zero_of_len [NeZero n] {r0 : ZMod n} (hr : derIntLen r0.val = 30) : r0 ≠ 0 := by
  rintro rfl
  rw [ZMod.val_zero, derIntLen_eq_iff (by norm_num)] at hr
  simp at hr

/-- With a first number of 30 bytes, the signatures of at most `cap` bytes with that first number
are those whose second number is at most `L`. This is the hypothesis `hW` of the theorems above. -/
theorem shortSigs_r0 {r0 : ZMod n} {cap : ℕ} (hr : derIntLen r0.val = 30)
    (hcap : 38 ≤ cap) (s : ZMod n) (hs : s ≠ 0) :
    (r0, s) ∈ shortSigs cap ↔ s.val ≤ lenBound cap := by
  simp only [shortSigs, mem_filter, mem_univ, true_and]
  rw [sigLen_le_iff hr hcap]
  exact ⟨fun h => h.2.2, fun h => ⟨ne_zero_of_len hr, hs, h⟩⟩

end Gate
