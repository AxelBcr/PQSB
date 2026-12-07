/-
The owner at a pool of openings, when two families can pass together.

`pool_owner_eq` (`Pool.lean`) gives the owner's chance at a pool as a sum over the ways to give
every gate a family, if at no gate two families can pass together. At the sizes of the lock that
hypothesis does not hold: a family of 12 openings at 67 bytes accepts about 2^245 differences of
digests, two such sets under different secret values `k` meet in about 2^233 values, and no setup
can make them disjoint. This file gives the bound that holds without it.

* `NoShort k k' B`: there is no pair of integers `(i, j)`, not both zero, of size at most `B`,
  with `i k = j k'`. That is a statement about the two secret values alone. The setup can test
  it: the pairs `(i, j)` with `i k = j k'` are a lattice of determinant `n` in the plane, and a
  shortest vector of it is found by Lagrange's reduction in a few hundred steps. For values `k`
  drawn at random the shortest vector is about `√n = 2^128` long.
* `card_commonPairs_le`: with it, an opening of one family and an opening of the other accept at
  most `(2L / (B + 1) + 1)²` differences in common. The proof is a count by boxes: two common
  differences in one box of side `B + 1` would differ by a short pair.
* `chance_hit_same_le`: so the chance that two families pass together at one pair of places is at
  most `C C' (2L / (B + 1) + 1)² / n`, for `C` and `C'` openings and signs.
  `GateSetup.diffs_subset`: the differences that a table accepts are within `L` of its centres.
* `owner_common_le`: the same for two families at a gate with secret choices.
* `pool_owner_ge`: the owner's chance is at least the number of ways times `p`, less the number
  of pairs of ways times `Q`: `p` a lower bound for one way, and `Q` an upper bound for two
  families together at one gate times one family at each of the other gates.
-/
import GateProof.Schedule

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n}

/-! ### Two secret values with no short relation -/

/-- No pair of integers of size at most `B`, not both zero, has `i k = j k'`. -/
def NoShort (k k' : ZMod n) (B : ℕ) : Prop :=
  ∀ i j : ℤ, |i| ≤ B → |j| ≤ B → (i : ZMod n) * k = (j : ZMod n) * k' → i = 0 ∧ j = 0

/-- The values within `L` of `c`. -/
noncomputable def ball (c : ZMod n) (L : ℕ) : Finset (ZMod n) :=
  univ.filter fun d => ∃ i : ℤ, |i| ≤ L ∧ d = c + (i : ZMod n)

/-- The pairs of offsets `(i, j)` within `L` for which `c + i` under `k` and `c' + j` under `k'`
are the same difference of digests. -/
noncomputable def commonPairs (k k' c c' : ZMod n) (L : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(L : ℤ)) L) ×ˢ (Icc (-(L : ℤ)) L)).filter fun p =>
    (c + (p.1 : ZMod n)) * k = (c' + (p.2 : ZMod n)) * k'

/-- **The count by boxes.** -/
theorem card_commonPairs_le {k k' : ZMod n} {B : ℕ} (h : NoShort k k' B) (c c' : ZMod n) (L : ℕ) :
    (commonPairs k k' c c' L).card ≤ (2 * L / (B + 1) + 1) ^ 2 := by
  set Q : ℕ := 2 * L / (B + 1) with hQ
  have hcard : ((Icc (0 : ℤ) (Q : ℤ)) ×ˢ (Icc (0 : ℤ) (Q : ℤ))).card = (Q + 1) ^ 2 := by
    rw [card_product, Int.card_Icc]
    have hgen : ∀ q : ℕ, ((q : ℤ) + 1 - 0).toNat = q + 1 := fun q => by omega
    rw [hgen Q]; ring
  rw [← hcard]
  have hB : (0 : ℤ) < (B : ℤ) + 1 := by positivity
  have hquot : ∀ a : ℤ, -(L : ℤ) ≤ a → a ≤ L →
      0 ≤ (a + L) / ((B : ℤ) + 1) ∧ (a + L) / ((B : ℤ) + 1) ≤ (Q : ℤ) := by
    intro a h1 h2
    refine ⟨Int.ediv_nonneg (by linarith) hB.le, ?_⟩
    have : (Q : ℤ) = (2 * (L : ℤ)) / ((B : ℤ) + 1) := by
      rw [hQ]; push_cast; rfl
    rw [this]
    exact Int.ediv_le_ediv hB (by linarith)
  have hclose : ∀ a a' : ℤ, a / ((B : ℤ) + 1) = a' / ((B : ℤ) + 1) → |a - a'| ≤ B := by
    intro a a' hq
    have e1 := Int.emod_add_mul_ediv a ((B : ℤ) + 1)
    have e2 := Int.emod_add_mul_ediv a' ((B : ℤ) + 1)
    have b1 := Int.emod_nonneg a hB.ne'
    have b2 := Int.emod_nonneg a' hB.ne'
    have b3 := Int.emod_lt_of_pos a hB
    have b4 := Int.emod_lt_of_pos a' hB
    rw [hq] at e1
    rw [abs_le]
    constructor <;> linarith
  refine card_le_card_of_injOn
    (fun p => ((p.1 + L) / ((B : ℤ) + 1), (p.2 + L) / ((B : ℤ) + 1))) ?_ ?_
  · intro p hp
    simp only [commonPairs, coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at hp
    simp only [coe_product, coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨hquot p.1 hp.1.1.1 hp.1.1.2, hquot p.2 hp.1.2.1 hp.1.2.2⟩
  · intro p hp p' hp' heq
    simp only [commonPairs, coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at hp hp'
    simp only [Prod.mk.injEq] at heq
    have d1 := hclose _ _ heq.1
    have d2 := hclose _ _ heq.2
    have hrel : ((p.1 - p'.1 : ℤ) : ZMod n) * k = ((p.2 - p'.2 : ℤ) : ZMod n) * k' := by
      push_cast
      linear_combination hp.2 - hp'.2
    have hz := h (p.1 - p'.1) (p.2 - p'.2) (by simpa using d1) (by simpa using d2) hrel
    exact Prod.ext (by linarith [hz.1]) (by linarith [hz.2])

/-- One opening of each family: the differences that both accept. -/
theorem card_common_ball_le {k k' : ZMod n} {B : ℕ} (h : NoShort k k' B) (c c' : ZMod n) (L : ℕ) :
    (((ball c L).image (· * k)) ∩ ((ball c' L).image (· * k'))).card ≤
      (2 * L / (B + 1) + 1) ^ 2 := by
  refine (card_le_card ?_).trans
    ((card_image_le (f := fun p : ℤ × ℤ => (c + (p.1 : ZMod n)) * k)).trans
      (card_commonPairs_le h c c' L))
  intro z hz
  simp only [mem_inter, mem_image, ball, mem_filter, mem_univ, true_and] at hz
  obtain ⟨⟨d, ⟨i, hi, rfl⟩, rfl⟩, ⟨d', ⟨j, hj, rfl⟩, hz'⟩⟩ := hz
  refine mem_image.mpr ⟨(i, j), ?_, rfl⟩
  simp only [commonPairs, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨abs_le.mp hi, abs_le.mp hj⟩, hz'.symm⟩

/-- Two families, with the centres `C` and `C'` of what they accept. -/
theorem card_common_le {k k' : ZMod n} {B : ℕ} (h : NoShort k k' B) (C C' : Finset (ZMod n))
    (L : ℕ) (D D' : Finset (ZMod n)) (hD : D ⊆ C.biUnion (ball · L))
    (hD' : D' ⊆ C'.biUnion (ball · L)) :
    ((D.image (· * k)) ∩ (D'.image (· * k'))).card ≤
      C.card * C'.card * (2 * L / (B + 1) + 1) ^ 2 := by
  have hsub : (D.image (· * k)) ∩ (D'.image (· * k')) ⊆ (C ×ˢ C').biUnion fun p =>
      ((ball p.1 L).image (· * k)) ∩ ((ball p.2 L).image (· * k')) := by
    intro z hz
    rw [mem_inter, mem_image, mem_image] at hz
    obtain ⟨⟨d, hd, rfl⟩, ⟨d', hd', hz'⟩⟩ := hz
    obtain ⟨c, hc, hdc⟩ := mem_biUnion.mp (hD hd)
    obtain ⟨c', hc', hdc'⟩ := mem_biUnion.mp (hD' hd')
    exact mem_biUnion.mpr ⟨(c, c'), mem_product.mpr ⟨hc, hc'⟩,
      mem_inter.mpr ⟨mem_image_of_mem _ hdc, mem_image.mpr ⟨d', hdc', hz'⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun p _ => card_common_ball_le h p.1 p.2 L).trans ?_
  rw [sum_const, card_product, smul_eq_mul]

/-! ### Two families at one pair of places -/

section places

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two families pass at the same pair of places exactly when the difference of the digests is
one that both accept. -/
theorem hit_inter_same {k k' : ZMod n} (hk : k ≠ 0) (hk' : k' ≠ 0) (D D' : Finset (ZMod n))
    (x y : I) :
    (hit k D x y ∩ hit k' D' x y : Finset (I → ZMod n)) =
      hit 1 ((D.image (· * k)) ∩ (D'.image (· * k'))) x y := by
  ext ω
  simp only [hit, mem_inter, mem_filter, mem_univ, true_and, div_one, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, h1, by field_simp⟩, ⟨_, h2, by field_simp⟩⟩
  · rintro ⟨⟨d, hd, hdk⟩, ⟨d', hd', hdk'⟩⟩
    refine ⟨?_, ?_⟩
    · rw [← hdk, mul_div_cancel_right₀ _ hk]; exact hd
    · rw [← hdk', mul_div_cancel_right₀ _ hk']; exact hd'

/-- **Two families at one pair of places.** -/
theorem chance_hit_same_le {k k' : ZMod n} (hk : k ≠ 0) (hk' : k' ≠ 0) {B : ℕ}
    (h : NoShort k k' B) (C C' : Finset (ZMod n)) (L : ℕ) (D D' : Finset (ZMod n))
    (hD : D ⊆ C.biUnion (ball · L)) (hD' : D' ⊆ C'.biUnion (ball · L)) {x y : I} (hxy : x ≠ y) :
    chance (hit k D x y ∩ hit k' D' x y : Finset (I → ZMod n)) ≤
      ((C.card * C'.card * (2 * L / (B + 1) + 1) ^ 2 : ℕ) : ℚ) / n := by
  rw [hit_inter_same hk hk', chance_hit one_ne_zero _ hxy]
  have hc := card_common_le h C C' L D D' hD hD'
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hn

/-- The centres of what a table accepts: its second numbers, and the same with the other sign. -/
noncomputable def GateSetup.centres (G : GateSetup fn) : Finset (ZMod n) :=
  G.table ∪ G.table.image (fun s => -s)

theorem GateSetup.card_centres_le (G : GateSetup fn) : G.centres.card ≤ 2 * G.table.card := by
  refine (card_union_le _ _).trans ?_
  have := card_image_le (s := G.table) (f := fun s : ZMod n => -s)
  omega

/-- What a table accepts is within `L` of its centres. -/
theorem GateSetup.diffs_subset (G : GateSetup fn) : G.diffs ⊆ G.centres.biUnion (ball · G.L) := by
  intro d hd
  obtain ⟨s0, hs0, hmem⟩ := mem_biUnion.mp hd
  obtain ⟨e, he, hfit⟩ := mem_passAll.mp hmem
  obtain ⟨i, hi, heq⟩ := near_iff.mp hfit.2
  have hd' : d = -(e * s0) + (i : ZMod n) := by rw [← heq]; ring
  refine mem_biUnion.mpr ⟨-(e * s0), ?_, ?_⟩
  · rcases he with rfl | rfl
    · exact mem_union_right _ (mem_image.mpr ⟨s0, hs0, by ring⟩)
    · exact mem_union_left _ (by simpa using hs0)
  · simp only [ball, mem_filter, mem_univ, true_and]
    exact ⟨i, hi, hd'⟩

/-- **Two families at a gate with secret choices.** Both take their digests at the same places.
With `N` pairs of places: at the same pair the two pass together with the chance of
`chance_hit_same_le`, and at two different pairs the two events are independent. -/
theorem owner_common_le (C C' : ChoiceGate fn I) (hf : C'.firsts = C.firsts)
    (hs : C'.seconds = C.seconds) (hL : C'.setup.L = C.setup.L) {B : ℕ}
    (h : NoShort C.setup.k C'.setup.k B) :
    chance (C.ownerHit ∩ C'.ownerHit) ≤
      ((C.firsts.card * C.seconds.card : ℕ) : ℚ) *
        (((C.setup.centres.card * C'.setup.centres.card *
            (2 * C.setup.L / (B + 1) + 1) ^ 2 : ℕ) : ℚ) / n +
          ((C.firsts.card * C.seconds.card : ℕ) : ℚ) * (C.setup.rate * C'.setup.rate)) := by
  set P := C.firsts ×ˢ C.seconds with hP
  set lat : ℚ := ((C.setup.centres.card * C'.setup.centres.card *
    (2 * C.setup.L / (B + 1) + 1) ^ 2 : ℕ) : ℚ) / n with hlat
  have hne : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp h' =>
    disjoint_left.mp C.disj (mem_product.mp hp).1 (h' ▸ (mem_product.mp hp).2)
  have hsub : C.ownerHit ∩ C'.ownerHit ⊆ (P ×ˢ P).biUnion fun q =>
      hit C.setup.k C.setup.diffs q.1.1 q.1.2 ∩ hit C'.setup.k C'.setup.diffs q.2.1 q.2.2 := by
    intro ω hω
    rw [mem_inter] at hω
    unfold ChoiceGate.ownerHit at hω
    rw [hf, hs] at hω
    obtain ⟨p, hp, h1⟩ := mem_biUnion.mp hω.1
    obtain ⟨p', hp', h2⟩ := mem_biUnion.mp hω.2
    exact mem_biUnion.mpr ⟨(p, p'), mem_product.mpr ⟨hp, hp'⟩, mem_inter.mpr ⟨h1, h2⟩⟩
  have hlat0 : 0 ≤ lat := by rw [hlat]; positivity
  have hrr : 0 ≤ C.setup.rate * C'.setup.rate :=
    mul_nonneg C.setup.rate_nonneg C'.setup.rate_nonneg
  have hterm : ∀ q ∈ P ×ˢ P,
      chance (hit C.setup.k C.setup.diffs q.1.1 q.1.2 ∩
        hit C'.setup.k C'.setup.diffs q.2.1 q.2.2 : Finset (I → ZMod n)) ≤
        (if q.1 = q.2 then lat else 0) + C.setup.rate * C'.setup.rate := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_product.mp hq
    by_cases heq : q.1 = q.2
    · rw [if_pos heq, ← heq]
      have hD' : C'.setup.diffs ⊆ C'.setup.centres.biUnion (ball · C.setup.L) := by
        rw [← hL]; exact C'.setup.diffs_subset
      have := chance_hit_same_le C.setup.k_ne C'.setup.k_ne h C.setup.centres C'.setup.centres
        C.setup.L C.setup.diffs C'.setup.diffs C.setup.diffs_subset hD' (hne q.1 hq1)
      linarith
    · rw [if_neg heq, zero_add]
      have hfree : (q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2) ∨ (q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2) := by
        obtain ⟨a1, a2⟩ := mem_product.mp hq1
        obtain ⟨b1, b2⟩ := mem_product.mp hq2
        by_cases hx : q.1.1 = q.2.1
        · right
          refine ⟨fun h' => disjoint_left.mp C.disj b1 (h' ▸ a2), fun h' => heq (Prod.ext hx h')⟩
        · left
          exact ⟨hx, fun h' => disjoint_left.mp C.disj a1 (h' ▸ b2)⟩
      rw [chance_hit_inter C.setup.k_ne C'.setup.k_ne _ _ (hne q.1 hq1) (hne q.2 hq2) hfree,
        ← C.setup.rate_eq, ← C'.setup.rate_eq]
  refine (chance_mono hsub).trans ((chance_biUnion_le _ _).trans ((sum_le_sum hterm).trans ?_))
  rw [sum_add_distrib, sum_const, card_product, sum_product, nsmul_eq_mul]
  have hdiag : ∑ p ∈ P, ∑ p' ∈ P, (if p = p' then lat else 0) = P.card * lat := by
    rw [sum_congr rfl (fun p hp => sum_ite_eq P p (fun _ => lat))]
    rw [sum_congr rfl (fun p hp => if_pos hp), sum_const, nsmul_eq_mul]
  rw [hdiag, hP, card_product]
  push_cast
  ring_nf
  exact le_refl _

end places

/-! ### The owner at a pool -/

section pool

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two different ways differ at some gate `g0`. There the two families pass together with chance
at most `q g0`, and at every other gate `g` a family passes with chance at most `pmax g`. -/
theorem prod_inter_le {Ω : ι → Type*} [∀ g, Fintype (Ω g)] [∀ g, DecidableEq (Ω g)] {F : Type*}
    (Hf : ∀ g, F → Finset (Ω g)) (pmax q : ι → ℚ) (Q : ℚ)
    (hmax : ∀ g f, chance (Hf g f) ≤ pmax g)
    (hq : ∀ g f f', f ≠ f' → chance (Hf g f ∩ Hf g f') ≤ q g)
    (hQ : ∀ g0, q g0 * ∏ g ∈ univ.erase g0, pmax g ≤ Q) {c c' : ι → F} (hne : c ≠ c') :
    ∏ g, chance (Hf g (c g) ∩ Hf g (c' g)) ≤ Q := by
  obtain ⟨g0, hg0⟩ := Function.ne_iff.mp hne
  rw [← mul_prod_erase univ _ (mem_univ g0)]
  have h1 := hq g0 _ _ hg0
  have h2 : ∏ g ∈ univ.erase g0, chance (Hf g (c g) ∩ Hf g (c' g)) ≤
      ∏ g ∈ univ.erase g0, pmax g :=
    prod_le_prod (fun g _ => chance_nonneg _)
      (fun g _ => (chance_mono inter_subset_left).trans (hmax g _))
  exact (mul_le_mul h1 h2 (prod_nonneg fun g _ => chance_nonneg _)
    ((chance_nonneg _).trans h1)).trans (hQ g0)

/-- **The owner at a pool, when two families can pass together.** Gate `g` passes with family
`f` in the event `Hf g f`, and the gates are independent. `combos` holds the ways to give every
gate a family that the script allows. If every way passes with chance at least `p`, a family
passes at gate `g` with chance at most `pmax g`, two different families pass together at gate `g`
with chance at most `q g`, and `Q` is at least `q g0` times the product of `pmax` over the other
gates, for every gate `g0`, then the chance that some allowed way passes at every gate is at
least the number of ways times `p`, less the number of pairs of ways times `Q`. -/
theorem pool_owner_ge {Ω : ι → Type*} [∀ g, Fintype (Ω g)] [∀ g, DecidableEq (Ω g)] {F : Type*}
    [DecidableEq F] (Hf : ∀ g, F → Finset (Ω g)) (combos : Finset (ι → F)) (p : ℚ)
    (pmax q : ι → ℚ) (Q : ℚ) (hp : ∀ c ∈ combos, p ≤ ∏ g, chance (Hf g (c g)))
    (hmax : ∀ g f, chance (Hf g f) ≤ pmax g)
    (hq : ∀ g f f', f ≠ f' → chance (Hf g f ∩ Hf g f') ≤ q g)
    (hQ : ∀ g0, q g0 * ∏ g ∈ univ.erase g0, pmax g ≤ Q) :
    combos.card * p - (combos.card.choose 2 : ℕ) * Q ≤
      chance (combos.biUnion fun c => Fintype.piFinset fun g => Hf g (c g)) :=
  chance_schedules_ge combos (fun c g => Hf g (c g)) p Q hp
    (fun _ _ _ _ hne => prod_inter_le Hf pmax q Q hmax hq hQ hne)

end pool

end Gate
