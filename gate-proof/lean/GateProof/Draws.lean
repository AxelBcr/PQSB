/-
Digests at several places of a script.

A gate with secret choices has more than one place where its script code can start, and so more
than one first digest and more than one second digest. The outcome here is a digest for every
such place, drawn uniformly and independently: A1 for the places of one gate. This file has the
counting that the owner's chance needs.

* `chance_inter_private_eq`, `chance_inter_private_le`: an event that has a coordinate of its own,
  which a second event does not look at, multiplies with that second event.
* `chance_biUnion_ge`: a lower bound of the second order for a union.
* `hit k D x y`: the difference of the digests at the places `x` and `y`, over `k`, lies in `D`.
  `chance_hit` is `#D / n`, `chance_hit_inter` the product for two different pairs of places.
* `chance_firsts`: with one second place and several first places, the chance that some pair hits
  is exactly `1 - (1 - #D / n)^a`.
* `chance_pairs_ge`: with `a` first and `c` second places, at least
  `a c p - choose (a c) 2 p^2`, where `p = #D / n`.
-/
import GateProof.Lock

namespace Gate

open Finset
open scoped Classical

/-! ### A coordinate of one's own -/

section coordinates

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The values of coordinate `i` that put the outcome `ω`, changed at `i` only, into `E`. -/
noncomputable def slice (i : I) (E : Finset (I → A)) (ω : I → A) : Finset A :=
  univ.filter (fun v => Function.update ω i v ∈ E)

/-- If `B` does not look at coordinate `i`, the outcomes in `E` and `B` are counted by going
through `B` and counting, for each outcome, the values of coordinate `i` that lead into `E`. -/
theorem card_inter_private (i : I) (E B : Finset (I → A))
    (hB : ∀ ω v, Function.update ω i v ∈ B ↔ ω ∈ B) :
    (E ∩ B).card * Fintype.card A = ∑ ω ∈ B, (slice i E ω).card := by
  rw [← card_univ (α := A), ← card_product, ← card_sigma]
  refine card_bij' (fun p _ => (⟨Function.update p.1 i p.2, p.1 i⟩ : Σ _ : I → A, A))
    (fun q _ => (Function.update q.1 i q.2, q.1 i)) ?_ ?_ ?_ ?_
  · rintro ⟨ω, w⟩ hp
    simp only [mem_product, mem_inter, mem_univ, and_true] at hp
    simp only [mem_sigma, slice, mem_filter, mem_univ, true_and, Function.update_idem,
      Function.update_eq_self]
    exact ⟨(hB ω w).mpr hp.2, hp.1⟩
  · rintro ⟨ω, v⟩ hq
    simp only [mem_sigma, slice, mem_filter, mem_univ, true_and] at hq
    simp only [mem_product, mem_inter, mem_univ, and_true]
    exact ⟨hq.2, (hB ω v).mpr hq.1⟩
  · rintro ⟨ω, w⟩ _
    simp
  · rintro ⟨ω, v⟩ _
    simp

variable [Nonempty A]

/-- **A coordinate of its own, exactly.** `B` does not look at coordinate `i`. For every outcome
of `B`, exactly `m` values of coordinate `i` lead into `E`. Then `E` and `B` together have the
chance of `B` times `m` over the number of values. -/
theorem chance_inter_private_eq (i : I) (E B : Finset (I → A)) (m : ℕ)
    (hB : ∀ ω v, Function.update ω i v ∈ B ↔ ω ∈ B)
    (hE : ∀ ω ∈ B, (slice i E ω).card = m) :
    chance (E ∩ B) = (m : ℚ) / Fintype.card A * chance B := by
  have hA : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := card_inter_private i E B hB
  rw [sum_congr rfl hE, sum_const, smul_eq_mul] at h
  have h' : ((E ∩ B).card : ℚ) * Fintype.card A = B.card * m := by exact_mod_cast h
  unfold chance
  field_simp
  linear_combination h'

/-- **A coordinate of its own, as a bound.** The same with at most `m` values. -/
theorem chance_inter_private_le (i : I) (E B : Finset (I → A)) (m : ℕ)
    (hB : ∀ ω v, Function.update ω i v ∈ B ↔ ω ∈ B)
    (hE : ∀ ω ∈ B, (slice i E ω).card ≤ m) :
    chance (E ∩ B) ≤ (m : ℚ) / Fintype.card A * chance B := by
  have hA : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℚ) < Fintype.card (I → A) := by exact_mod_cast Fintype.card_pos
  have h := card_inter_private i E B hB
  have h2 : ∑ ω ∈ B, (slice i E ω).card ≤ B.card * m := by
    refine (sum_le_sum hE).trans ?_
    rw [sum_const, smul_eq_mul]
  have h' : ((E ∩ B).card : ℚ) * Fintype.card A ≤ B.card * m := by
    exact_mod_cast h ▸ h2
  unfold chance
  rw [div_mul_div_comm, div_le_div_iff₀ hΩ (by positivity)]
  nlinarith [h', hΩ, hA]

end coordinates

/-! ### A union, from below -/

section union

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem chance_union_eq (E F : Finset Ω) :
    chance (E ∪ F) = chance E + chance F - chance (E ∩ F) := by
  unfold chance
  have h := card_union_add_card_inter E F
  have h' : ((E ∪ F).card : ℚ) + (E ∩ F).card = E.card + F.card := by exact_mod_cast h
  rw [← add_div, ← sub_div]
  congr 1
  linarith

theorem chance_compl [Nonempty Ω] (E : Finset Ω) : chance (univ \ E) = 1 - chance E := by
  have hΩ : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold chance
  rw [card_sdiff_of_subset (subset_univ E), card_univ, Nat.cast_sub (card_le_univ E)]
  field_simp

/-- **A union, to the second order.** If each of the events has chance at least `p`, and any two
different ones together at most `q`, the chance that one of them happens is at least their number
times `p`, less the number of pairs times `q`. -/
theorem chance_biUnion_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Finset Ω) (p q : ℚ)
    (hp : ∀ t ∈ s, p ≤ chance (f t))
    (hq : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → chance (f t ∩ f u) ≤ q) :
    s.card * p - (s.card.choose 2 : ℕ) * q ≤ chance (s.biUnion f) := by
  induction s using Finset.induction_on with
  | empty => simp [chance]
  | insert a s ha ih =>
    have ih' := ih (fun t ht => hp t (mem_insert_of_mem ht))
      (fun t ht u hu => hq t (mem_insert_of_mem ht) u (mem_insert_of_mem hu))
    have hcross : chance (f a ∩ s.biUnion f) ≤ s.card * q := by
      rw [inter_biUnion]
      exact chance_biUnion_le_card_mul s _ q (fun u hu =>
        hq a (mem_insert_self a s) u (mem_insert_of_mem hu) (fun h => ha (h ▸ hu)))
    have hpa := hp a (mem_insert_self a s)
    rw [biUnion_insert, chance_union_eq, card_insert_of_notMem ha, Nat.choose_succ_succ' s.card 1,
      Nat.choose_one_right]
    push_cast
    linarith

end union

/-! ### Digests at places -/

variable {n : ℕ} [Fact n.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- The outcomes, a digest for every place, for which the difference of the digests at the places
`x` and `y`, divided by `k`, lies in `D`. With `D` the values for which a table passes, this is:
the signature of the construction passes with the first digest taken at `x` and the second at
`y`. -/
noncomputable def hit (k : ZMod n) (D : Finset (ZMod n)) (x y : I) : Finset (I → ZMod n) :=
  univ.filter (fun ω => (ω y - ω x) / k ∈ D)

theorem slice_hit_first {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) {x y : I} (hxy : x ≠ y)
    (ω : I → ZMod n) : (slice x (hit k D x y) ω).card = D.card := by
  have : slice x (hit k D x y) ω = D.image (fun d => ω y - d * k) := by
    ext v
    simp only [slice, hit, mem_filter, mem_univ, true_and, Function.update_self,
      Function.update_of_ne hxy.symm, mem_image]
    constructor
    · intro h
      exact ⟨_, h, by field_simp; ring⟩
    · rintro ⟨d, hd, rfl⟩
      have : (ω y - (ω y - d * k)) / k = d := by field_simp; ring
      rwa [this]
  rw [this, card_image_of_injective]
  intro a b hab
  have : a * k = b * k := by linear_combination -hab
  exact mul_right_cancel₀ hk this

theorem slice_hit_second {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) {x y : I} (hxy : x ≠ y)
    (ω : I → ZMod n) : (slice y (hit k D x y) ω).card = D.card := by
  have : slice y (hit k D x y) ω = D.image (fun d => ω x + d * k) := by
    ext v
    simp only [slice, hit, mem_filter, mem_univ, true_and, Function.update_self,
      Function.update_of_ne hxy, mem_image]
    constructor
    · intro h
      exact ⟨_, h, by field_simp; ring⟩
    · rintro ⟨d, hd, rfl⟩
      have : (ω x + d * k - ω x) / k = d := by field_simp; ring
      rwa [this]
  rw [this, card_image_of_injective]
  intro a b hab
  have : a * k = b * k := by linear_combination hab
  exact mul_right_cancel₀ hk this

/-- A place that a pair does not use does not move its event. -/
theorem hit_update {k : ZMod n} {D : Finset (ZMod n)} {x y i : I} (hx : i ≠ x) (hy : i ≠ y)
    (ω : I → ZMod n) (v : ZMod n) : Function.update ω i v ∈ hit k D x y ↔ ω ∈ hit k D x y := by
  simp only [hit, mem_filter, mem_univ, true_and, Function.update_of_ne hx.symm,
    Function.update_of_ne hy.symm]

/-- **One pair of places.** The chance is the size of `D` over `n`. -/
theorem chance_hit {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) {x y : I} (hxy : x ≠ y) :
    chance (hit k D x y : Finset (I → ZMod n)) = (D.card : ℚ) / n := by
  have h := chance_inter_private_eq x (hit k D x y) (univ : Finset (I → ZMod n)) D.card
    (fun _ _ => by simp) (fun ω _ => slice_hit_first hk D hxy ω)
  have h1 : chance (univ : Finset (I → ZMod n)) = 1 := by
    have : (Fintype.card (I → ZMod n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold chance
    rw [card_univ, div_self this]
  rwa [inter_univ, h1, mul_one, ZMod.card] at h

/-- **Two different pairs of places.** One of the two has a place that the other does not use.
Then the two events are independent. -/
theorem chance_hit_inter {k k' : ZMod n} (hk : k ≠ 0) (hk' : k' ≠ 0) (D D' : Finset (ZMod n))
    {x y x' y' : I} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (hfree : (x ≠ x' ∧ x ≠ y') ∨ (y ≠ x' ∧ y ≠ y')) :
    chance (hit k D x y ∩ hit k' D' x' y' : Finset (I → ZMod n)) =
      (D.card : ℚ) / n * ((D'.card : ℚ) / n) := by
  rcases hfree with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h := chance_inter_private_eq x (hit k D x y) (hit k' D' x' y') D.card
      (fun ω v => hit_update h1 h2 ω v) (fun ω _ => slice_hit_first hk D hxy ω)
    rw [h, chance_hit hk' D' hxy', ZMod.card]
  · have h := chance_inter_private_eq y (hit k D x y) (hit k' D' x' y') D.card
      (fun ω v => hit_update h1 h2 ω v) (fun ω _ => slice_hit_second hk D hxy ω)
    rw [h, chance_hit hk' D' hxy', ZMod.card]

/-- The outcomes for which no first place of `s` hits with the second place `y`. -/
noncomputable def missFirsts (k : ZMod n) (D : Finset (ZMod n)) (s : Finset I) (y : I) :
    Finset (I → ZMod n) :=
  univ.filter (fun ω => ∀ x ∈ s, (ω y - ω x) / k ∉ D)

theorem chance_missFirsts {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) (y : I) (s : Finset I)
    (hy : y ∉ s) :
    chance (missFirsts k D s y) = (1 - (D.card : ℚ) / n) ^ s.card := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : n.Prime).ne_zero
  induction s using Finset.induction_on with
  | empty =>
    simp [missFirsts, chance, card_univ]
  | insert x s hx ih =>
    have hy' : y ∉ s := fun h => hy (mem_insert_of_mem h)
    have hxy : x ≠ y := fun h => hy (by rw [← h]; exact mem_insert_self x s)
    have hsplit : missFirsts k D (insert x s) y =
        (univ \ hit k D x y) ∩ missFirsts k D s y := by
      ext ω
      simp only [missFirsts, hit, mem_filter, mem_univ, true_and, mem_inter, mem_sdiff,
        mem_insert, forall_eq_or_imp]
    have hB : ∀ ω v, Function.update ω x v ∈ missFirsts k D s y ↔ ω ∈ missFirsts k D s y := by
      intro ω v
      simp only [missFirsts, mem_filter, mem_univ, true_and, Function.update_of_ne hxy.symm]
      refine forall₂_congr (fun x' hx' => ?_)
      rw [Function.update_of_ne (fun h : x' = x => hx (h ▸ hx'))]
    have hslice : ∀ ω ∈ missFirsts k D s y,
        (slice x (univ \ hit k D x y) ω).card = n - D.card := by
      intro ω _
      have : slice x (univ \ hit k D x y) ω = univ \ slice x (hit k D x y) ω := by
        ext v
        simp [slice]
      rw [this, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card,
        slice_hit_first hk D hxy ω]
    have hle : D.card ≤ n := by
      have := card_le_univ D
      rwa [ZMod.card] at this
    rw [hsplit, chance_inter_private_eq x _ _ (n - D.card) hB hslice, ih hy', ZMod.card,
      card_insert_of_notMem hx, pow_succ, Nat.cast_sub hle]
    field_simp

/-- **Several first places, one second place.** The chance that some first place of `s` hits with
the second place `y` is exactly `1 - (1 - #D / n)^a`, where `a` is the number of first places.
For two this is `1 - (1 - p)^2`. -/
theorem chance_firsts {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) (y : I) (s : Finset I)
    (hy : y ∉ s) :
    chance (s.biUnion (fun x => hit k D x y)) = 1 - (1 - (D.card : ℚ) / n) ^ s.card := by
  have : s.biUnion (fun x => hit k D x y) = univ \ missFirsts k D s y := by
    ext ω
    simp only [mem_biUnion, hit, mem_filter, mem_univ, true_and, mem_sdiff, missFirsts]
    push_neg
    rfl
  rw [this, chance_compl, chance_missFirsts hk D y s hy]

/-- A pair of places read the other way round: the second place first. -/
theorem hit_swap (k : ZMod n) (D : Finset (ZMod n)) (x y : I) :
    (hit k D x y : Finset (I → ZMod n)) = hit k (D.image Neg.neg) y x := by
  ext ω
  simp only [hit, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    exact ⟨_, h, by ring⟩
  · rintro ⟨d, hd, hdx⟩
    have : (ω y - ω x) / k = d := by
      have h2 : (ω y - ω x) / k = -((ω x - ω y) / k) := by ring
      rw [h2, ← hdx, neg_neg]
    rwa [this]

/-- **One first place, several second places.** The same figure, with the number of second
places. -/
theorem chance_seconds {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) (x : I) (s : Finset I)
    (hx : x ∉ s) :
    chance (s.biUnion (fun y => hit k D x y)) = 1 - (1 - (D.card : ℚ) / n) ^ s.card := by
  have h := chance_firsts hk (D.image Neg.neg) x s hx
  rw [card_image_of_injective _ neg_injective] at h
  rw [← h]
  congr 1
  exact biUnion_congr rfl (fun y _ => hit_swap k D x y)

/-- **Several first and several second places.** `F` holds the first places and `M` the second,
and no place is in both. The chance that some pair hits is at least the number of pairs times
`p`, less the number of pairs of pairs times `p^2`, where `p = #D / n`. Any two of the events are
independent, which is what the second term uses. All of them together are not. -/
theorem chance_pairs_ge {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) (F M : Finset I)
    (hFM : Disjoint F M) :
    ((F ×ˢ M).card : ℚ) * ((D.card : ℚ) / n) -
        ((F ×ˢ M).card.choose 2 : ℕ) * ((D.card : ℚ) / n) ^ 2 ≤
      chance ((F ×ˢ M).biUnion (fun p => hit k D p.1 p.2)) := by
  have hne : ∀ p ∈ F ×ˢ M, p.1 ≠ p.2 := by
    intro p hp h
    rw [mem_product] at hp
    exact disjoint_left.mp hFM hp.1 (h ▸ hp.2)
  refine chance_biUnion_ge _ _ _ _ (fun p hp => (chance_hit hk D (hne p hp)).ge) ?_
  intro p hp p' hp' hpp
  rw [chance_hit_inter hk hk D D (hne p hp) (hne p' hp'), sq]
  rw [mem_product] at hp hp'
  by_cases h1 : p.1 = p'.1
  · right
    have h2 : p.2 ≠ p'.2 := fun h => hpp (Prod.ext h1 h)
    exact ⟨fun h => disjoint_left.mp hFM hp'.1 (h ▸ hp.2), h2⟩
  · left
    exact ⟨h1, fun h => disjoint_left.mp hFM hp.1 (h ▸ hp'.2)⟩

end Gate
