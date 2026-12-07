/-
The gate lock with one pool of commitments: the bound for a party with one spend, and the owner's
count with one scalar for the pool.

`pool_cases` (`PoolLock.lean`) leaves a party that opens nothing new with one thing to do: place
the `g` openings that a spend showed at the `g` gates, each at one gate. That is a permutation.

* `pool_party_le`: **the union over the placements.** For a fixed placement the lock is a lock
  with one known opening at each gate, and `lock_chance_given` bounds it by the product of the
  gates' upper bounds. That theorem asks nothing that ties one gate to another: no hypothesis
  says that two gates have different scalars or different first numbers. So it holds for every
  placement, and the chance that some placement passes is at most `g!` times the product, where
  `B i` bounds gate `i` with every shown opening.
* `pool_party_tries`: the same for `q` tries, each with new digests.
* `pool_owner_exact`: **the owner with one scalar.** All openings have the scalar `k`, and at
  every gate they are in range and more than `2L` apart for that gate's limit. Then at a gate at
  most one opening passes with the signature of the construction, the ways to give the gates
  different openings cannot pass together, and the chance that some way passes is exactly the
  number of ways, `P (P - 1) .. (P - g + 1)`, times the product of the gates' chances
  `(4L - 4L') / n` for an exact length.
* `pool_party_intended`: the same count for the `g` shown openings: exactly `g!` times the
  product. So for the signatures of the construction the factor `g!` of `pool_party_le` is not
  slack.
* `banked_owner_le`, `banked_owner_ge`: **a pool in two banks.** The script pushes one of two
  sets of openings, as the witness chooses. Each set is apart at every gate's limit. The owner's
  chance is at most the sum of the two exact counts, and at least that sum less the count of the
  ways through the first bank whose openings at the strict gates lie in both sets, if the two
  sets together are apart at the strict gates' limit.
-/
import GateProof.PoolLock
import GateProof.Tries
import GateProof.Pool
import GateProof.Exact

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A party with one spend -/

section party

variable {Ty : Type*} [Fintype Ty]

theorem GateSetup.upper_nonneg (G : GateSetup fn) : 0 ≤ G.upper Ty := by
  unfold GateSetup.upper
  positivity

/-- **A party with one spend, at a lock with one pool.** `G i j` is gate `i` with the shown
opening `j`: that opening's scalar and first number, its second number `s0 j` in the table, and
the gate's limit. `B i` is an upper bound for gate `i` with every shown opening. The chance that
some placement of the shown openings passes every gate is at most `g!` times the product of the
`B i`, whatever the digests of the other types are. -/
theorem pool_party_le (G : ι → ι → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : ι → ZMod n) (hs0 : ∀ i j, s0 j ∈ (G i j).table) (oth : ι → Digests n Ty)
    (B : ι → ℚ) (hB : ∀ i j, (G i j).upper Ty ≤ B i) :
    chance ((univ : Finset (Equiv.Perm ι)).biUnion fun π =>
        lockPassGiven (fun i => G i (π i)) h (fun i => s0 (π i)) oth) ≤
      (Fintype.card ι).factorial * ∏ i, B i := by
  have hcard : ((univ : Finset (Equiv.Perm ι)).card : ℚ) = (Fintype.card ι).factorial := by
    rw [card_univ, Fintype.card_perm]
  rw [← hcard]
  refine chance_biUnion_le_card_mul _ _ _ (fun π _ => ?_)
  refine (lock_chance_given (fun i => G i (π i)) h h2 (fun i => s0 (π i))
    (fun i => hs0 i (π i)) oth).trans ?_
  exact prod_le_prod (fun i _ => (G i (π i)).upper_nonneg) (fun i _ => hB i (π i))

/-- **The same for `q` tries.** Each try has new digests of the opening's type at every gate.
What a try has to hit may depend on every other try. -/
theorem pool_party_tries (G : ι → ι → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : ι → ZMod n) (hs0 : ∀ i j, s0 j ∈ (G i j).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → ι → ZMod n × ZMod n) → ι → Digests n Ty)
    (B : ι → ℚ) (hB : ∀ i j, (G i j).upper Ty ≤ B i) :
    chance ((univ : Finset (Equiv.Perm ι)).biUnion fun π =>
        univ.filter (fun ω : Fin q → ι → ZMod n × ZMod n =>
          ∃ j, ω j ∈ lockPassGiven (fun i => G i (π i)) h (fun i => s0 (π i))
            (oth j (fun i => ω i.1)))) ≤
      (Fintype.card ι).factorial * (q * ∏ i, B i) := by
  have hcard : ((univ : Finset (Equiv.Perm ι)).card : ℚ) = (Fintype.card ι).factorial := by
    rw [card_univ, Fintype.card_perm]
  rw [← hcard]
  refine chance_biUnion_le_card_mul _ _ _ (fun π _ => ?_)
  refine (lock_chance_tries (fun i => G i (π i)) h h2 (fun i => s0 (π i))
    (fun i => hs0 i (π i)) q oth).trans ?_
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun i _ => (G i (π i)).upper_nonneg) (fun i _ => hB i (π i)))
    (Nat.cast_nonneg q)

end party

/-! ### The owner, with one scalar for the pool -/

section owner

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The values of `(Y - X) / k` for which the `T` of the construction with the opening `s` has a
second number above `L'` and at most `L`: a `T` of exactly the length that a gate asks. -/
noncomputable def exactDiffs (L L' : ℕ) (s : ZMod n) : Finset (ZMod n) := passAll L s \ passAll L' s

theorem card_exactDiffs {L L' : ℕ} {s : ZMod n} (hL : L' ≤ L) (h : InRange L s) :
    (exactDiffs L L' s).card = 4 * L - 4 * L' := by
  rw [exactDiffs, card_sdiff_of_subset (passAll_mono hL s), card_passAll h,
    card_passAll (h.mono hL)]

theorem exactDiffs_disjoint {L L' : ℕ} {a b : ZMod n} (ha : InRange L a) (hb : InRange L b)
    (hab : Apart L a b) : Disjoint (exactDiffs L L' a) (exactDiffs L L' b) :=
  (passAll_disjoint_of_apart ha hb hab).mono sdiff_subset sdiff_subset

/-- **The owner at a pool with one scalar: the count is exact.** `S` holds the second numbers of
the pool's openings, all with the scalar `k`. At every gate `g` they are in range and more than
`2L` apart for that gate's limit `L g`. A way is a choice of a different opening for every gate.
The chance that some way passes at every gate, with a `T` of exactly each gate's length, is the
number of ways times the product of the gates' chances. Every gate takes its two digests at
places of its own. -/
theorem pool_owner_exact {k : ZMod n} (hk : k ≠ 0) (S : Finset (ZMod n)) (L L' : ι → ℕ)
    (hL : ∀ g, L' g ≤ L g) (hrange : ∀ g, ∀ s ∈ S, InRange (L g) s)
    (hapart : ∀ g, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Apart (L g) a b) {x y : I} (hxy : x ≠ y) :
    chance ((univ : Finset (ι ↪ {s // s ∈ S})).biUnion fun σ =>
        Fintype.piFinset fun g => hit k (exactDiffs (L g) (L' g) (σ g).1) x y) =
      (S.card.descFactorial (Fintype.card ι) : ℕ) * ∏ g, ((4 * L g - 4 * L' g : ℕ) : ℚ) / n := by
  rw [chance_biUnion_disjoint]
  · have hterm : ∀ σ : ι ↪ {s // s ∈ S},
        chance (Fintype.piFinset fun g => hit k (exactDiffs (L g) (L' g) (σ g).1) x y :
          Finset (ι → I → ZMod n)) = ∏ g, ((4 * L g - 4 * L' g : ℕ) : ℚ) / n := by
      intro σ
      rw [chance_pi (Ω := fun _ => I → ZMod n)]
      refine prod_congr rfl (fun g _ => ?_)
      rw [chance_hit hk _ hxy, card_exactDiffs (hL g) (hrange g _ (σ g).2)]
    rw [sum_congr rfl (fun σ _ => hterm σ), sum_const, card_univ, Fintype.card_embedding_eq,
      Fintype.card_coe, nsmul_eq_mul]
  · intro σ _ σ' _ hne
    obtain ⟨g, hg⟩ : ∃ g, σ g ≠ σ' g := by
      by_contra hcon
      push_neg at hcon
      exact hne (DFunLike.ext _ _ hcon)
    rw [disjoint_left]
    intro ω h1 h2
    rw [Fintype.mem_piFinset] at h1 h2
    have hd := exactDiffs_disjoint (L' := L' g) (hrange g _ (σ g).2) (hrange g _ (σ' g).2)
      (hapart g _ (σ g).2 _ (σ' g).2 (fun e => hg (Subtype.ext e)))
    have a1 := h1 g
    have a2 := h2 g
    simp only [hit, mem_filter, mem_univ, true_and] at a1 a2
    exact disjoint_left.mp hd a1 a2

/-- **The shown openings, with one scalar.** When there are as many openings as gates, the count
is `g!` times the product: for the signatures of the construction, a party that places the `g`
shown openings passes with exactly that chance. -/
theorem pool_party_intended {k : ZMod n} (hk : k ≠ 0) (S : Finset (ZMod n)) (L L' : ι → ℕ)
    (hL : ∀ g, L' g ≤ L g) (hrange : ∀ g, ∀ s ∈ S, InRange (L g) s)
    (hapart : ∀ g, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Apart (L g) a b) {x y : I} (hxy : x ≠ y)
    (hS : S.card = Fintype.card ι) :
    chance ((univ : Finset (ι ↪ {s // s ∈ S})).biUnion fun σ =>
        Fintype.piFinset fun g => hit k (exactDiffs (L g) (L' g) (σ g).1) x y) =
      ((Fintype.card ι).factorial : ℕ) * ∏ g, ((4 * L g - 4 * L' g : ℕ) : ℚ) / n := by
  rw [pool_owner_exact hk S L L' hL hrange hapart hxy, hS, Nat.descFactorial_self]

/-! ### A pool in two banks -/

/-- The event that some choice of a different opening of `S` for every gate passes. -/
noncomputable def poolPass (k : ZMod n) (S : Finset (ZMod n)) (L L' : ι → ℕ) (x y : I) :
    Finset (ι → I → ZMod n) :=
  (univ : Finset (ι ↪ {s // s ∈ S})).biUnion fun σ =>
    Fintype.piFinset fun g => hit k (exactDiffs (L g) (L' g) (σ g).1) x y

/-- Two openings that both pass at one gate, in range and apart unless equal, are the same. -/
theorem exact_unique {k : ZMod n} {L L' : ℕ} {a b : ZMod n} {x y : I} {ω : I → ZMod n}
    (ha : InRange L a) (hb : InRange L b) (hab : a ≠ b → Apart L a b)
    (h1 : ω ∈ hit k (exactDiffs L L' a) x y) (h2 : ω ∈ hit k (exactDiffs L L' b) x y) : a = b := by
  by_contra hne
  have hd := exactDiffs_disjoint (L' := L') ha hb (hab hne)
  simp only [hit, mem_filter, mem_univ, true_and] at h1 h2
  exact disjoint_left.mp hd h1 h2

/-- **Two banks, the upper bound.** The script pushes the openings `SA` or the openings `SB`, as
the witness chooses. Each of the two sets has one scalar and is in range and apart at every
gate's limit. The chance that the owner finds a spend through one bank or the other is at most
the sum of the two exact counts. -/
theorem banked_owner_le {k : ZMod n} (hk : k ≠ 0) (SA SB : Finset (ZMod n)) (L L' : ι → ℕ)
    (hL : ∀ g, L' g ≤ L g)
    (hrA : ∀ g, ∀ s ∈ SA, InRange (L g) s)
    (haA : ∀ g, ∀ a ∈ SA, ∀ b ∈ SA, a ≠ b → Apart (L g) a b)
    (hrB : ∀ g, ∀ s ∈ SB, InRange (L g) s)
    (haB : ∀ g, ∀ a ∈ SB, ∀ b ∈ SB, a ≠ b → Apart (L g) a b) {x y : I} (hxy : x ≠ y) :
    chance (poolPass k SA L L' x y ∪ poolPass k SB L L' x y) ≤
      ((SA.card.descFactorial (Fintype.card ι) + SB.card.descFactorial (Fintype.card ι) : ℕ) : ℚ) *
        ∏ g, ((4 * L g - 4 * L' g : ℕ) : ℚ) / n := by
  refine (chance_union_le _ _).trans (le_of_eq ?_)
  unfold poolPass
  rw [pool_owner_exact hk SA L L' hL hrA haA hxy, pool_owner_exact hk SB L L' hL hrB haB hxy]
  push_cast
  ring

/-- **Two banks, the lower bound.** `T` holds gates at whose limit the openings of both banks
together are apart: the strict gates. If the owner can pass through both banks at once, the two
ways agree at every gate of `T`, so the way through the first bank has an opening of both sets at
those gates. The chance of one bank or the other is therefore at least the sum of the two exact
counts less the count of the ways through the first bank that have common openings at the gates
of `T`. -/
theorem banked_owner_ge {k : ZMod n} (hk : k ≠ 0) (SA SB : Finset (ZMod n)) (L L' : ι → ℕ)
    (hL : ∀ g, L' g ≤ L g)
    (hrA : ∀ g, ∀ s ∈ SA, InRange (L g) s)
    (haA : ∀ g, ∀ a ∈ SA, ∀ b ∈ SA, a ≠ b → Apart (L g) a b)
    (hrB : ∀ g, ∀ s ∈ SB, InRange (L g) s)
    (haB : ∀ g, ∀ a ∈ SB, ∀ b ∈ SB, a ≠ b → Apart (L g) a b)
    (T : Finset ι)
    (haT : ∀ g ∈ T, ∀ a ∈ SA, ∀ b ∈ SB, a ≠ b → Apart (L g) a b) {x y : I} (hxy : x ≠ y) :
    ((SA.card.descFactorial (Fintype.card ι) + SB.card.descFactorial (Fintype.card ι) : ℕ) : ℚ) *
        (∏ g, ((4 * L g - 4 * L' g : ℕ) : ℚ) / n) -
      ((univ.filter fun σ : ι ↪ {s // s ∈ SA} => ∀ g ∈ T, (σ g).1 ∈ SB).card : ℚ) *
        (∏ g, ((4 * L g - 4 * L' g : ℕ) : ℚ) / n) ≤
      chance (poolPass k SA L L' x y ∪ poolPass k SB L L' x y) := by
  set P : ℚ := ∏ g, ((4 * L g - 4 * L' g : ℕ) : ℚ) / n with hP
  have hterm : ∀ σ : ι ↪ {s // s ∈ SA},
      chance (Fintype.piFinset fun g => hit k (exactDiffs (L g) (L' g) (σ g).1) x y :
        Finset (ι → I → ZMod n)) = P := by
    intro σ
    rw [chance_pi (Ω := fun _ => I → ZMod n)]
    refine prod_congr rfl (fun g _ => ?_)
    rw [chance_hit hk _ hxy, card_exactDiffs (hL g) (hrA g _ (σ g).2)]
  -- both banks at once: the way through the first bank is common at the gates of T
  have hsub : poolPass k SA L L' x y ∩ poolPass k SB L L' x y ⊆
      (univ.filter fun σ : ι ↪ {s // s ∈ SA} => ∀ g ∈ T, (σ g).1 ∈ SB).biUnion fun σ =>
        Fintype.piFinset fun g => hit k (exactDiffs (L g) (L' g) (σ g).1) x y := by
    intro ω hω
    rw [mem_inter] at hω
    unfold poolPass at hω
    obtain ⟨σ, -, h1⟩ := mem_biUnion.mp hω.1
    obtain ⟨τ, -, h2⟩ := mem_biUnion.mp hω.2
    rw [Fintype.mem_piFinset] at h1 h2
    refine mem_biUnion.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, fun g hg => ?_⟩,
      Fintype.mem_piFinset.mpr h1⟩
    have e := exact_unique (hrA g _ (σ g).2) (hrB g _ (τ g).2)
      (haT g hg _ (σ g).2 _ (τ g).2) (h1 g) (h2 g)
    rw [e]
    exact (τ g).2
  have hinter : chance (poolPass k SA L L' x y ∩ poolPass k SB L L' x y) ≤
      ((univ.filter fun σ : ι ↪ {s // s ∈ SA} => ∀ g ∈ T, (σ g).1 ∈ SB).card : ℚ) * P :=
    (chance_mono hsub).trans
      (chance_biUnion_le_card_mul _ _ P (fun σ _ => (hterm σ).le))
  rw [chance_union_eq]
  have eA : chance (poolPass k SA L L' x y) =
      (SA.card.descFactorial (Fintype.card ι) : ℕ) * P :=
    pool_owner_exact hk SA L L' hL hrA haA hxy
  have eB : chance (poolPass k SB L L' x y) =
      (SB.card.descFactorial (Fintype.card ι) : ℕ) * P :=
    pool_owner_exact hk SB L L' hL hrB haB hxy
  rw [eA, eB]
  push_cast
  linarith

end owner

end Gate
