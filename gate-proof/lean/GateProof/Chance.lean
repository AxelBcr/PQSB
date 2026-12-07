/-
From a count to a chance.

Assumption A1 of the brief says that the digests of a transaction behave as independent, uniformly
distributed numbers below `n`. Here that is a definition: an outcome is drawn uniformly from a
finite type `Ω`, and `chance E` is the share of `Ω` that the event `E` takes. For one gate the
outcome is a transaction's digests, a pair `(X, Y)` for every signature type. The theorems of this
file are then about that share and need no further assumption. Whether real digests are such a
draw is A1, and stays outside.
-/
import GateProof.Strict

namespace Gate

open Finset
open scoped Classical

/-! ### The chance of an event under a uniform draw -/

/-- The chance of the event `E` when the outcome is drawn uniformly from `Ω`. -/
noncomputable def chance {Ω : Type*} [Fintype Ω] (E : Finset Ω) : ℚ :=
  (E.card : ℚ) / (Fintype.card Ω : ℚ)

section chance

variable {Ω : Type*} [Fintype Ω]

theorem chance_nonneg (E : Finset Ω) : 0 ≤ chance E := by
  unfold chance; positivity

theorem chance_mono {E F : Finset Ω} (h : E ⊆ F) : chance E ≤ chance F := by
  unfold chance
  gcongr

theorem chance_le_of_card_le {E : Finset Ω} {c : ℕ} (h : E.card ≤ c) :
    chance E ≤ (c : ℚ) / (Fintype.card Ω : ℚ) := by
  unfold chance
  gcongr

/-- The union bound. -/
theorem chance_union_le [DecidableEq Ω] (E F : Finset Ω) : chance (E ∪ F) ≤ chance E + chance F := by
  unfold chance
  rw [← add_div]
  gcongr
  exact_mod_cast card_union_le E F

/-- The union bound for a family of events. -/
theorem chance_biUnion_le [DecidableEq Ω] {ι : Type*} (s : Finset ι) (f : ι → Finset Ω) :
    chance (s.biUnion f) ≤ ∑ i ∈ s, chance (f i) := by
  unfold chance
  rw [← sum_div]
  gcongr
  exact_mod_cast card_biUnion_le

/-- The union bound for a family of events with a common bound. -/
theorem chance_biUnion_le_card_mul [DecidableEq Ω] {ι : Type*} (s : Finset ι) (f : ι → Finset Ω) (c : ℚ)
    (h : ∀ i ∈ s, chance (f i) ≤ c) : chance (s.biUnion f) ≤ s.card * c := by
  refine (chance_biUnion_le s f).trans ((sum_le_sum h).trans ?_)
  rw [sum_const, nsmul_eq_mul]

/-- An event that looks at one part of the outcome has the chance of that part. `e` splits the
outcome into the part `A` and a rest `R`. -/
theorem chance_part {A R : Type*} [Fintype A] [Fintype R] [Nonempty R] (e : Ω ≃ A × R)
    (S : Finset A) : chance (univ.filter (fun ω => (e ω).1 ∈ S)) = chance S := by
  have hset : univ.filter (fun ω => (e ω).1 ∈ S) = (S ×ˢ (univ : Finset R)).map e.symm.toEmbedding := by
    ext ω
    rw [mem_map_equiv]
    simp
  have hR : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold chance
  rw [hset, card_map, card_product, card_univ, Fintype.card_congr e, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_right _ _ hR]

/-- Independent parts multiply: an event that asks one thing of each coordinate of a tuple has the
product of the chances. -/
theorem chance_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (E : ∀ i, Finset (Ω i)) : chance (Fintype.piFinset E) = ∏ i, chance (E i) := by
  unfold chance
  rw [Fintype.card_piFinset, Fintype.card_pi, prod_div_distrib]
  push_cast
  rfl

/-- Bounds on each coordinate give bounds on the product. -/
theorem chance_pi_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (E : ∀ i, Finset (Ω i)) (lo hi : ι → ℚ) (hlo : ∀ i, 0 ≤ lo i)
    (h : ∀ i, lo i ≤ chance (E i) ∧ chance (E i) ≤ hi i) :
    ∏ i, lo i ≤ chance (Fintype.piFinset E) ∧ chance (Fintype.piFinset E) ≤ ∏ i, hi i := by
  rw [chance_pi]
  exact ⟨prod_le_prod (fun i _ => hlo i) (fun i _ => (h i).1),
    prod_le_prod (fun i _ => chance_nonneg _) (fun i _ => (h i).2)⟩

end chance

/-! ### One gate -/

variable {n : ℕ} [Fact n.Prime]

/-- The chance of a set of pairs of digests is its size over `n^2`. -/
theorem chance_pairs (S : Finset (ZMod n × ZMod n)) : chance S = (S.card : ℚ) / (n : ℚ) ^ 2 := by
  unfold chance
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  rw [sq]

/-- The chance of a set of two pairs of digests is its size over `n^4`. -/
theorem chance_two_pairs (S : Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n))) :
    chance S = (S.card : ℚ) / (n : ℚ) ^ 4 := by
  unfold chance
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
  push_cast
  ring

section profile

variable {Ty : Type*} [Fintype Ty]

/-- The digests of a transaction for one gate: a pair `(X, Y)` for every signature type. Under A1
this is the outcome of a uniform draw. -/
abbrev Digests (n : ℕ) (Ty : Type*) := Ty → ZMod n × ZMod n

/-- The transactions, as their digests, for which some signature in `W` passes the gate with the
opening `(r0, s0)`: of any type, with any keys. `h` is the type of the opening. -/
noncomputable def txPass (fn : ZMod n → ZMod n) (r0 s0 : ZMod n) (W : Finset (ZMod n × ZMod n))
    (h : Ty) : Finset (Digests n Ty) :=
  univ.filter (fun dig => ∃ τ A B r s, (r, s) ∈ W ∧
    Checks fn r0 s0 (dig h).1 (dig h).2 (dig τ).1 (dig τ).2 A B r s)

/-- The transactions whose digests for the type `h` are in `S`. -/
noncomputable def atType (h : Ty) (S : Finset (ZMod n × ZMod n)) : Finset (Digests n Ty) :=
  univ.filter (fun dig => dig h ∈ S)

/-- The transactions whose digests for the types `h` and `τ` are in `S`. -/
noncomputable def atTwoTypes (h τ : Ty) (S : Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n))) :
    Finset (Digests n Ty) :=
  univ.filter (fun dig => (dig h, dig τ) ∈ S)

/-- The transactions whose digests for `h` and for some other type are in `S`. -/
noncomputable def atOtherTypes (h : Ty) (S : Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n))) :
    Finset (Digests n Ty) :=
  (univ.erase h).biUnion (fun τ => atTwoTypes h τ S)

/-- An event on the digests of the type `h` has the chance of the set of pairs. -/
theorem chance_at (h : Ty) (S : Finset (ZMod n × ZMod n)) :
    chance (atType h S : Finset (Digests n Ty)) = chance S := by
  have key := chance_part (Equiv.funSplitAt h (ZMod n × ZMod n)) S
  unfold atType
  convert key using 2
  ext dig
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

/-- An event on the digests of two types has the chance of the set of two pairs. -/
theorem chance_at_two {h τ : Ty} (hτ : τ ≠ h)
    (S : Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n))) :
    chance (atTwoTypes h τ S : Finset (Digests n Ty)) = chance S := by
  have key := chance_part ((Equiv.funSplitAt h (ZMod n × ZMod n)).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt (⟨τ, hτ⟩ : {j // j ≠ h})
      (ZMod n × ZMod n))).trans (Equiv.prodAssoc _ _ _).symm)) S
  unfold atTwoTypes
  convert key using 2
  ext dig
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

/-- The chance of the `T` of the construction: `4L / n`. -/
theorem chance_intended {k s0 : ZMod n} {L : ℕ} (hk : k ≠ 0) (hrange : InRange L s0) :
    chance (intendedPairs L k s0) = (4 * L : ℚ) / n := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : n.Prime).ne_zero
  rw [chance_pairs, card_intendedPairs hk hrange]
  push_cast
  field_simp

/-- The chance of the other signatures of the type of `H`. -/
theorem chance_otherPairs_le (fn : ZMod n → ZMod n) {r0 : ZMod n} (hr0 : r0 ≠ 0) (s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) :
    chance (otherPairs fn r0 s0 k W) ≤
      (4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 : ℕ) / (n : ℚ) ^ 2 := by
  rw [chance_pairs]
  gcongr
  exact_mod_cast card_otherPairs_le fn hr0 s0 k W

/-- The chance of a signature of one other type. -/
theorem chance_otherTypeTuples_le (fn : ZMod n → ZMod n) (r0 s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) :
    chance (otherTypeTuples fn r0 s0 k W) ≤ (4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2 := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : n.Prime).ne_zero
  rw [chance_two_pairs]
  have hc : ((otherTypeTuples fn r0 s0 k W).card : ℚ) ≤
      (n : ℚ) ^ 2 * (4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) := by
    exact_mod_cast card_otherTypeTuples_le fn r0 s0 k W
  calc ((otherTypeTuples fn r0 s0 k W).card : ℚ) / (n : ℚ) ^ 4
      ≤ ((n : ℚ) ^ 2 * (4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ)) / (n : ℚ) ^ 4 := by gcongr
    _ = (4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2 := by field_simp

/-- The three events that cover a passing transaction. -/
theorem txPass_subset {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)} (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) :
    txPass fn r0 s0 W h ⊆
      (atType h (intendedPairs L k s0) ∪ atType h (otherPairs fn r0 s0 k W)) ∪
        atOtherTypes h (otherTypeTuples fn r0 s0 k W) := by
  intro dig hdig
  rw [txPass, mem_filter] at hdig
  simp only [atType, atOtherTypes, atTwoTypes, mem_union, mem_filter, mem_biUnion, mem_erase,
    mem_univ, true_and, and_true]
  rcases gate_transaction dig h h2 hk hr0 hs0 hpair hrange hW hdig.2 with h' | h' | ⟨τ, hτ, h'⟩
  · exact Or.inl (Or.inl h')
  · exact Or.inl (Or.inr h')
  · exact Or.inr ⟨τ, hτ, h'⟩

/-- The chance that a signature of some other type passes: the bound for one type, times the
number of other types. -/
theorem chance_otherTypes_le (fn : ZMod n → ZMod n) (r0 s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) (h : Ty) :
    chance (atOtherTypes h (otherTypeTuples fn r0 s0 k W) : Finset (Digests n Ty)) ≤
      (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2) := by
  unfold atOtherTypes
  refine (chance_biUnion_le_card_mul _ _ ((4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2)
    (fun τ hτ => ?_)).trans (le_of_eq ?_)
  · rw [chance_at_two (ne_of_mem_erase hτ)]
    exact chance_otherTypeTuples_le fn r0 s0 k W
  · rw [card_erase_of_mem (mem_univ h), card_univ]

/-- **The chance that a transaction passes a gate, one opening, one digest `X`.** Under A1 it is at
least `4L / n`, the chance of the `T` of the construction, and at most that plus the bound on the
other signatures of the type of `H` plus, for each other type, the bound on signatures of that
type. -/
theorem gate_chance {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)} (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hneg : ∀ N, fn (-N) = fn N) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) :
    (4 * L : ℚ) / n ≤ chance (txPass fn r0 s0 W h) ∧
    chance (txPass fn r0 s0 W h) ≤ (4 * L : ℚ) / n
      + (4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 : ℕ) / (n : ℚ) ^ 2
      + (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2) := by
  have hfk : fn k = r0 := (hpair k hk).mpr (Or.inl rfl)
  constructor
  · rw [← chance_intended hk hrange, ← chance_at h]
    refine chance_mono (fun dig hdig => ?_)
    rw [atType, mem_filter] at hdig
    rw [txPass, mem_filter]
    exact ⟨mem_univ _, gate_transaction_intended dig h hk hr0 hs0 hfk hneg hW hdig.2⟩
  · have h12 : chance (atType h (intendedPairs L k s0) ∪ atType h (otherPairs fn r0 s0 k W) :
          Finset (Digests n Ty)) ≤ (4 * L : ℚ) / n +
          (4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 : ℕ) / (n : ℚ) ^ 2 := by
      refine (chance_union_le _ _).trans ?_
      rw [chance_at, chance_at, chance_intended hk hrange]
      exact add_le_add_left (chance_otherPairs_le fn hr0 s0 k W) _
    exact (chance_mono (txPass_subset h h2 hk hr0 hs0 hpair hrange hW)).trans
      ((chance_union_le _ _).trans (add_le_add h12 (chance_otherTypes_le fn r0 s0 k W h)))

/-! ### A gate with two digests `X`

The gate of `gate-argument.md` §3 lets the spender choose between two `OP_CODESEPARATOR`, and so
between two digests `X`. A transaction then gives `(Xa, Xb, Y)` for every type. -/

/-- The digests of a transaction for a gate with two digests `X`: `(Xa, Xb, Y)` for every type. -/
abbrev Digests2 (n : ℕ) (Ty : Type*) := Ty → ZMod n × ZMod n × ZMod n

/-- What the gate sees when the spender takes the first `X`. -/
def viewA (d : Digests2 n Ty) : Digests n Ty := fun τ => ((d τ).1, (d τ).2.2)

/-- What the gate sees when the spender takes the second `X`. -/
def viewB (d : Digests2 n Ty) : Digests n Ty := fun τ => ((d τ).2.1, (d τ).2.2)

/-- The digests split into what the first choice sees and the other `X`. -/
def splitA : Digests2 n Ty ≃ Digests n Ty × (Ty → ZMod n) where
  toFun d := (viewA d, fun τ => (d τ).2.1)
  invFun p := fun τ => ((p.1 τ).1, (p.2 τ, (p.1 τ).2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The digests split into what the second choice sees and the other `X`. -/
def splitB : Digests2 n Ty ≃ Digests n Ty × (Ty → ZMod n) where
  toFun d := (viewB d, fun τ => (d τ).1)
  invFun p := fun τ => (p.2 τ, ((p.1 τ).1, (p.1 τ).2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The transactions for which the first choice of `X` gives digests in `E`. -/
noncomputable def viaA (E : Finset (Digests n Ty)) : Finset (Digests2 n Ty) :=
  univ.filter (fun d => viewA d ∈ E)

/-- The transactions for which the second choice of `X` gives digests in `E`. -/
noncomputable def viaB (E : Finset (Digests n Ty)) : Finset (Digests2 n Ty) :=
  univ.filter (fun d => viewB d ∈ E)

theorem chance_viaA (E : Finset (Digests n Ty)) : chance (viaA E) = chance E := by
  have key := chance_part (splitA (n := n) (Ty := Ty)) E
  unfold viaA
  convert key using 2
  ext d
  simp [splitA]

theorem chance_viaB (E : Finset (Digests n Ty)) : chance (viaB E) = chance E := by
  have key := chance_part (splitB (n := n) (Ty := Ty)) E
  unfold viaB
  convert key using 2
  ext d
  simp [splitB]

/-- The transactions that pass a gate with two digests `X`: some signature within the limit passes
with the first choice of `X` or with the second. -/
noncomputable def txPass2 (fn : ZMod n → ZMod n) (r0 s0 : ZMod n) (W : Finset (ZMod n × ZMod n))
    (h : Ty) : Finset (Digests2 n Ty) :=
  viaA (txPass fn r0 s0 W h) ∪ viaB (txPass fn r0 s0 W h)

/-- **The chance with two digests `X`.** At least the chance with one, and at most twice its
upper bound. The lower bound is not the best: under A1 the `T` of the construction alone has
chance `1 - (1 - 4L / n)^2`, which is not proved here. -/
theorem gate_chance_two_digests {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)} (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hneg : ∀ N, fn (-N) = fn N) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) :
    (4 * L : ℚ) / n ≤ chance (txPass2 fn r0 s0 W h) ∧
    chance (txPass2 fn r0 s0 W h) ≤ 2 * ((4 * L : ℚ) / n
      + (4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 : ℕ) / (n : ℚ) ^ 2
      + (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2)) := by
  obtain ⟨hlo, hhi⟩ := gate_chance (Ty := Ty) h h2 hk hr0 hs0 hpair hneg hrange hW
  constructor
  · refine hlo.trans ?_
    rw [← chance_viaA (txPass fn r0 s0 W h)]
    exact chance_mono subset_union_left
  · refine (chance_union_le _ _).trans ?_
    rw [chance_viaA, chance_viaB, two_mul]
    exact add_le_add hhi hhi

end profile

end Gate
