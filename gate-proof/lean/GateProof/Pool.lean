/-
Research: a pool of openings with an order, and a digest shared by two gates.

**The pool** (`gate-private-choices.md` §4c). Several gates draw their opening from one pool made
of families, each family with its own nonce. The script asks that the families of successive
gates come in increasing order. No script for this was built or modelled. What is here is what
does not depend on the script:

* `pool_one_combination`: a party that knows the openings of one spend, one from each of `G`
  families in increasing order, and has to use `G` of them in increasing order of families, can
  use only the combination that was shown.
* `pool_owner_eq`: the owner's chance, when no two families accept the same difference of digests
  at a gate: the sum over the combinations the script allows of the product over the gates.
  `hit_disjoint` is what the setup has to check for that.

**The shared digest** (§4a). One branch of a later gate's first choice has no separator, so that
gate's first digest is the second digest of the gate before.

* `chance_chain_intended`: for the signatures of the construction the two gates stay independent.
* `chance_chain_le`: with any further event at each gate, the two gates together are bounded by
  the product and three more terms. The last is the smaller of the two further events' chances,
  and it is not a product. So the bound for two gates that share a digest does not follow from
  the bounds of the two gates.
-/
import GateProof.Choices

namespace Gate

open Finset
open scoped Classical

/-! ### The pool: only the combination that was shown -/

/-- **A party with one spend, at a pool with an order.** `shown i` is the opening that the spend
showed at gate `i`, and `fam` gives an opening's family. The families of the spend increase from
gate to gate, as the script asks. A later witness uses at every gate an opening that the spend
showed, and its families increase too. Then it uses, at every gate, the opening that the spend
showed at that gate. -/
theorem pool_one_combination {G : ℕ} {O : Type*} (fam : O → ℕ) (shown used : Fin G → O)
    (hshown : StrictMono (fam ∘ shown)) (hused : StrictMono (fam ∘ used))
    (hknown : ∀ i, ∃ j, used i = shown j) : used = shown := by
  choose π hπ using hknown
  have hmono : StrictMono π := by
    intro i j hij
    have h := hused hij
    simp only [Function.comp, hπ] at h
    exact hshown.lt_iff_lt.mp h
  funext i
  rw [hπ i, le_antisymm hmono.apply_le hmono.le_apply]

/-! ### The pool: the owner -/

section union

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Events of which no two can happen together add up. -/
theorem chance_biUnion_disjoint {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Finset Ω)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b)) :
    chance (s.biUnion f) = ∑ a ∈ s, chance (f a) := by
  unfold chance
  rw [card_biUnion h, Nat.cast_sum, sum_div]

end union

/-- **The owner at a pool.** Gate `g` passes with family `f` in the event `Hf g f`, and the gates
are independent. `combos` holds the ways to give every gate a family that the script allows. If
at no gate two different families can pass together, the chance that some allowed way passes at
every gate is the sum over the ways of the product over the gates. -/
theorem pool_owner_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ g, Fintype (Ω g)] [∀ g, DecidableEq (Ω g)] {F : Type*} [DecidableEq F]
    (Hf : ∀ g, F → Finset (Ω g)) (combos : Finset (ι → F))
    (hdisj : ∀ g f f', f ≠ f' → Disjoint (Hf g f) (Hf g f')) :
    chance (combos.biUnion fun c => Fintype.piFinset fun g => Hf g (c g)) =
      ∑ c ∈ combos, ∏ g, chance (Hf g (c g)) := by
  rw [chance_biUnion_disjoint]
  · exact sum_congr rfl (fun c _ => chance_pi (fun g => Hf g (c g)))
  · intro c _ c' _ hne
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hne
    rw [disjoint_left]
    intro ω h1 h2
    rw [Fintype.mem_piFinset] at h1 h2
    exact disjoint_left.mp (hdisj g _ _ hg) (h1 g) (h2 g)

variable {n : ℕ} [Fact n.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- **What the setup has to check for that.** Two families with nonces `k` and `k'` accept the
differences `D` and `D'` of `(Y - X) / k`. If no value of `Y - X` is accepted by both, the two
families cannot pass together at one pair of places. -/
theorem hit_disjoint {k k' : ZMod n} {D D' : Finset (ZMod n)} (x y : I)
    (h : Disjoint (D.image (· * k)) (D'.image (· * k'))) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    Disjoint (hit k D x y : Finset (I → ZMod n)) (hit k' D' x y) := by
  rw [disjoint_left]
  intro ω h1 h2
  simp only [hit, mem_filter, mem_univ, true_and] at h1 h2
  have ha : ω y - ω x ∈ D.image (· * k) := mem_image.mpr ⟨_, h1, by field_simp⟩
  have hb : ω y - ω x ∈ D'.image (· * k') := mem_image.mpr ⟨_, h2, by field_simp⟩
  exact disjoint_left.mp h ha hb

/-! ### A digest shared by two gates -/

/-- **The signatures of the construction, with a shared digest.** Gate one takes its digests at
the places `x` and `y`, gate two at `y` and `z`: its first digest is gate one's second. The two
events of the construction are independent all the same. -/
theorem chance_chain_intended {k k' : ZMod n} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (D D' : Finset (ZMod n)) {x y z : I} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    chance (hit k D x y ∩ hit k' D' y z : Finset (I → ZMod n)) =
      (D.card : ℚ) / n * ((D'.card : ℚ) / n) :=
  chance_hit_inter hk hk' D D' hxy hyz (Or.inl ⟨hxy, hxz⟩)

/-- **Any further event at each gate, with a shared digest.** `B1` is a further way for gate one
to pass and does not look at `z`. `B2` is one for gate two and does not look at `x`. Nothing else
is known of them. Then both gates pass with chance at most the product of the construction's two
chances, each of them times the other gate's further chance, and the smaller of the two further
chances. That last term is not a product, and without more knowledge of `B1` and `B2` it cannot
be made one: the two events may sit on the same values of the shared digest. -/
theorem chance_chain_le {k k' : ZMod n} (hk : k ≠ 0) (hk' : k' ≠ 0) (D D' : Finset (ZMod n))
    {x y z : I} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (B1 B2 : Finset (I → ZMod n))
    (hB1 : ∀ ω v, Function.update ω z v ∈ B1 ↔ ω ∈ B1)
    (hB2 : ∀ ω v, Function.update ω x v ∈ B2 ↔ ω ∈ B2) :
    chance ((hit k D x y ∪ B1) ∩ (hit k' D' y z ∪ B2)) ≤
      (D.card : ℚ) / n * ((D'.card : ℚ) / n) + (D.card : ℚ) / n * chance B2 +
        chance B1 * ((D'.card : ℚ) / n) + min (chance B1) (chance B2) := by
  have hsub : (hit k D x y ∪ B1) ∩ (hit k' D' y z ∪ B2) ⊆
      ((hit k D x y ∩ hit k' D' y z) ∪ (hit k D x y ∩ B2)) ∪
        ((hit k' D' y z ∩ B1) ∪ (B1 ∩ B2)) := by
    intro ω hω
    simp only [mem_inter, mem_union] at hω ⊢
    tauto
  have h1 := chance_chain_intended hk hk' D D' hxy hyz hxz
  have h2 : chance (hit k D x y ∩ B2) = (D.card : ℚ) / n * chance B2 := by
    rw [chance_inter_private_eq x (hit k D x y) B2 D.card hB2
      (fun ω _ => slice_hit_first hk D hxy ω), ZMod.card]
  have h3 : chance (hit k' D' y z ∩ B1) = chance B1 * ((D'.card : ℚ) / n) := by
    rw [chance_inter_private_eq z (hit k' D' y z) B1 D'.card hB1
      (fun ω _ => slice_hit_second hk' D' hyz ω), ZMod.card, mul_comm]
  have h4 : chance (B1 ∩ B2) ≤ min (chance B1) (chance B2) :=
    le_min (chance_mono inter_subset_left) (chance_mono inter_subset_right)
  calc chance ((hit k D x y ∪ B1) ∩ (hit k' D' y z ∪ B2))
      ≤ chance (((hit k D x y ∩ hit k' D' y z) ∪ (hit k D x y ∩ B2)) ∪
          ((hit k' D' y z ∩ B1) ∪ (B1 ∩ B2))) := chance_mono hsub
    _ ≤ (chance (hit k D x y ∩ hit k' D' y z) + chance (hit k D x y ∩ B2)) +
          (chance (hit k' D' y z ∩ B1) + chance (B1 ∩ B2)) :=
        (chance_union_le _ _).trans (add_le_add (chance_union_le _ _) (chance_union_le _ _))
    _ ≤ _ := by rw [h1, h2, h3]; linarith

end Gate
