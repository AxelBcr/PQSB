/-
A gate that asks for an exact length.

`gate-private-choices.md` §4a, added there on 29 November 2026: the gate tests that `T` has
exactly `cap` bytes, with `OP_SIZE <cap> OP_EQUALVERIFY`, where it tested "at most `cap`".
`XGate.lean` has that test in the model of the script. This file has what it does to the counts.

* For a party with one spend nothing changes: a signature of exactly `cap` bytes is one of at
  most `cap` bytes (`exactSigs_subset`), so every accepted witness was accepted before and the
  upper bounds stand as they are.
* The owner loses the signatures that are shorter. With `L` the bound for `cap` bytes and `L'`
  the bound for one byte less, an opening passes for `4 (L - L')` differences in place of `4L`
  (`GateSetup.card_diffsExact`), and in those the construction's signature has exactly the length
  (`hitsOn_exact_passes`).
* `hitsOn_firsts_eq`, `hitsOn_pairs_ge`, `hitsOn_le`, `lock_hitsOn`: the owner's bounds of
  `Choices.lean` for any set of differences, and so for these.
-/
import GateProof.Schedule

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n}

/-! ### Signatures of exactly `cap` bytes -/

/-- The signatures of exactly `cap` bytes. -/
noncomputable def exactSigs (cap : ℕ) : Finset (ZMod n × ZMod n) :=
  univ.filter (fun w => w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ sigLen w.1.val w.2.val = cap)

/-- They are among the signatures of at most `cap` bytes. So an event that asks for a signature
in `exactSigs cap` is inside the one that asks for one in `shortSigs cap`, and every upper bound
for the second holds for the first. -/
theorem exactSigs_subset (cap : ℕ) :
    (exactSigs cap : Finset (ZMod n × ZMod n)) ⊆ shortSigs cap := by
  intro w hw
  simp only [exactSigs, shortSigs, mem_filter, mem_univ, true_and] at hw ⊢
  exact ⟨hw.1, hw.2.1, hw.2.2.le⟩

/-- With a first number of 30 bytes, a signature has exactly `cap` bytes when its second number
is above the bound for `cap - 1` bytes and at most the bound for `cap`. -/
theorem exactSigs_r0 {r0 : ZMod n} {cap : ℕ} (hr : derIntLen r0.val = 30) (hcap : 39 ≤ cap)
    (s : ZMod n) (hs : s ≠ 0) :
    (r0, s) ∈ exactSigs cap ↔ lenBound (cap - 1) < s.val ∧ s.val ≤ lenBound cap := by
  simp only [exactSigs, mem_filter, mem_univ, true_and]
  have h1 := sigLen_le_iff (s := s.val) hr (show 38 ≤ cap by omega)
  have h2 := sigLen_le_iff (s := s.val) hr (show 38 ≤ cap - 1 by omega)
  constructor
  · rintro ⟨-, -, h⟩
    exact ⟨by rw [← not_le, ← h2]; omega, h1.mp h.le⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨ne_zero_of_len hr, hs, ?_⟩
    have := h1.mpr hhi
    have : ¬sigLen r0.val s.val ≤ cap - 1 := fun h => absurd (h2.mp h) (by omega)
    omega

/-! ### The differences for which an opening passes with an exact length -/

theorem passAll_mono {L' L : ℕ} (h : L' ≤ L) (s0 : ZMod n) : passAll L' s0 ⊆ passAll L s0 := by
  intro d hd
  rw [mem_passAll] at hd ⊢
  obtain ⟨e, he, hne, hnear⟩ := hd
  exact ⟨e, he, hne, hnear.imp (fun h' => h'.trans h) (fun h' => h'.trans h)⟩

/-- The values of `(Y - X) / k` for which some opening of the table gives a signature of the
construction that is within the limit `L` and not within the smaller limit `L'`. -/
noncomputable def GateSetup.diffsExact (G : GateSetup fn) (L' : ℕ) : Finset (ZMod n) :=
  G.diffs \ G.table.biUnion (passAll L')

/-- There are `m · 4L - m · 4L'` of them. -/
theorem GateSetup.card_diffsExact (G : GateSetup fn) {L' : ℕ} (hL : L' ≤ G.L) :
    (G.diffsExact L').card = G.table.card * (4 * G.L) - G.table.card * (4 * L') := by
  have hsub : G.table.biUnion (passAll L') ⊆ G.diffs :=
    biUnion_mono (fun s0 _ => passAll_mono hL s0)
  rw [GateSetup.diffsExact, card_sdiff_of_subset hsub, G.card_diffs,
    card_table G.table (fun a ha => (G.range a ha).mono hL)
      (fun a ha b hb hab => (G.apart a ha b hb hab).mono hL)]

section gate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The owner's event for a set `D` of differences: for some first place and some second place,
the difference of the digests, over `k`, is in `D`. -/
noncomputable def ChoiceGate.hitsOn (C : ChoiceGate fn I) (D : Finset (ZMod n)) :
    Finset (I → ZMod n) :=
  (C.firsts ×ˢ C.seconds).biUnion (fun p => hit C.setup.k D p.1 p.2)

theorem ChoiceGate.ownerHit_eq_hitsOn (C : ChoiceGate fn I) : C.ownerHit = C.hitsOn C.setup.diffs :=
  rfl

/-- **With an exact length the gate passes in the owner's event.** `W'` holds the signatures of
exactly the gate's length: with first number `r0`, those whose second number is above `L'` and at
most `L`. In the owner's event for the differences of `diffsExact`, some signature of `W'` passes
the four checks. -/
theorem hitsOn_exact_passes (C : ChoiceGate fn I) (hneg : ∀ N, fn (-N) = fn N) {L' : ℕ}
    {W' : Finset (ZMod n × ZMod n)}
    (hW' : ∀ s, s ≠ 0 → ((C.setup.r0, s) ∈ W' ↔ L' < s.val ∧ s.val ≤ C.setup.L))
    {ω : I → ZMod n} (hω : ω ∈ C.hitsOn (C.setup.diffsExact L')) :
    ∃ x ∈ C.firsts, ∃ y ∈ C.seconds, ∃ s0 ∈ C.setup.table,
      GatePass fn C.setup.r0 s0 W' (ω x) (ω y) := by
  simp only [ChoiceGate.hitsOn, mem_biUnion, mem_product, hit, mem_filter, mem_univ, true_and,
    GateSetup.diffsExact, GateSetup.diffs, mem_sdiff, not_exists, not_and] at hω
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨s0, hs0, hd⟩, hnot⟩ := hω
  have hfk : fn C.setup.k = C.setup.r0 := (C.setup.pair _ C.setup.k_ne).mpr (Or.inl rfl)
  refine ⟨x, hx, y, hy, s0, hs0, ?_⟩
  have hnot' := hnot s0 hs0
  rw [mem_passAll] at hd hnot'
  obtain ⟨e, he, ht, hnear⟩ := hd
  have own := owner_passes C.setup.k_ne C.setup.r0_ne (C.setup.range s0 hs0).ne_zero hfk hneg he
    (ω x) (ω y) ht
  have hfar : ¬Near L' (e * s0 + (ω y - ω x) / C.setup.k) := fun h => hnot' ⟨e, he, ht, h⟩
  have hfar' : L' < (e * s0 + (ω y - ω x) / C.setup.k).val ∧
      L' < n - (e * s0 + (ω y - ω x) / C.setup.k).val := by
    unfold Near at hfar
    omega
  rcases hnear with h | h
  · exact ⟨_, _, C.setup.r0, _, (hW' _ ht).mpr ⟨hfar'.1, h⟩, own.1⟩
  · refine ⟨_, _, C.setup.r0, _, (hW' _ (neg_ne_zero.mpr ht)).mpr ?_, own.2⟩
    change L' < (-tScalar e s0 C.setup.k (ω x) (ω y)).val ∧
      (-tScalar e s0 C.setup.k (ω x) (ω y)).val ≤ C.setup.L
    rw [ZMod.neg_val, if_neg (show tScalar e s0 C.setup.k (ω x) (ω y) ≠ 0 from ht)]
    exact ⟨hfar'.2, h⟩

/-- One second place and `a` first places: exactly `1 - (1 - #D / n)^a`. -/
theorem hitsOn_firsts_eq (C : ChoiceGate fn I) (D : Finset (ZMod n)) {y : I}
    (hM : C.seconds = {y}) :
    chance (C.hitsOn D) = 1 - (1 - (D.card : ℚ) / n) ^ C.firsts.card := by
  have hy : y ∉ C.firsts := fun h => disjoint_left.mp C.disj h (by rw [hM]; exact mem_singleton_self y)
  have : C.hitsOn D = C.firsts.biUnion (fun x => hit C.setup.k D x y) := by
    ext ω
    simp [ChoiceGate.hitsOn, hM]
  rw [this, chance_firsts C.setup.k_ne D y _ hy]

/-- `a` first and `c` second places: at least `a c q - choose (a c) 2 q^2`, with `q = #D / n`. -/
theorem hitsOn_pairs_ge (C : ChoiceGate fn I) (D : Finset (ZMod n)) :
    ((C.firsts.card * C.seconds.card : ℕ) : ℚ) * ((D.card : ℚ) / n) -
        ((C.firsts.card * C.seconds.card).choose 2 : ℕ) * ((D.card : ℚ) / n) ^ 2 ≤
      chance (C.hitsOn D) := by
  have h := chance_pairs_ge C.setup.k_ne D C.firsts C.seconds C.disj
  rwa [card_product] at h

/-- At most `a c q`. -/
theorem hitsOn_le (C : ChoiceGate fn I) (D : Finset (ZMod n)) :
    chance (C.hitsOn D) ≤ ((C.firsts.card * C.seconds.card : ℕ) : ℚ) * ((D.card : ℚ) / n) := by
  have h := chance_biUnion_le_card_mul (C.firsts ×ˢ C.seconds)
    (fun p => hit C.setup.k D p.1 p.2) ((D.card : ℚ) / n) (fun p hp => by
      rw [mem_product] at hp
      have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp C.disj hp.1 (h ▸ hp.2)
      rw [chance_hit C.setup.k_ne _ hne])
  rwa [card_product] at h

end gate

/-- **A lock of gates that ask for exact lengths.** With a set of differences for every gate, the
gates multiply. So the owner's chance at a lock is the product of the gates' chances, each of
which the three bounds above hold for. -/
theorem lock_hitsOn {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Type*} [∀ g, Fintype (I g)]
    [∀ g, DecidableEq (I g)] (C : ∀ g, ChoiceGate fn (I g)) (D : ι → Finset (ZMod n)) :
    chance (Fintype.piFinset (fun g => (C g).hitsOn (D g))) = ∏ g, chance ((C g).hitsOn (D g)) :=
  chance_pi (Ω := fun g => I g → ZMod n) (fun g => (C g).hitsOn (D g))

end Gate
