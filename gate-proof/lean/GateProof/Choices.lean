/-
The owner's chance at a gate with secret choices, and at a lock of such gates.

A gate has first places `F` and second places `M` for its two separators, and the owner may run
any pair of them. `Draws.lean` has the counting. Here it is put together with a gate's table.

* `ChoiceGate.ownerHit`: for some pair of places, the difference of the two digests is one for
  which some opening of the table gives a signature of the construction within the limit.
  `ownerHit_passes` says that the four checks then pass.
* `owner_firsts_eq`: one second place, `a` first places: exactly `1 - (1 - p)^a`.
  `owner_seconds_eq`: the same with one first place.
* `owner_pairs_ge`: `a` first and `c` second places: at least `a c p - choose (a c) 2 p^2`.
* `owner_le`: at most `a c p`.
* `lock_owner_choices`: the gates of a lock multiply.
* `lock_choices_gap`: the owner's lower bound, the bound for a party with one opening and one
  pair of places at each gate, and the two against each other.

`p` is `m · 4L / n` for a table of `m`: `GateSetup.rate`.
-/
import GateProof.Draws
import GateProof.Tries

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n}

/-- The values of `(Y - X) / k` for which some opening of the gate's table gives a signature of
the construction within the limit. -/
noncomputable def GateSetup.diffs (G : GateSetup fn) : Finset (ZMod n) :=
  G.table.biUnion (passAll G.L)

theorem GateSetup.card_diffs (G : GateSetup fn) : G.diffs.card = G.table.card * (4 * G.L) :=
  card_table G.table G.range G.apart

/-- The chance that a table of `m` passes on one pair of digests, for the signature of the
construction: `m · 4L / n`. -/
noncomputable def GateSetup.rate (G : GateSetup fn) : ℚ := (G.table.card * (4 * G.L) : ℕ) / (n : ℚ)

theorem GateSetup.rate_eq (G : GateSetup fn) : G.rate = (G.diffs.card : ℚ) / n := by
  rw [GateSetup.rate, G.card_diffs]

theorem GateSetup.rate_nonneg (G : GateSetup fn) : 0 ≤ G.rate := by
  unfold GateSetup.rate; positivity

theorem GateSetup.rate_le_one (G : GateSetup fn) : G.rate ≤ 1 := by
  have hn : (0 : ℚ) < n := by exact_mod_cast (Fact.out : n.Prime).pos
  rw [G.rate_eq, div_le_one hn]
  have := card_le_univ G.diffs
  rw [ZMod.card] at this
  exact_mod_cast this

/-- A gate with its places: `firsts` are the places where the script code can start for the first
two checks, `seconds` for the last two. No place is both. -/
structure ChoiceGate (fn : ZMod n → ZMod n) (I : Type*) where
  setup : GateSetup fn
  firsts : Finset I
  seconds : Finset I
  disj : Disjoint firsts seconds
  firsts_ne : firsts.Nonempty
  seconds_ne : seconds.Nonempty

section gate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The owner's event.** For some first place and some second place, the difference of the
digests is one for which an opening of the table passes with the signature of the construction. -/
noncomputable def ChoiceGate.ownerHit (C : ChoiceGate fn I) : Finset (I → ZMod n) :=
  (C.firsts ×ˢ C.seconds).biUnion (fun p => hit C.setup.k C.setup.diffs p.1 p.2)

/-- In the owner's event the gate passes: there are a first place, a second place and an opening
of the table for which some signature within the limit passes the four checks. -/
theorem ChoiceGate.ownerHit_passes (C : ChoiceGate fn I) (hneg : ∀ N, fn (-N) = fn N)
    {ω : I → ZMod n} (hω : ω ∈ C.ownerHit) :
    ∃ x ∈ C.firsts, ∃ y ∈ C.seconds, ∃ s0 ∈ C.setup.table,
      GatePass fn C.setup.r0 s0 C.setup.W (ω x) (ω y) := by
  simp only [ChoiceGate.ownerHit, mem_biUnion, mem_product, hit, mem_filter, mem_univ, true_and,
    GateSetup.diffs] at hω
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, s0, hs0, hd⟩ := hω
  have hfk : fn C.setup.k = C.setup.r0 := (C.setup.pair _ C.setup.k_ne).mpr (Or.inl rfl)
  refine ⟨x, hx, y, hy, s0, hs0, ?_⟩
  have := gatePass_of_intended (p := (ω x, ω y)) C.setup.k_ne C.setup.r0_ne
    (C.setup.range s0 hs0).ne_zero hfk hneg C.setup.hW
    (by simp only [intendedPairs, mem_filter, mem_univ, true_and]; exact hd)
  exact this

theorem ChoiceGate.ownerHit_eq_firsts (C : ChoiceGate fn I) {y : I} (hM : C.seconds = {y}) :
    C.ownerHit = C.firsts.biUnion (fun x => hit C.setup.k C.setup.diffs x y) := by
  ext ω
  simp [ChoiceGate.ownerHit, hM]

theorem ChoiceGate.ownerHit_eq_seconds (C : ChoiceGate fn I) {x : I} (hF : C.firsts = {x}) :
    C.ownerHit = C.seconds.biUnion (fun y => hit C.setup.k C.setup.diffs x y) := by
  ext ω
  simp [ChoiceGate.ownerHit, hF]

/-- **The owner, a choice of the first place only.** With one second place and `a` first places,
the chance of the owner's event is exactly `1 - (1 - p)^a`. For `a = 2` this is
`1 - (1 - p)^2`. -/
theorem owner_firsts_eq (C : ChoiceGate fn I) {y : I} (hM : C.seconds = {y}) :
    chance C.ownerHit = 1 - (1 - C.setup.rate) ^ C.firsts.card := by
  have hy : y ∉ C.firsts := fun h => disjoint_left.mp C.disj h (by rw [hM]; exact mem_singleton_self y)
  rw [C.ownerHit_eq_firsts hM, chance_firsts C.setup.k_ne _ y _ hy, C.setup.rate_eq]

/-- **The owner, a choice of the second place only.** -/
theorem owner_seconds_eq (C : ChoiceGate fn I) {x : I} (hF : C.firsts = {x}) :
    chance C.ownerHit = 1 - (1 - C.setup.rate) ^ C.seconds.card := by
  have hx : x ∉ C.seconds := fun h => disjoint_left.mp C.disj (by rw [hF]; exact mem_singleton_self x) h
  rw [C.ownerHit_eq_seconds hF, chance_seconds C.setup.k_ne _ x _ hx, C.setup.rate_eq]

/-- With more second places the chance is at least that with one. -/
theorem owner_firsts_ge (C : ChoiceGate fn I) :
    1 - (1 - C.setup.rate) ^ C.firsts.card ≤ chance C.ownerHit := by
  obtain ⟨y, hy⟩ := C.seconds_ne
  have hyF : y ∉ C.firsts := fun h => disjoint_left.mp C.disj h hy
  rw [C.setup.rate_eq, ← chance_firsts C.setup.k_ne _ y _ hyF]
  refine chance_mono (fun ω hω => ?_)
  simp only [mem_biUnion] at hω
  obtain ⟨x, hx, h⟩ := hω
  simp only [ChoiceGate.ownerHit, mem_biUnion, mem_product]
  exact ⟨(x, y), ⟨hx, hy⟩, h⟩

theorem owner_seconds_ge (C : ChoiceGate fn I) :
    1 - (1 - C.setup.rate) ^ C.seconds.card ≤ chance C.ownerHit := by
  obtain ⟨x, hx⟩ := C.firsts_ne
  have hxM : x ∉ C.seconds := fun h => disjoint_left.mp C.disj hx h
  rw [C.setup.rate_eq, ← chance_seconds C.setup.k_ne _ x _ hxM]
  refine chance_mono (fun ω hω => ?_)
  simp only [mem_biUnion] at hω
  obtain ⟨y, hy, h⟩ := hω
  simp only [ChoiceGate.ownerHit, mem_biUnion, mem_product]
  exact ⟨(x, y), ⟨hx, hy⟩, h⟩

/-- **The owner, both choices.** With `a` first and `c` second places the chance of the owner's
event is at least `a c p - choose (a c) 2 p^2`. -/
theorem owner_pairs_ge (C : ChoiceGate fn I) :
    ((C.firsts.card * C.seconds.card : ℕ) : ℚ) * C.setup.rate -
        ((C.firsts.card * C.seconds.card).choose 2 : ℕ) * C.setup.rate ^ 2 ≤
      chance C.ownerHit := by
  have h := chance_pairs_ge C.setup.k_ne C.setup.diffs C.firsts C.seconds C.disj
  rwa [card_product, ← C.setup.rate_eq] at h

/-- The owner's event has chance at most `a c p`. -/
theorem owner_le (C : ChoiceGate fn I) :
    chance C.ownerHit ≤ ((C.firsts.card * C.seconds.card : ℕ) : ℚ) * C.setup.rate := by
  have h := chance_biUnion_le_card_mul (C.firsts ×ˢ C.seconds)
    (fun p => hit C.setup.k C.setup.diffs p.1 p.2) C.setup.rate (fun p hp => by
      rw [mem_product] at hp
      have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp C.disj hp.1 (h ▸ hp.2)
      rw [chance_hit C.setup.k_ne _ hne, C.setup.rate_eq])
  rwa [card_product] at h

/-- The owner's lower figure for a gate: the best of the three bounds. -/
noncomputable def ChoiceGate.lower (C : ChoiceGate fn I) : ℚ :=
  max (max (1 - (1 - C.setup.rate) ^ C.firsts.card) (1 - (1 - C.setup.rate) ^ C.seconds.card))
    (((C.firsts.card * C.seconds.card : ℕ) : ℚ) * C.setup.rate -
      ((C.firsts.card * C.seconds.card).choose 2 : ℕ) * C.setup.rate ^ 2)

theorem ChoiceGate.lower_le (C : ChoiceGate fn I) : C.lower ≤ chance C.ownerHit :=
  max_le (max_le (owner_firsts_ge C) (owner_seconds_ge C)) (owner_pairs_ge C)

omit [Fintype I] [DecidableEq I] in
theorem ChoiceGate.lower_nonneg (C : ChoiceGate fn I) : 0 ≤ C.lower := by
  refine le_max_of_le_left (le_max_of_le_left ?_)
  have h0 := C.setup.rate_nonneg
  have h1 := C.setup.rate_le_one
  have : (1 - C.setup.rate) ^ C.firsts.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

omit [Fintype I] [DecidableEq I] in
/-- With one place of each kind the lower figure is `p`, the figure of a gate without choices. -/
theorem ChoiceGate.lower_one (C : ChoiceGate fn I) (hF : C.firsts.card = 1)
    (hM : C.seconds.card = 1) : C.lower = C.setup.rate := by
  simp [ChoiceGate.lower, hF, hM]

end gate

/-! ### A lock -/

section lock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Type*} [∀ g, Fintype (I g)]
  [∀ g, DecidableEq (I g)]

/-- **The owner at a lock of gates with choices.** Every gate has its own places, and the digests
at all places of all gates are one uniform draw. The chance that the owner's event holds at every
gate is the product over the gates, and so at least the product of the gates' lower figures. -/
theorem lock_owner_choices (C : ∀ g, ChoiceGate fn (I g)) :
    chance (Fintype.piFinset (fun g => (C g).ownerHit)) = ∏ g, chance (C g).ownerHit ∧
    ∏ g, (C g).lower ≤ chance (Fintype.piFinset (fun g => (C g).ownerHit)) := by
  have h := chance_pi (Ω := fun g => I g → ZMod n) (fun g => (C g).ownerHit)
  refine ⟨h, ?_⟩
  rw [h]
  exact prod_le_prod (fun g _ => (C g).lower_nonneg) (fun g _ => (C g).lower_le)

variable {Ty : Type*} [Fintype Ty]

/-- **The owner against a party with one spend.** The owner's event has chance at least the
product of the gates' lower figures. A party that is held to one opening and one pair of places at
each gate passes with chance at most the product of the gates' upper bounds, whatever the digests
of the other types are: this is `lock_chance_given`, for the digests at the pair of places that
was shown. So the party's chance times the owner's lower figure is at most the party's bound times
the owner's chance. -/
theorem lock_choices_gap (C : ∀ g, ChoiceGate fn (I g)) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : ι → ZMod n) (hs0 : ∀ g, s0 g ∈ (C g).setup.table) (oth : ι → Digests n Ty) :
    ∏ g, (C g).lower ≤ chance (Fintype.piFinset (fun g => (C g).ownerHit)) ∧
    chance (lockPassGiven (fun g => (C g).setup) h s0 oth) ≤ ∏ g, (C g).setup.upper Ty ∧
    chance (lockPassGiven (fun g => (C g).setup) h s0 oth) * ∏ g, (C g).lower ≤
      (∏ g, (C g).setup.upper Ty) * chance (Fintype.piFinset (fun g => (C g).ownerHit)) := by
  have ho := (lock_owner_choices C).2
  have hp := lock_chance_given (fun g => (C g).setup) h h2 s0 hs0 oth
  refine ⟨ho, hp, ?_⟩
  have hlo : 0 ≤ ∏ g, (C g).lower := prod_nonneg (fun g _ => (C g).lower_nonneg)
  have hup : 0 ≤ ∏ g, (C g).setup.upper Ty := (chance_nonneg _).trans hp
  calc chance (lockPassGiven (fun g => (C g).setup) h s0 oth) * ∏ g, (C g).lower
      ≤ (∏ g, (C g).setup.upper Ty) * ∏ g, (C g).lower := mul_le_mul_of_nonneg_right hp hlo
    _ ≤ (∏ g, (C g).setup.upper Ty) * chance (Fintype.piFinset (fun g => (C g).ownerHit)) :=
        mul_le_mul_of_nonneg_left ho hup

end lock

end Gate
