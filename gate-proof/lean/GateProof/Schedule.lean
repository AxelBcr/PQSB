/-
Schedules of limits: the owner's chance, and the bound for a party with one spend.

A lock has several schedules. A schedule gives every gate its limit, and so its own setup: the
same nonce and table, another limit. A spend runs one schedule and shows its secret.

* `GateSetup.atLimit`: the setup of a gate at a smaller limit. The table needs no new check: what
  is in range and apart at the larger limit is so at the smaller.
* `chance_schedules_ge`, `lock_owner_schedules`: the owner may use any schedule. A lower bound of
  the second order for the chance that some schedule passes at every gate.
* `lock_owner_one_schedule`: at least the chance with any one schedule.
* `lock_schedules_gap`: that lower bound, and the bound for a party that is held to the schedule
  that was shown: the product of the gates' upper bounds at that schedule's limits.
-/
import GateProof.Choices

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n}

/-! ### A gate at another limit -/

omit [Fact n.Prime] in
theorem InRange.mono {L L' : ℕ} {s0 : ZMod n} (h : InRange L s0) (hL : L' ≤ L) : InRange L' s0 :=
  ⟨lt_of_le_of_lt hL h.1, by have := h.2; omega⟩

omit [Fact n.Prime] in
theorem Apart.mono {L L' : ℕ} {a b : ZMod n} (h : Apart L a b) (hL : L' ≤ L) : Apart L' a b := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- The setup of a gate at a smaller limit `L'`, with the signatures `W'` that are within it. The
nonce, the first number and the table stay. -/
def GateSetup.atLimit (G : GateSetup fn) (L' : ℕ) (hL : L' ≤ G.L)
    (W' : Finset (ZMod n × ZMod n)) (hW' : ∀ s, s ≠ 0 → ((G.r0, s) ∈ W' ↔ s.val ≤ L')) :
    GateSetup fn where
  k := G.k
  r0 := G.r0
  L := L'
  W := W'
  table := G.table
  k_ne := G.k_ne
  r0_ne := G.r0_ne
  pair := G.pair
  hW := hW'
  range := fun s0 hs0 => (G.range s0 hs0).mono hL
  apart := fun a ha b hb hab => (G.apart a ha b hb hab).mono hL

/-! ### The owner, with any schedule -/

section owner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Some schedule passes at every gate, to the second order.** Each schedule `σ` asks an event
`Ev σ g` of every gate, the gates independent. If the product over the gates is at least `p` for
every schedule, and for any two different schedules the product of the chances of both events
together is at most `q`, the chance that some schedule passes at every gate is at least the number
of schedules times `p`, less the number of pairs of schedules times `q`. -/
theorem chance_schedules_ge {Ω : ι → Type*} [∀ g, Fintype (Ω g)] [∀ g, DecidableEq (Ω g)]
    {S : Type*} [DecidableEq S] (s : Finset S) (Ev : S → ∀ g, Finset (Ω g)) (p q : ℚ)
    (hp : ∀ σ ∈ s, p ≤ ∏ g, chance (Ev σ g))
    (hq : ∀ σ ∈ s, ∀ σ' ∈ s, σ ≠ σ' → ∏ g, chance (Ev σ g ∩ Ev σ' g) ≤ q) :
    s.card * p - (s.card.choose 2 : ℕ) * q ≤
      chance (s.biUnion fun σ => Fintype.piFinset (Ev σ)) := by
  refine chance_biUnion_ge s _ p q (fun σ hσ => ?_) (fun σ hσ σ' hσ' hne => ?_)
  · rw [chance_pi]; exact hp σ hσ
  · have : Fintype.piFinset (Ev σ) ∩ Fintype.piFinset (Ev σ') =
        Fintype.piFinset (fun g => Ev σ g ∩ Ev σ' g) := by
      ext ω
      simp only [mem_inter, Fintype.mem_piFinset]
      exact ⟨fun h g => ⟨h.1 g, h.2 g⟩, fun h => ⟨fun g => (h g).1, fun g => (h g).2⟩⟩
    rw [this, chance_pi]
    exact hq σ hσ σ' hσ' hne

variable {I : ι → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]

/-- The owner's upper figure for a gate: `a c p`. -/
noncomputable def ChoiceGate.upperHit {J : Type*} (C : ChoiceGate fn J) : ℚ :=
  ((C.firsts.card * C.seconds.card : ℕ) : ℚ) * C.setup.rate

/-- **The owner at a lock with schedules.** `C σ g` is gate `g` as schedule `σ` sets it: its
places, and its setup at the schedule's limit. The owner may run any schedule. If `p` is at most
the product of the gates' lower figures for every schedule, and `q` at least the product over the
gates of the smaller of two schedules' upper figures, for any two different schedules, then the
chance that some schedule's event holds at every gate is at least the number of schedules times
`p`, less the number of pairs times `q`. -/
theorem lock_owner_schedules {S : Type*} [DecidableEq S] (s : Finset S)
    (C : S → ∀ g, ChoiceGate fn (I g)) (p q : ℚ)
    (hp : ∀ σ ∈ s, p ≤ ∏ g, (C σ g).lower)
    (hq : ∀ σ ∈ s, ∀ σ' ∈ s, σ ≠ σ' →
      ∏ g, min (C σ g).upperHit (C σ' g).upperHit ≤ q) :
    s.card * p - (s.card.choose 2 : ℕ) * q ≤
      chance (s.biUnion fun σ => Fintype.piFinset (fun g => (C σ g).ownerHit)) := by
  refine chance_schedules_ge (Ω := fun g => I g → ZMod n) s (fun σ g => (C σ g).ownerHit) p q
    (fun σ hσ => (hp σ hσ).trans (prod_le_prod (fun g _ => (C σ g).lower_nonneg)
      (fun g _ => (C σ g).lower_le)))
    (fun σ hσ σ' hσ' hne => le_trans (prod_le_prod (fun g _ => chance_nonneg _) (fun g _ => ?_))
      (hq σ hσ σ' hσ' hne))
  exact le_min ((chance_mono inter_subset_left).trans (owner_le (C σ g)))
    ((chance_mono inter_subset_right).trans (owner_le (C σ' g)))

/-- The owner's chance is at least that with any one schedule. -/
theorem lock_owner_one_schedule {S : Type*} [DecidableEq S] (s : Finset S)
    (C : S → ∀ g, ChoiceGate fn (I g)) {σ : S} (hσ : σ ∈ s) :
    ∏ g, (C σ g).lower ≤
      chance (s.biUnion fun σ => Fintype.piFinset (fun g => (C σ g).ownerHit)) :=
  (lock_owner_choices (C σ)).2.trans (chance_mono (subset_biUnion_of_mem
    (fun σ => Fintype.piFinset (fun g => (C σ g).ownerHit)) hσ))

variable {Ty : Type*} [Fintype Ty]

/-- **The owner against a party with one spend, with schedules.** The owner's lower bound over
all schedules, and for a party that is held to the schedule `σ0` that was shown, with one opening
and one pair of places at each gate: the product of the gates' upper bounds at that schedule's
limits. -/
theorem lock_schedules_gap {S : Type*} [DecidableEq S] (s : Finset S)
    (C : S → ∀ g, ChoiceGate fn (I g)) (p q : ℚ)
    (hp : ∀ σ ∈ s, p ≤ ∏ g, (C σ g).lower)
    (hq : ∀ σ ∈ s, ∀ σ' ∈ s, σ ≠ σ' →
      ∏ g, min (C σ g).upperHit (C σ' g).upperHit ≤ q)
    (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (σ0 : S) (s0 : ι → ZMod n)
    (hs0 : ∀ g, s0 g ∈ (C σ0 g).setup.table) (oth : ι → Digests n Ty) :
    s.card * p - (s.card.choose 2 : ℕ) * q ≤
      chance (s.biUnion fun σ => Fintype.piFinset (fun g => (C σ g).ownerHit)) ∧
    chance (lockPassGiven (fun g => (C σ0 g).setup) h s0 oth) ≤
      ∏ g, (C σ0 g).setup.upper Ty :=
  ⟨lock_owner_schedules s C p q hp hq,
    lock_chance_given (fun g => (C σ0 g).setup) h h2 s0 hs0 oth⟩

end owner

end Gate
