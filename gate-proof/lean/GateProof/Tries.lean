/-
Repeated tries.

`Lock.lean` bounds the chance that one transaction passes a lock, when all its digests are one
uniform draw. A party that has seen a spend tries many transactions, and chooses each with what
it has seen so far. This file states what a try has to bring for the bound to add up over tries,
and proves the sum.

* A try is fresh in the two digests of the opening's type, for every gate. The digests of the
  other types may be anything: old values, values chosen by the party, or values that depend on
  every other try. `gate_chance_given` and `lock_chance_given` give the bound of `gate_chance` and
  of `lock_chance_one_opening` for that case.
* `chance_tries_le`: when each of `q` tries has a part that is a uniform draw, independent of all
  the rest, and passes with chance at most `c` whatever the rest is, the chance that any try
  passes is at most `q c`.
* `lock_chance_tries`: the two together, for a lock and the opening shown for each gate.

That a new signing preimage gives digests that are a fresh uniform draw is the model, A1 made
precise in `gate-argument.md` §7c. It is an assumption on SHA-256. Nothing here proves it.
-/
import GateProof.Lock

namespace Gate

open Finset
open scoped Classical

/-! ### A sum over tries -/

section tries

variable {Ω A R : Type*} [Fintype Ω] [Fintype A] [Fintype R] [Nonempty A] [Nonempty R]

/-- An event that asks of one part of the outcome that it lie in a set, where the set may depend
on the rest of the outcome: if every such set has chance at most `c`, so has the event. `e` splits
the outcome into the part `A` and the rest `R`. -/
theorem chance_fibre_le (e : Ω ≃ A × R) (S : R → Finset A) (c : ℚ)
    (hS : ∀ r, chance (S r) ≤ c) :
    chance (univ.filter (fun ω => (e ω).1 ∈ S (e ω).2)) ≤ c := by
  have hA : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℚ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hcard : ∀ r, ((S r).card : ℚ) ≤ c * Fintype.card A := fun r => by
    have := hS r
    unfold chance at this
    rwa [div_le_iff₀ hA] at this
  have hset : (univ.filter (fun ω => (e ω).1 ∈ S (e ω).2)).card = ∑ r, (S r).card := by
    rw [← card_sigma]
    refine card_bij (fun ω _ => (⟨(e ω).2, (e ω).1⟩ : Σ _ : R, A)) ?_ ?_ ?_
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      simp [hω]
    · intro a _ b _ hab
      simp only [Sigma.mk.injEq, heq_eq_eq] at hab
      exact e.injective (Prod.ext hab.2 hab.1)
    · rintro ⟨r, a⟩ hra
      simp only [mem_sigma, mem_univ, true_and] at hra
      exact ⟨e.symm (a, r), by simp [hra], by simp⟩
  unfold chance
  rw [hset, Fintype.card_congr e, Fintype.card_prod, div_le_iff₀ (by push_cast; positivity)]
  push_cast
  calc ∑ r, ((S r).card : ℚ) ≤ ∑ _r : R, c * Fintype.card A := sum_le_sum (fun r _ => hcard r)
    _ = c * (Fintype.card A * Fintype.card R) := by
      rw [sum_const, card_univ, nsmul_eq_mul]; ring

end tries

/-- **The sum over tries.** The outcome is split, for each try `j`, into a part `A` that is the
try's own and a rest. Try `j` passes when its part lies in a set `E j` that may depend on the
rest. If every such set has chance at most `c`, the chance that some try passes is at most the
number of tries times `c`. -/
theorem chance_tries_le {Ω A ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype A] [Nonempty A]
    (s : Finset ι) {R : ι → Type*} [∀ j, Fintype (R j)] [∀ j, Nonempty (R j)]
    (e : ∀ j, Ω ≃ A × R j) (E : ∀ j, R j → Finset A) (c : ℚ)
    (hE : ∀ j ∈ s, ∀ r, chance (E j r) ≤ c) :
    chance (s.biUnion fun j => univ.filter fun ω => (e j ω).1 ∈ E j (e j ω).2) ≤ s.card * c :=
  chance_biUnion_le_card_mul s _ c (fun j hj => chance_fibre_le (e j) (E j) c (hE j hj))

/-! ### A gate, with the digests of the other types given -/

variable {n : ℕ} [Fact n.Prime] {Ty : Type*} [Fintype Ty]

/-- The pairs `(X, Y)` of digests of the opening's type `h` for which some signature in `W`, of
any type and with any keys, passes the gate, when the digests of every other type are `oth`. -/
noncomputable def passGiven (fn : ZMod n → ZMod n) (r0 s0 : ZMod n) (W : Finset (ZMod n × ZMod n))
    (h : Ty) (oth : Digests n Ty) : Finset (ZMod n × ZMod n) :=
  univ.filter (fun p => ∃ τ A B r s, (r, s) ∈ W ∧
    Checks fn r0 s0 p.1 p.2 (if τ = h then p else oth τ).1 (if τ = h then p else oth τ).2 A B r s)

/-- A transaction is in the event `txPass` exactly when its digests of the opening's type are in
`passGiven` for its digests of the other types. -/
theorem mem_txPass_iff {fn : ZMod n → ZMod n} {r0 s0 : ZMod n} {W : Finset (ZMod n × ZMod n)}
    {h : Ty} (dig : Digests n Ty) :
    dig ∈ txPass fn r0 s0 W h ↔ dig h ∈ passGiven fn r0 s0 W h dig := by
  simp only [txPass, passGiven, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨τ, A, B, r, s, hmem, hc⟩
    refine ⟨τ, A, B, r, s, hmem, ?_⟩
    by_cases hτ : τ = h
    · subst hτ; simpa using hc
    · simpa [hτ] using hc
  · rintro ⟨τ, A, B, r, s, hmem, hc⟩
    refine ⟨τ, A, B, r, s, hmem, ?_⟩
    by_cases hτ : τ = h
    · subst hτ; simpa using hc
    · simpa [hτ] using hc

/-- The three sets that cover `passGiven`. -/
theorem passGiven_subset {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)} (h : Ty) (oth : Digests n Ty)
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) :
    passGiven fn r0 s0 W h oth ⊆
      (intendedPairs L k s0 ∪ otherPairs fn r0 s0 k W) ∪
        (univ.erase h).biUnion (fun τ => univ.filter (fun p : ZMod n × ZMod n =>
          GatePassOther fn r0 s0 W p.1 p.2 (oth τ).1 (oth τ).2)) := by
  intro p hp
  simp only [passGiven, mem_filter, mem_univ, true_and] at hp
  obtain ⟨τ, A, B, r, s, hmem, hc⟩ := hp
  simp only [mem_union, mem_biUnion, mem_erase, mem_univ, and_true, mem_filter, true_and]
  by_cases hτ : τ = h
  · rw [if_pos hτ] at hc
    rcases gatePass_subset h2 hk hr0 hs0 hpair hrange hW ⟨A, B, r, s, hmem, hc⟩ with h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr h')
  · rw [if_neg hτ] at hc
    exact Or.inr ⟨τ, hτ, A, B, r, s, hmem, hc⟩

/-- **A gate, whatever the digests of the other types are.** The digests of the opening's type are
a uniform draw. The digests of every other type are given: old, chosen, anything. The chance that
some signature within the limit passes, of any type and with any keys, is at most the upper bound
of `gate_chance`. So that bound does not need the digests of the other types to be fresh. -/
theorem gate_chance_given {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)} (h : Ty) (oth : Digests n Ty)
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) :
    chance (passGiven fn r0 s0 W h oth) ≤ (4 * L : ℚ) / n
      + (4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 : ℕ) / (n : ℚ) ^ 2
      + (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2) := by
  have h12 : chance (intendedPairs L k s0 ∪ otherPairs fn r0 s0 k W) ≤ (4 * L : ℚ) / n +
      (4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 : ℕ) / (n : ℚ) ^ 2 := by
    refine (chance_union_le _ _).trans ?_
    rw [chance_intended hk hrange]
    exact add_le_add_left (chance_otherPairs_le fn hr0 s0 k W) _
  have h3 : chance ((univ.erase h).biUnion (fun τ => univ.filter (fun p : ZMod n × ZMod n =>
      GatePassOther fn r0 s0 W p.1 p.2 (oth τ).1 (oth τ).2))) ≤
      (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2) := by
    refine (chance_biUnion_le_card_mul _ _ ((4 * ∑ w ∈ W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2)
      (fun τ _ => ?_)).trans (le_of_eq ?_)
    · rw [chance_pairs]
      gcongr
      exact_mod_cast card_otherType_fixed_X'Y'_le hk hr0 hs0 hpair W (oth τ).1 (oth τ).2
    · rw [card_erase_of_mem (mem_univ h), card_univ]
  exact (chance_mono (passGiven_subset h oth h2 hk hr0 hs0 hpair hrange hW)).trans
    ((chance_union_le _ _).trans (add_le_add h12 h3))

/-! ### A lock, and tries -/

variable {fn : ZMod n → ZMod n} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The digests of the opening's type, a pair for every gate, for which every gate passes with its
opening `s0 i`, when the digests of the other types are `oth`. -/
noncomputable def lockPassGiven (G : ι → GateSetup fn) (h : Ty) (s0 : ι → ZMod n)
    (oth : ι → Digests n Ty) : Finset (ι → ZMod n × ZMod n) :=
  Fintype.piFinset (fun i => passGiven fn (G i).r0 (s0 i) (G i).W h (oth i))

/-- **A lock, whatever the digests of the other types are.** The pair of digests of the opening's
type is a uniform draw for every gate, the gates independent. The chance that every gate passes
with its given opening is at most the product of the upper bounds. -/
theorem lock_chance_given (G : ι → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : ι → ZMod n) (hs0 : ∀ i, s0 i ∈ (G i).table) (oth : ι → Digests n Ty) :
    chance (lockPassGiven G h s0 oth) ≤ ∏ i, (G i).upper Ty := by
  unfold lockPassGiven
  rw [chance_pi (Ω := fun _ => ZMod n × ZMod n)]
  exact prod_le_prod (fun i _ => chance_nonneg _) (fun i _ =>
    gate_chance_given h (oth i) h2 (G i).k_ne (G i).r0_ne ((G i).range _ (hs0 i)).ne_zero
      (G i).pair ((G i).range _ (hs0 i)) (G i).hW)

/-- **Repeated tries at a lock.** There are `q` tries. The outcome gives each try a pair of
digests of the opening's type for every gate: a uniform draw, the tries and the gates independent.
The digests of the other types of try `j` are `oth j`, which may depend on the digests of every
other try. The chance that some try passes every gate with the openings `s0` is at most `q` times
the product of the upper bounds, the bound of `lock_chance_one_opening`. -/
theorem lock_chance_tries (G : ι → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : ι → ZMod n) (hs0 : ∀ i, s0 i ∈ (G i).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → ι → ZMod n × ZMod n) → ι → Digests n Ty) :
    chance (univ.filter (fun ω : Fin q → ι → ZMod n × ZMod n =>
      ∃ j, ω j ∈ lockPassGiven G h s0 (oth j (fun i => ω i.1)))) ≤ q * ∏ i, (G i).upper Ty := by
  have key := chance_tries_le (Ω := Fin q → ι → ZMod n × ZMod n) (univ : Finset (Fin q))
    (fun j => Equiv.funSplitAt j (ι → ZMod n × ZMod n))
    (fun j rest => lockPassGiven G h s0 (oth j rest)) (∏ i, (G i).upper Ty)
    (fun j _ rest => lock_chance_given G h h2 s0 hs0 (oth j rest))
  rw [card_univ, Fintype.card_fin] at key
  refine le_trans (chance_mono (fun ω hω => ?_)) key
  simp only [mem_filter, mem_univ, true_and] at hω
  obtain ⟨j, hj⟩ := hω
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  exact ⟨j, by simpa [Equiv.funSplitAt, Equiv.piSplitAt] using hj⟩

end Gate
