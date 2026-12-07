/-
The lock, not only the gate: a table of openings, and several gates.

Two parties are counted. Someone who saw a spend knows one opening of each gate. The owner knows
every opening of every table. Under A1 the digests of different gates are independent, so the
outcome for a lock is one draw of digests for each gate, and the chances of the gates multiply.
-/
import GateProof.Chance

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]

/-! ### Pairs of digests by their value of `(Y - X) / k` -/

/-- The pairs of digests whose `(Y - X) / k` is in `D`. -/
noncomputable def pairsOf (k : ZMod n) (D : Finset (ZMod n)) : Finset (ZMod n × ZMod n) :=
  univ.filter (fun p => (p.2 - p.1) / k ∈ D)

/-- They are `n` for every value in `D`. -/
theorem card_pairsOf {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) :
    (pairsOf k D).card = n * D.card := by
  have h : pairsOf k D
      = ((univ : Finset (ZMod n)) ×ˢ D).image (fun q => (q.1, q.1 + k * q.2)) := by
    ext p
    simp only [pairsOf, mem_filter, mem_univ, true_and, mem_image, mem_product]
    constructor
    · intro hp
      refine ⟨(p.1, (p.2 - p.1) / k), hp, Prod.ext rfl ?_⟩
      simp only
      field_simp
      ring
    · rintro ⟨q, hq, rfl⟩
      have : (q.1 + k * q.2 - q.1) / k = q.2 := by field_simp; ring
      show (q.1 + k * q.2 - q.1) / k ∈ D
      rw [this]
      exact hq
  rw [h, card_image_of_injective, card_product, card_univ, ZMod.card]
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have : d = d' := mul_left_cancel₀ hk (add_left_cancel h2)
  rw [this]

theorem chance_pairsOf {k : ZMod n} (hk : k ≠ 0) (D : Finset (ZMod n)) :
    chance (pairsOf k D) = (D.card : ℚ) / n := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : n.Prime).ne_zero
  rw [chance_pairs, card_pairsOf hk]
  push_cast
  field_simp

/-! ### A gate with its table -/

/-- What a gate is built from, with the hypotheses of the count: the nonce `k` and its first number
`r0`, shared by all openings of the gate; the limit `L` and the signatures `W` within it; and the
table, as the second numbers of its openings, each in range and any two more than `2L` apart. -/
structure GateSetup (fn : ZMod n → ZMod n) where
  k : ZMod n
  r0 : ZMod n
  L : ℕ
  W : Finset (ZMod n × ZMod n)
  table : Finset (ZMod n)
  k_ne : k ≠ 0
  r0_ne : r0 ≠ 0
  pair : OnlyPair fn r0 k
  hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)
  range : ∀ s0 ∈ table, InRange L s0
  apart : ∀ a ∈ table, ∀ b ∈ table, a ≠ b → Apart L a b

section

variable {Ty : Type*} [Fintype Ty] {fn : ZMod n → ZMod n}

omit [Fact n.Prime] in
theorem InRange.ne_zero {L : ℕ} {s0 : ZMod n} [NeZero n] (h : InRange L s0) : s0 ≠ 0 := by
  rintro rfl
  unfold InRange at h
  simp at h

/-- The upper bound of `gate_chance` for a gate: the chance that a transaction passes it with one
opening is at most this. -/
noncomputable def GateSetup.upper (G : GateSetup fn) (Ty : Type*) [Fintype Ty] : ℚ :=
  (4 * G.L : ℚ) / n
    + (4 * ∑ w ∈ G.W.filter (fun w => w.1 ≠ G.r0), lam fn w.1 ^ 2 * wt G.r0 w.1 : ℕ) / (n : ℚ) ^ 2
    + (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ w ∈ G.W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2)

/-- The transactions that pass the gate with some opening of its table: the owner's event. -/
noncomputable def GateSetup.tablePass (G : GateSetup fn) (h : Ty) : Finset (Digests n Ty) :=
  G.table.biUnion (fun s0 => txPass fn G.r0 s0 G.W h)

/-- **One opening.** A transaction passes the gate with a given opening of the table with chance
between `4L / n` and the upper bound. -/
theorem GateSetup.chance_one (G : GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (hneg : ∀ N, fn (-N) = fn N) {s0 : ZMod n} (hs0 : s0 ∈ G.table) :
    (4 * G.L : ℚ) / n ≤ chance (txPass fn G.r0 s0 G.W h) ∧
      chance (txPass fn G.r0 s0 G.W h) ≤ G.upper Ty :=
  gate_chance h h2 G.k_ne G.r0_ne (G.range s0 hs0).ne_zero G.pair hneg (G.range s0 hs0) G.hW

/-- **The table.** A transaction passes the gate with some opening of a table of `m` openings with
chance at least `m · 4L / n`, and at most `m` times the upper bound for one opening. The lower
bound is exact for the `T` of the construction: no two openings pass for the same transaction. -/
theorem GateSetup.chance_table (G : GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (hneg : ∀ N, fn (-N) = fn N) :
    (G.table.card * (4 * G.L) : ℚ) / n ≤ chance (G.tablePass h) ∧
      chance (G.tablePass h) ≤ G.table.card * G.upper Ty := by
  have hfk : fn G.k = G.r0 := (G.pair G.k G.k_ne).mpr (Or.inl rfl)
  constructor
  · have hc : chance (atType h (pairsOf G.k (G.table.biUnion (passAll G.L))) :
        Finset (Digests n Ty)) = (G.table.card * (4 * G.L) : ℚ) / n := by
      rw [chance_at, chance_pairsOf G.k_ne, card_table G.table G.range G.apart]
      push_cast
      rfl
    rw [← hc]
    refine chance_mono (fun dig hdig => ?_)
    simp only [atType, pairsOf, mem_filter, mem_univ, true_and, mem_biUnion] at hdig
    obtain ⟨s0, hs0, hmem⟩ := hdig
    simp only [GateSetup.tablePass, mem_biUnion, txPass, mem_filter, mem_univ, true_and]
    refine ⟨s0, hs0, gate_transaction_intended dig h G.k_ne G.r0_ne (G.range s0 hs0).ne_zero hfk
      hneg G.hW ?_⟩
    simp only [intendedPairs, mem_filter, mem_univ, true_and]
    exact hmem
  · exact chance_biUnion_le_card_mul _ _ _ (fun s0 hs0 => (G.chance_one h h2 hneg hs0).2)

/-! ### Several gates -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The lock for someone with one opening a gate.** The gates multiply: a transaction passes all
of them with chance between the product of `4L / n` and the product of the upper bounds. -/
theorem lock_chance_one_opening (G : ι → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (hneg : ∀ N, fn (-N) = fn N) (s0 : ι → ZMod n) (hs0 : ∀ i, s0 i ∈ (G i).table) :
    ∏ i, (4 * (G i).L : ℚ) / n ≤
      chance (Fintype.piFinset (fun i => txPass (Ty := Ty) fn (G i).r0 (s0 i) (G i).W h)) ∧
    chance (Fintype.piFinset (fun i => txPass (Ty := Ty) fn (G i).r0 (s0 i) (G i).W h)) ≤
      ∏ i, (G i).upper Ty :=
  chance_pi_bounds (Ω := fun _ => Digests n Ty) _ _ _ (fun i => by positivity)
    (fun i => (G i).chance_one h h2 hneg (hs0 i))

/-- **The lock for the owner.** With every opening of every table, a transaction passes all gates
with chance at least the product of `m · 4L / n`, and at most the product of `m` times the upper
bound. -/
theorem lock_chance_owner (G : ι → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (hneg : ∀ N, fn (-N) = fn N) :
    ∏ i, ((G i).table.card * (4 * (G i).L) : ℚ) / n ≤
      chance (Fintype.piFinset (fun i => (G i).tablePass (Ty := Ty) h)) ∧
    chance (Fintype.piFinset (fun i => (G i).tablePass (Ty := Ty) h)) ≤
      ∏ i, ((G i).table.card * (G i).upper Ty) :=
  chance_pi_bounds (Ω := fun _ => Digests n Ty) _ _ _ (fun i => by positivity)
    (fun i => (G i).chance_table h h2 hneg)

end

end Gate
