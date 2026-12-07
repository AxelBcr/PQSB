/-
The owner's side conditions.

`Verify` lets the identity be a key, as the brief's definition does. Bitcoin has no encoding for
the identity, so a spend with such a key is refused. This file states the four checks with keys
that are points, and says exactly when the preparing party's spend passes them.
-/
import GateProof.Count

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]

/-- The four checks with keys that Bitcoin can encode: neither is the identity. -/
def PassesStrict (fn : ZMod n → ZMod n) (r0 s0 X Y A B r s : ZMod n) : Prop :=
  A ≠ 0 ∧ B ≠ 0 ∧ Passes fn r0 s0 X Y A B r s

/-- What passes on Bitcoin passes in the model. So every upper bound of the model holds for
Bitcoin's stricter check. -/
theorem PassesStrict.passes {fn : ZMod n → ZMod n} {r0 s0 X Y A B r s : ZMod n}
    (h : PassesStrict fn r0 s0 X Y A B r s) : Passes fn r0 s0 X Y A B r s := h.2.2

/-- **S4 on Bitcoin.** The preparing party's spend with sign `e` passes exactly when
`X ≠ e s0 k`, `Y ≠ -e s0 k` and `t ≠ 0`. The first two say that the keys `a`, `b` are points. -/
theorem owner_passes_strict_iff {fn : ZMod n → ZMod n} {k r0 s0 e : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0) (hneg : ∀ N, fn (-N) = fn N)
    (he : IsSign e) (X Y : ZMod n) :
    PassesStrict fn r0 s0 X Y (keyScalar e s0 k X r0) (keyScalar (-e) s0 k Y r0) r0
        (tScalar e s0 k X Y) ↔
      X ≠ e * s0 * k ∧ Y ≠ -e * s0 * k ∧ tScalar e s0 k X Y ≠ 0 := by
  unfold PassesStrict
  rw [Ne, Ne, keyScalar_eq_zero_iff hr0, keyScalar_eq_zero_iff hr0]
  constructor
  · rintro ⟨hA, hB, hp⟩
    exact ⟨hA, hB, hp.2.1.2.1⟩
  · rintro ⟨hA, hB, ht⟩
    exact ⟨hA, hB, (owner_passes hk hr0 hs0 hfk hneg he X Y ht).1⟩

/-- The same for the other form of `T`, with second number `n - t`. -/
theorem owner_passes_strict_iff' {fn : ZMod n → ZMod n} {k r0 s0 e : ZMod n}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0) (hneg : ∀ N, fn (-N) = fn N)
    (he : IsSign e) (X Y : ZMod n) :
    PassesStrict fn r0 s0 X Y (keyScalar e s0 k X r0) (keyScalar (-e) s0 k Y r0) r0
        (-tScalar e s0 k X Y) ↔
      X ≠ e * s0 * k ∧ Y ≠ -e * s0 * k ∧ tScalar e s0 k X Y ≠ 0 := by
  unfold PassesStrict
  rw [Ne, Ne, keyScalar_eq_zero_iff hr0, keyScalar_eq_zero_iff hr0]
  constructor
  · rintro ⟨hA, hB, hp⟩
    exact ⟨hA, hB, neg_ne_zero.mp hp.2.1.2.1⟩
  · rintro ⟨hA, hB, ht⟩
    exact ⟨hA, hB, (owner_passes hk hr0 hs0 hfk hneg he X Y ht).2⟩

/-- Some signature in `W` of the type of `H` passes with keys that are points. -/
def GatePassStrict (fn : ZMod n → ZMod n) (r0 s0 : ZMod n) (W : Finset (ZMod n × ZMod n))
    (X Y : ZMod n) : Prop :=
  ∃ A B r s, (r, s) ∈ W ∧ PassesStrict fn r0 s0 X Y A B r s

theorem GatePassStrict.gatePass {fn : ZMod n → ZMod n} {r0 s0 X Y : ZMod n}
    {W : Finset (ZMod n × ZMod n)} (h : GatePassStrict fn r0 s0 W X Y) :
    GatePass fn r0 s0 W X Y := by
  obtain ⟨A, B, r, s, hmem, hp⟩ := h
  exact ⟨A, B, r, s, hmem, hp.passes⟩

/-- The pairs of digests for which a key of the construction is the identity, for one of the two
signs: `X = ± s0 k` or `Y = ± s0 k`. -/
noncomputable def keylessPairs (k s0 : ZMod n) : Finset (ZMod n × ZMod n) :=
  (({s0 * k, -(s0 * k)} : Finset (ZMod n)) ×ˢ univ) ∪ (univ ×ˢ ({s0 * k, -(s0 * k)} : Finset (ZMod n)))

/-- They are at most `4n` of the `n^2` pairs. -/
theorem card_keylessPairs_le (k s0 : ZMod n) : (keylessPairs k s0).card ≤ 4 * n := by
  unfold keylessPairs
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, card_univ, ZMod.card]
  have h : (({s0 * k, -(s0 * k)} : Finset (ZMod n))).card ≤ 2 := card_le_two
  nlinarith

/-- An intended pair outside `keylessPairs` passes with keys that are points. -/
theorem gatePassStrict_of_intended {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)}
    (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0) (hfk : fn k = r0) (hneg : ∀ N, fn (-N) = fn N)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) {p : ZMod n × ZMod n}
    (hp : p ∈ intendedPairs L k s0) (hkey : p ∉ keylessPairs k s0) :
    GatePassStrict fn r0 s0 W p.1 p.2 := by
  simp only [intendedPairs, mem_filter, mem_univ, true_and, mem_passAll] at hp
  obtain ⟨e, he, ht, hnear⟩ := hp
  simp only [keylessPairs, mem_union, mem_product, mem_insert, mem_singleton, mem_univ, and_true,
    true_and, not_or] at hkey
  have hX : p.1 ≠ e * s0 * k := by
    rcases he with rfl | rfl
    · simpa using hkey.1.1
    · simpa using hkey.1.2
  have hY : p.2 ≠ -e * s0 * k := by
    rcases he with rfl | rfl
    · simpa using hkey.2.2
    · simpa using hkey.2.1
  have ht' : tScalar e s0 k p.1 p.2 ≠ 0 := ht
  rcases hnear with h | h
  · exact ⟨_, _, r0, _, (hW _ ht).mpr h,
      (owner_passes_strict_iff hk hr0 hs0 hfk hneg he p.1 p.2).mpr ⟨hX, hY, ht'⟩⟩
  · refine ⟨_, _, r0, _, (hW _ (neg_ne_zero.mpr ht)).mpr ?_,
      (owner_passes_strict_iff' hk hr0 hs0 hfk hneg he p.1 p.2).mpr ⟨hX, hY, ht'⟩⟩
    change (-tScalar e s0 k p.1 p.2).val ≤ L
    rw [ZMod.neg_val, if_neg ht']
    exact h

/-- **S11 with keys that are points.** The upper bound of `gate_count` stands. The lower bound
loses at most the `4n` pairs of `keylessPairs`. -/
theorem gate_count_strict {fn : ZMod n → ZMod n} {k r0 s0 : ZMod n} {L : ℕ}
    {W : Finset (ZMod n × ZMod n)}
    (h2 : (2 : ZMod n) ≠ 0) (hk : k ≠ 0) (hr0 : r0 ≠ 0) (hs0 : s0 ≠ 0)
    (hpair : OnlyPair fn r0 k) (hneg : ∀ N, fn (-N) = fn N) (hrange : InRange L s0)
    (hW : ∀ s, s ≠ 0 → ((r0, s) ∈ W ↔ s.val ≤ L)) :
    n * (4 * L) - 4 * n ≤
      (univ.filter (fun p : ZMod n × ZMod n => GatePassStrict fn r0 s0 W p.1 p.2)).card ∧
    (univ.filter (fun p : ZMod n × ZMod n => GatePassStrict fn r0 s0 W p.1 p.2)).card ≤
      n * (4 * L) + 4 * ∑ w ∈ W.filter (fun w => w.1 ≠ r0), lam fn w.1 ^ 2 * wt r0 w.1 := by
  have hfk : fn k = r0 := (hpair k hk).mpr (Or.inl rfl)
  constructor
  · have hsub : intendedPairs L k s0 \ keylessPairs k s0
        ⊆ univ.filter (fun p : ZMod n × ZMod n => GatePassStrict fn r0 s0 W p.1 p.2) := by
      intro p hp
      rw [mem_sdiff] at hp
      rw [mem_filter]
      exact ⟨mem_univ _, gatePassStrict_of_intended hk hr0 hs0 hfk hneg hW hp.1 hp.2⟩
    have h1 := le_card_sdiff (keylessPairs k s0) (intendedPairs L k s0)
    rw [card_intendedPairs hk hrange] at h1
    have h3 := card_keylessPairs_le k s0
    have h4 := card_le_card hsub
    omega
  · refine (card_le_card ?_).trans (gate_count h2 hk hr0 hs0 hpair hneg hrange hW).2
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.gatePass⟩

end Gate
