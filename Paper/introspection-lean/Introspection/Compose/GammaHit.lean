import Mathlib.Combinatorics.Colex
import Introspection.Compose.GammaBasic

/-! The slots of the PQSB-legacy signer (slice GH).

    `legRank_injective`: the order in which a slot tries its subsets is strict.
    `legHit_isSome_iff`: a slot succeeds iff some candidate's challenge lies in some acceptance
    set. `legHit_eq_some`: with pairwise disjoint acceptance sets, the slot keeps `(e, X)` iff `X`
    is a candidate whose challenge lies in `A e` and no candidate earlier in the order is
    accepted (`pqsb-lean`'s `SimSubset.slotSearch_eq_some_iff`, with the order `legRank`).
    `legHit_mem`, `legDefault_mem`, `legOneHit_mem`: the subsets are candidates.
    `legCand_card`, `legCand_nonempty`: slot `i` has `m_i` candidates when the entries taken are
    `G_i` many (`legM`), at least one when `t_1 + t_2 + t_3 ≤ K`.

    Proof plan. `legRank_injective`: `legRank X` is the number with the binary digits `X`
    (`Nat.testBit` of a sum of distinct powers of two; or induction on `K`, splitting off the
    top entry). `legHit_isSome_iff`: unfold `legHit`; `Finset.exists_min_image` on the accepted
    candidates gives the condition of the `dite`. `legHit_eq_some`: `h.choose` is an accepted
    candidate of least rank, unique by `legRank_injective`; `h.choose_spec.2.1.choose` is the
    unique `e` by disjointness. `legDefault_mem`: unfold the `dite`, `Exists.choose_spec`.
    `legCand_card`: `Finset.card_powersetCard` on `univ \ T` (the filter is
    `(univ \ T).powersetCard t`), `|T| = G_i`. `legCand_nonempty`: `legCand_card` and
    `Nat.choose_pos` (`L.G i + L.ti i ≤ L.tsum ≤ K`), slot 0 by `Finset.singleton_nonempty`. -/
namespace Introspection.PQSB
open Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

theorem legRank_injective (K : ℕ) : Function.Injective (legRank (K := K)) := by
  intro X Y h
  have h' : ∑ i ∈ X.map Fin.valEmbedding, 2 ^ i = ∑ i ∈ Y.map Fin.valEmbedding, 2 ^ i := by
    simpa [legRank, Finset.sum_map] using h
  exact Finset.map_injective _ (Finset.geomSum_injective le_rfl h')

/-- The condition of the `dite` in `legHit` holds iff some candidate is accepted. -/
private theorem legHit_cond_iff (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K))
    (P : Finset (Fin L.K) → Prop) :
    (∃ X ∈ legCand L i T, P X ∧ ∀ X' ∈ legCand L i T, P X' → legRank X ≤ legRank X') ↔
      ∃ X ∈ legCand L i T, P X := by
  classical
  refine ⟨fun ⟨X, hX, hP, _⟩ => ⟨X, hX, hP⟩, fun ⟨X, hX, hP⟩ => ?_⟩
  obtain ⟨Y, hY, hmin⟩ := Finset.exists_min_image ((legCand L i T).filter P) legRank
    ⟨X, Finset.mem_filter.2 ⟨hX, hP⟩⟩
  obtain ⟨hYc, hYP⟩ := Finset.mem_filter.1 hY
  exact ⟨Y, hYc, hYP, fun X' hX' hP' => hmin X' (Finset.mem_filter.2 ⟨hX', hP'⟩)⟩

theorem legHit_isSome_iff (L : Script.Legacy) (i : Fin 4) (A : Fin (L.N i) → Finset (ZMod qS))
    (T : Finset (Fin L.K)) (f : LegIdx L.K → Fin (2 ^ 256)) :
    (legHit L i A T f).isSome ↔
      ∃ X ∈ legCand L i T, ∃ e, legCh i (legRes f (legPiv i)) (legRes f (legPlc X)) ∈ A e := by
  have key := legHit_cond_iff L i T fun X =>
    ∃ e, legCh i (legRes f (legPiv i)) (legRes f (legPlc X)) ∈ A e
  unfold legHit
  split_ifs with h
  · simpa using key.1 h
  · simpa using fun h' => h (key.2 h')

theorem legHit_eq_some (L : Script.Legacy) (i : Fin 4) (A : Fin (L.N i) → Finset (ZMod qS))
    (hA : ∀ e e', e ≠ e' → Disjoint (A e) (A e')) (T : Finset (Fin L.K))
    (f : LegIdx L.K → Fin (2 ^ 256)) (e : Fin (L.N i)) (X : Finset (Fin L.K)) :
    legHit L i A T f = some (e, X) ↔ X ∈ legCand L i T ∧
      legCh i (legRes f (legPiv i)) (legRes f (legPlc X)) ∈ A e ∧
      ∀ X' ∈ legCand L i T, legRank X' < legRank X →
        ∀ e', legCh i (legRes f (legPiv i)) (legRes f (legPlc X')) ∉ A e' := by
  unfold legHit
  split_ifs with h
  · obtain ⟨hc, ⟨e0, he0⟩, hmin⟩ := h.choose_spec
    have he0' := h.choose_spec.2.1.choose_spec
    generalize h.choose_spec.2.1.choose = e1 at he0'
    generalize h.choose = X0 at hc he0' hmin
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨hc, he0', fun X' hX' hlt e' he' => absurd (hmin X' hX' ⟨e', he'⟩) (not_le.2 hlt)⟩
    · rintro ⟨hXc, hXe, hlt⟩
      have h1 : legRank X0 ≤ legRank X := hmin X hXc ⟨e, hXe⟩
      have h2 : legRank X ≤ legRank X0 := by
        by_contra hn
        exact hlt X0 hc (not_le.1 hn) e1 he0'
      have hX : X0 = X := legRank_injective _ (le_antisymm h1 h2)
      subst hX
      refine ⟨?_, rfl⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hA _ _ hne) he0' hXe
  · refine ⟨fun h' => absurd h' (by simp), fun ⟨hXc, hXe, hlt⟩ => ?_⟩
    refine (h ⟨X, hXc, ⟨e, hXe⟩, fun X' hX' ⟨e', he'⟩ => ?_⟩).elim
    by_contra hn
    exact hlt X' hX' (not_le.1 hn) e' he'

theorem legHit_mem (L : Script.Legacy) (i : Fin 4) (A : Fin (L.N i) → Finset (ZMod qS))
    (T : Finset (Fin L.K)) (f : LegIdx L.K → Fin (2 ^ 256))
    (r : Fin (L.N i) × Finset (Fin L.K)) (h : legHit L i A T f = some r) :
    r.2 ∈ legCand L i T := by
  unfold legHit at h
  split_ifs at h with hc
  · rw [← Option.some.inj h]
    exact hc.choose_spec.1

theorem legDefault_mem (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K))
    (h : (legCand L i T).Nonempty) : legDefault L i T ∈ legCand L i T := by
  unfold legDefault
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

theorem legOneHit_mem (L : Script.Legacy) (i : Fin 4) (j : ℕ) (s : ZMod qS)
    (T : Finset (Fin L.K)) (F : LegIdx L.K → Fin (2 ^ 256)) (h : (legCand L i T).Nonempty) :
    legOneHit L i j s T F ∈ legCand L i T := by
  unfold legOneHit
  cases hh : legHit L i (legOne L i j s) T F with
  | none => exact legDefault_mem L i T h
  | some r => exact legHit_mem L i _ T F r hh

theorem legCand_card (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K))
    (hT : T.card = L.G i) : (legCand L i T).card = legM L i := by
  classical
  unfold legCand legM
  by_cases h0 : i = 0
  · simp [h0]
  · have hf : (Finset.univ.powersetCard (L.ti i)).filter (fun X => Disjoint X T) =
        (Finset.univ \ T).powersetCard (L.ti i) := by
      ext X
      simp [Finset.mem_powersetCard, Finset.subset_sdiff, and_comm]
    simp only [h0, ↓reduceIte, hf, Finset.card_powersetCard, Finset.card_univ_sdiff, hT]
    simp

theorem legCand_nonempty (L : Script.Legacy) (hL : L.Ok) (i : Fin 4) (T : Finset (Fin L.K))
    (hT : T.card = L.G i) : (legCand L i T).Nonempty := by
  rw [← Finset.card_pos, legCand_card L i T hT]
  unfold legM
  split_ifs with h0
  · exact Nat.one_pos
  · apply Nat.choose_pos
    have h1 : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → L.G j + L.ti j ≤ L.tsum := by
      intro j hj1 hj3
      interval_cases j <;>
        simp [Script.Legacy.G, Script.Legacy.ti, Script.Legacy.tsum, List.range_succ]; omega
    have h2 := h1 i (Nat.one_le_iff_ne_zero.2 fun h => h0 (Fin.ext h)) (by omega)
    have := hL.t_le
    omega

end Introspection.PQSB
