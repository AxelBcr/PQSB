import Introspection.Compose.AlphaLegacyCount
import Introspection.Compose.AlphaGate
import Introspection.Compose.AlphaGuard
import Introspection.PQSB.LegacyImpl
import PQSB.Legacy

/-! `ForgerBound` of PQSB-legacy, step 1: the entries of the layout, the released
    selection of an extraction and what it follows (`follows_sel`, `follows_scalar`,
    `follows_list`). Used by `AlphaLegacyForger.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace LegacyForger

/-! ## The entries of the layout -/

section vectors
variable (L : Script.Legacy)

theorem off_one : L.off 1 = L.N 0 := by
  have h : L.off 1 = L.off 0 + L.Ni 0 := L.off_succ 0
  have h1 : L.off 0 = 0 := rfl
  have h2 : L.Ni 0 = L.N 0 := rfl
  omega

private theorem off_le_S {b : ℕ} (hb : b ≤ 4) : L.off b ≤ L.S := by
  interval_cases b <;> simp [Script.Legacy.off, Script.Legacy.Ni, Script.Legacy.S,
    List.range_succ] <;> omega

theorem vecs_lt_S {i x : ℕ} (hi : i ≤ 3) (hx : x ∈ L.vecs 1 (i + 1)) : x < L.S := by
  have h1 := (mem_vecs L).mp hx
  have h2 := off_le_S L (b := i + 1) (by omega)
  omega

theorem exists_vec {x : ℕ} :
    ∀ i : ℕ, L.off 1 ≤ x → x < L.off (i + 1) →
      ∃ j, 1 ≤ j ∧ j ≤ i ∧ L.off j ≤ x ∧ x < L.off (j + 1)
  | 0, h1, h2 => by simp only [Nat.zero_add] at h2; omega
  | i + 1, h1, h2 => by
    by_cases h : x < L.off (i + 1)
    · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_vec i h1 h
      exact ⟨j, hj1, by omega, hj3, hj4⟩
    · exact ⟨i + 1, by omega, le_rfl, by omega, h2⟩

theorem e_lt (e : Fin 4 → ℕ) (he0 : e 0 < L.N 0)
    (hes : ∀ j : Fin 3, e j.succ ∈ L.vecs (j + 1) (j + 2)) (m : Fin 4) : e m < L.S := by
  refine Fin.cases ?_ (fun j => ?_) m
  · have : L.N 0 ≤ L.S := by unfold Script.Legacy.S; omega
    omega
  · have h1 := (mem_vecs L).mp (hes j)
    have h2 := off_le_S L (b := (j : ℕ) + 2) (by omega)
    omega

end vectors

/-! ## The released selection -/

/-- The entry `x` as an entry of the chain game (entry 0 past the last entry). -/
def fe (L : Script.Legacy) (h0 : 0 < L.N 0) (x : ℕ) : Fin (L.S + L.K) :=
  (L.toSel h0 (x, 0)).1

theorem toSel_fst {L : Script.Legacy} (h0 : 0 < L.N 0) {x d : ℕ} (hx : x < L.S + L.K) :
    ((L.toSel h0 (x, d)).1 : ℕ) = x := by
  simp [Script.Legacy.toSel, hx]

/-- The scalar of released slot `i` (0 if its secret is not an opening). -/
noncomputable def svOf (L : Script.Legacy) (h0 : 0 < L.N 0)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (e : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  (scalarOf (k.1 (fe L h0 (e i)))).getD 0

/-- The script codes of the digests `z0` of slot `i`: after `i + 1` separators, with no dummy
    deleted. -/
def a0Of (L : Script.Legacy) : Fin 4 → Fin 5 × Finset (Fin L.K) := fun i => (i.succ, ∅)

/-- The script codes of the digests `z1`: `(0, ∅)` for slot 0 (before the first separator);
    for slot `i + 1` the code after the first separator with the dummies of the released list
    entries `xs i` deleted. -/
def a1Of (L : Script.Legacy) (xs : Fin 3 → List ℕ) : Fin 4 → Fin 5 × Finset (Fin L.K) :=
  Fin.cons (0, ∅) fun j => (1, Finset.univ.filter fun x : Fin L.K => (x : ℕ) ∈ xs j)

theorem mem_a1_succ (L : Script.Legacy) (xs : Fin 3 → List ℕ) (j : Fin 3) (x : Fin L.K) :
    x ∈ (a1Of L xs j.succ).2 ↔ (x : ℕ) ∈ xs j := by
  simp [a1Of]

/-- Every released component is a scalar opening of some `e m` at depth 0 or a list opening of
    an entry of some `xs m` at depth `m`. -/
private def RelCases (L : Script.Legacy) {t : ℕ} (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ)
    (rel : Fin t → Sel (L.S + L.K)) : Prop :=
  ∀ j, (∃ m : Fin 4, ((rel j).1 : ℕ) = e m ∧ (rel j).2 = 0) ∨
    ∃ m : Fin 3, ∃ x ∈ xs m, ((rel j).1 : ℕ) = L.S + x ∧ (rel j).2 = m

theorem relCases_legacySelOf (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ)
    (xs : Fin 3 → List ℕ) (he0 : e 0 < L.N 0)
    (hes : ∀ j : Fin 3, e j.succ ∈ L.vecs (j + 1) (j + 2)) (hxK : ∀ j, ∀ x ∈ xs j, x < L.K) :
    RelCases L e xs (legacySelOf L h0 e xs) := by
  intro j
  have helt := e_lt L e he0 hes
  obtain ⟨y, hy, hjy⟩ : ∃ y ∈ (e 0, 0) :: (e 0, 0) :: (List.finRange 3).flatMap
      (fun j : Fin 3 => (e j.succ, 0) :: (xs j).map fun x => (L.S + x, (j : ℕ))),
      legacySelOf L h0 e xs j = L.toSel h0 y :=
    ⟨_, Script.Legacy.getD_mem_cons _ _ _, rfl⟩
  rw [hjy]
  simp only [List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hy
  rcases hy with rfl | rfl | ⟨m, rfl | ⟨x, hx, rfl⟩⟩
  · exact Or.inl ⟨0, toSel_fst h0 (by have := helt 0; omega), rfl⟩
  · exact Or.inl ⟨0, toSel_fst h0 (by have := helt 0; omega), rfl⟩
  · exact Or.inl ⟨m.succ, toSel_fst h0 (by have := helt m.succ; omega), rfl⟩
  · exact Or.inr ⟨m, x, hx, toSel_fst h0 (by have := hxK m x hx; omega), rfl⟩

/-- A request that follows from released components. -/
theorem follows_sel {L : Script.Legacy} {t : ℕ} (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (sel : Fin t → Sel (L.S + L.K))
    {n : Sel (L.S + L.K)} {y : Bytes}
    (h : Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
      (fun j => some (sel j, walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H (sel j).1 0
        (min (sel j).2 (legacyLen L.S L.K (sel j).1)) (k.1 (sel j).1))) n y) :
    ∃ j, (sel j).1 = n.1 ∧ (sel j).2 ≤ n.2 ∧
      walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H n.1 (sel j).2 (n.2 - (sel j).2)
        (walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H n.1 0
          (min (sel j).2 (legacyLen L.S L.K n.1)) (k.1 n.1)) = y := by
  obtain ⟨j, d', r, hj, hd, hw⟩ := h
  obtain ⟨hs, hr⟩ := Prod.mk.inj (Option.some.inj hj)
  have h1 : (sel j).1 = n.1 := by rw [hs]
  have h2 : (sel j).2 = d' := by rw [hs]
  rw [h1, h2] at hr
  refine ⟨j, h1, by rw [h2]; exact hd, ?_⟩
  rw [h2, hr]
  exact hw

section follows
variable {L : Script.Legacy} (h0 : 0 < L.N 0) {H : Point → Answer}
  {k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)} {e : Fin 4 → ℕ}
  {xs : Fin 3 → List ℕ} {t : ℕ} {rel : Fin t → Sel (L.S + L.K)}

/-- A scalar opening that follows from the released components is a released scalar. -/
theorem follows_scalar (hrel : RelCases L e xs rel) {ee : ℕ} (hee : ee < L.S)
    {σ : Bytes}
    (hF : Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
      (fun j => some (rel j, walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H (rel j).1 0
        (min (rel j).2 (legacyLen L.S L.K (rel j).1)) (k.1 (rel j).1)))
      (L.toSel h0 (ee, 0)) σ) :
    (∃ m : Fin 4, ee = e m) ∧ σ = k.1 (fe L h0 ee) := by
  obtain ⟨j, h1, h2, h3⟩ := follows_sel H k rel hF
  have hv : ((rel j).1 : ℕ) = ee := by rw [h1]; exact toSel_fst h0 (by omega)
  have h2' : (rel j).2 = 0 := Nat.le_zero.mp h2
  refine ⟨?_, ?_⟩
  · rcases hrel j with ⟨m, hm1, -⟩ | ⟨m, x, hx, hm1, -⟩
    · exact ⟨m, hv.symm.trans hm1⟩
    · omega
  · rw [← h3]
    have hts : (L.toSel h0 (ee, 0)).2 = 0 := rfl
    simp only [h2', hts, fe, Nat.sub_self, Nat.zero_min, walk_zero]

/-- A list opening that follows from the released components is of a released entry, at a
    depth that is at most the one asked for. -/
theorem follows_list (hrel : RelCases L e xs rel) (helt : ∀ m, e m < L.S) {x d : ℕ}
    (hx : x < L.K) {σ : Bytes}
    (hF : Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
      (fun j => some (rel j, walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H (rel j).1 0
        (min (rel j).2 (legacyLen L.S L.K (rel j).1)) (k.1 (rel j).1)))
      (L.toSel h0 (L.S + x, d)) σ) :
    ∃ m : Fin 3, x ∈ xs m ∧ (m : ℕ) ≤ d := by
  obtain ⟨j, h1, h2, -⟩ := follows_sel H k rel hF
  have hv : ((rel j).1 : ℕ) = L.S + x := by rw [h1]; exact toSel_fst h0 (by omega)
  have h2' : (rel j).2 ≤ d := h2
  rcases hrel j with ⟨m, hm1, hm2⟩ | ⟨m, x', hx', hm1, hm2⟩
  · have := helt m
    omega
  · have hxx : x' = x := by omega
    exact ⟨m, hxx ▸ hx', by omega⟩

end follows

end LegacyForger
end Introspection.PQSB
