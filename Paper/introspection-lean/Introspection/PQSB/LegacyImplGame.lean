import Introspection.PQSB.LegacyImplBasic
import Introspection.PQSB.AliasLayout

/-! The extraction of `LegacyImpl.lean` as an output of the chain game.

    * `Legacy.ValidOp`: one opening `((entry, depth), value)` that `Chain.ValidA` with the alias
      openings of PQSB-legacy (`legacyAlias`) accepts as a component: a regular opening of the
      chain of its entry, or an alias opening `SHA1(Σ) = C_e` of a list entry at depth 3.
    * `Legacy.implExt`: the `4 + t_1 + t_2 + t_3` openings that the extraction finds in a
      witness (`Legacy.op0`, `Legacy.certList`), slot 0's repeated past the end of the list
      (after an alias pair the list is shorter). It reads the witness without a query and does
      not read its top item, the co-signature (`implExt_cons`).
    * `Legacy.rep0Ext`: slot 0's opening in every component (the reduction's fallback). -/
namespace Introspection.PQSB.Script
open Impl Introspection.Malleable.Chain

namespace Legacy
variable (L : Legacy)

/-- An opening that `Chain.ValidA` (alias `legacyAlias`) accepts as one component. -/
def ValidOp (H : Point → Answer) (p : Fin (L.S + L.K) → Bytes) (x : (ℕ × ℕ) × Bytes) : Prop :=
  ∃ hx : x.1.1 < L.S + L.K,
    (x.1.2 < legacyLen L.S L.K ⟨x.1.1, hx⟩ ∧
      walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H ⟨x.1.1, hx⟩ x.1.2
        (legacyLen L.S L.K ⟨x.1.1, hx⟩ - x.1.2) x.2 = p ⟨x.1.1, hx⟩) ∨
    AliasOpen (legacyLen L.S L.K) (legacyAlias L.S L.K) H p (⟨x.1.1, hx⟩, x.1.2) x.2

/-- An opening's selection in the chain game (entry 0 past the last entry). -/
def toSel (h0 : 0 < L.N 0) (x : ℕ × ℕ) : Sel (L.S + L.K) :=
  (if h : x.1 < L.S + L.K then ⟨x.1, h⟩ else ⟨0, by unfold Legacy.S; omega⟩, x.2)

/-- The openings of the extraction as `4 + t_1 + t_2 + t_3` components. -/
def implExt (h0 : 0 < L.N 0) (w : Stack) :
    (Fin (4 + L.tsum) → Sel (L.S + L.K)) × (Fin (4 + L.tsum) → Bytes) :=
  (fun i => L.toSel h0 ((L.op0 w :: L.certList w).getD i (L.op0 w)).1,
    fun i => ((L.op0 w :: L.certList w).getD i (L.op0 w)).2)

/-- Slot 0's opening in every component. -/
def rep0Ext (h0 : 0 < L.N 0) (w : Stack) :
    (Fin (4 + L.tsum) → Sel (L.S + L.K)) × (Fin (4 + L.tsum) → Bytes) :=
  (fun _ => L.toSel h0 (L.op0 w).1, fun _ => (L.op0 w).2)

/-- The extraction does not read the co-signature. -/
theorem implExt_cons (h0 : 0 < L.N 0) (c c' : Bytes) (g : Stack) :
    L.implExt h0 (c :: g) = L.implExt h0 (c' :: g) := rfl

theorem getD_mem_cons {α : Type} (l : List α) (d : α) (i : ℕ) : l.getD i d ∈ d :: l := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => simp [List.mem_of_getElem? hi]

theorem validA_of_validOp (h0 : 0 < L.N 0) {H : Point → Answer} {p : Fin (L.S + L.K) → Bytes}
    {t : ℕ} {f : Fin t → (ℕ × ℕ) × Bytes} (h : ∀ i, L.ValidOp H p (f i)) :
    ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
      (legacyAlias L.S L.K) H p (fun i => L.toSel h0 (f i).1) (fun i => (f i).2) := by
  intro i
  obtain ⟨hx, hv⟩ := h i
  simpa [toSel, hx] using hv

/-- Every opening valid: `implExt` is a valid output of `Chain.ValidA`. -/
theorem validA_implExt (h0 : 0 < L.N 0) {H : Point → Answer} {p : Fin (L.S + L.K) → Bytes}
    {w : Stack} (h : ∀ x ∈ L.op0 w :: L.certList w, L.ValidOp H p x) :
    ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
      (legacyAlias L.S L.K) H p (L.implExt h0 w).1 (L.implExt h0 w).2 :=
  L.validA_of_validOp h0 (f := fun i => (L.op0 w :: L.certList w).getD i (L.op0 w)) fun i => by
    rcases List.mem_cons.mp (getD_mem_cons (L.op0 w :: L.certList w) (L.op0 w) i) with h' | h'
    · rw [h']
      exact h _ List.mem_cons_self
    · exact h _ h'

theorem validA_rep0Ext (h0 : 0 < L.N 0) {H : Point → Answer} {p : Fin (L.S + L.K) → Bytes}
    {w : Stack} (h : L.ValidOp H p (L.op0 w)) :
    ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
      (legacyAlias L.S L.K) H p (L.rep0Ext h0 w).1 (L.rep0Ext h0 w).2 :=
  L.validA_of_validOp h0 (f := fun _ => L.op0 w) fun _ => h

end Legacy

/-- A 20-byte commitment that the builder accepts (not in `Dset`) is not strict DER. -/
theorem not_der_of_not_mem_Dset {c : Bytes} (h20 : c.val.length = 20) (hD : c ∉ Dset) :
    isStrictDer c.val = false := by
  cases hc : isStrictDer c.val
  · rfl
  · exact absurd (by simp [Dset, h20, hc]) hD

/-- A commitment of PQSB-legacy has 20 bytes: its last link is SHA1 or RIPEMD160. -/
theorem legacy_pkOf_length {S K : ℕ} (H : Point → Answer) (x : Fin (S + K) → Bytes)
    (e : Fin (S + K)) :
    (pkOf (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) H x e).val.length = 20 := by
  obtain ⟨j, hj⟩ : ∃ j, legacyLen S K e = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (legacy_hlen S K e)).symm⟩
  have ht := (legacy_shaped S K e).2
  rw [hj, Nat.add_sub_cancel] at ht
  simp only [pkOf, hj, walk_succ, Nat.zero_add, dec]
  exact length_read_of_ne ht _

end Introspection.PQSB.Script
