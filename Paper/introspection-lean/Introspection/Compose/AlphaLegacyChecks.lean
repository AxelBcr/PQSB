import Introspection.Compose.AlphaLegacySlots

/-! `ForgerBound` of PQSB-legacy, step 3: from the signature checks to the relaxed
    predicate (`relaxed_of_ecdsa`, `slot_relaxed`), the digests of the checks and the released
    entries (`a_inj`). Used by `AlphaLegacyForger.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace LegacyForger

/-! ## From the signature checks to the relaxed predicate -/

private theorem dig_self {y : Fin 256 → ZMod qS} (v : Fin 256) :
    _root_.PQSB.dig y v (y 1) = y v := by
  unfold _root_.PQSB.dig
  split_ifs with h
  · rw [h]
  · rfl

section ecdsa
variable {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
  (C : _root_.PQSB.CurveData qS Pt)

/-- Four ECDSA checks of the opening `Σ` of `s` and of a signature `T` under two keys, at two
    digest tables, give the relaxed predicate of `pqsb-lean`. -/
theorem relaxed_of_ecdsa (hr : C.r.val = _root_.PQSB.secpR) (key : Bytes → Option Pt)
    {s : ℕ} (hsq : s < qS) {D : ℕ} (y0 y1 : Fin 256 → ZMod qS)
    {Sg T A B : Bytes} (hSg : Sg = opening s) (hT : T.val.length ≤ D)
    (h1 : EcdsaOk C key y1 Sg A) (h2 : EcdsaOk C key y0 Sg B)
    (h3 : EcdsaOk C key y1 T B) (h4 : EcdsaOk C key y0 T A) :
    _root_.PQSB.RelaxedAccepts C D (s : ZMod qS) y0 y1 (y0 1) (y1 1) := by
  have hq256 : qS < 2 ^ 256 := _root_.PQSB.secpQ_range.2
  have hrF : rFix < 2 ^ 256 := by norm_num [rFix]
  have hs256 : s < 2 ^ 256 := lt_trans hsq hq256
  have hop : (opening s).val = derSig rFix s 1 := opening_val hs256
  obtain ⟨-, -, A1, x1, t1, v1, hA1, hs1, hx1, hx1q, ht1, -, e1⟩ := h1
  obtain ⟨-, -, B2, x2, t2, v2, hB2, hs2, hx2, hx2q, ht2, -, e2⟩ := h2
  obtain ⟨-, -, B3, x3, t3, v3, hB3, hs3, hx3, hx3q, ht3, ht3q, e3⟩ := h3
  obtain ⟨-, -, A4, x4, t4, v4, hA4, hs4, hx4, hx4q, ht4, -, e4⟩ := h4
  subst hSg
  obtain ⟨hx1', ht1', hv1'⟩ := derSig_inj hrF (lt_trans hx1q hq256) (hop.symm.trans hs1)
  obtain ⟨hx2', ht2', hv2'⟩ := derSig_inj hrF (lt_trans hx2q hq256) (hop.symm.trans hs2)
  obtain ⟨hx34, ht34, hv34⟩ := derSig_inj (lt_trans hx3q hq256) (lt_trans hx4q hq256)
    (hs3.symm.trans hs4)
  have hAA : A1 = A4 := Option.some.inj (hA1.symm.trans hA4)
  have hBB : B2 = B3 := Option.some.inj (hB2.symm.trans hB3)
  have hrC : ((rFix : ℕ) : ZMod qS) = C.r := by
    rw [show rFix = _root_.PQSB.secpR from rfl, ← hr]
    exact ZMod.natCast_zmod_val C.r
  rw [← hx1', ← ht1', ← hv1', hrC] at e1
  rw [← hx2', ← ht2', ← hv2', hrC] at e2
  rw [← hx34, ← ht34, ← hv34, ← hAA] at e4
  rw [← hBB] at e3
  refine ⟨A1, B2, x3, t3, v3, hx3, hx3q, ht3, ht3q, ?_, e1, e2, ?_, ?_⟩
  · have := length_derSig (x := x3) (t := t3) hx3 ht3 v3
    rw [← hs3] at this
    omega
  · rw [dig_self]
    exact e3
  · rw [dig_self]
    exact e4

end ecdsa

/-- The first and the last signature of a multisig with the same digest. -/
private theorem ms_ends {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt)
    (dg : Fin 256 → ZMod qS) (T σ B A : Bytes) (l pubs : List Bytes)
    (h : (T :: l ++ [σ]).length = (B :: pubs ++ [A]).length ∧
      ∀ (m : ℕ) (hs : m < (T :: l ++ [σ]).length) (hk : m < (B :: pubs ++ [A]).length),
        EcdsaOk C key dg (T :: l ++ [σ])[m] (B :: pubs ++ [A])[m]) :
    EcdsaOk C key dg T B ∧ EcdsaOk C key dg σ A := by
  obtain ⟨hlen, hP⟩ := h
  simp only [List.length_append, List.length_cons] at hlen
  have hpl : pubs.length = l.length := by omega
  refine ⟨?_, ?_⟩
  · have := hP 0 (by simp) (by simp)
    simpa using this
  · have := hP (l.length + 1) (by simp) (by simp [hpl])
    simpa [hpl] using this

/-! ## The digests of the checks -/

theorem pcRep_ge (L : Script.Legacy) (h0 : 0 < L.N 0) (i : ℕ) : 30 ≤ L.pcRep i := by
  unfold Script.Legacy.pcRep
  omega

private theorem pcRep_mono (L : Script.Legacy) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    L.pcRep a ≤ L.pcRep b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => rw [Script.Legacy.pcRep_succ L (by omega)]; omega

/-- The multisig of slot `i` reads the digests after one separator. -/
private theorem legacySeg_ms (L : Script.Legacy) (h0 : 0 < L.N 0) {i : ℕ} (hi1 : 1 ≤ i)
    (hi3 : i ≤ 3) : legacySeg L (L.pcRep i + (L.repC i).length - 1) = 1 := by
  have h1 := pcRep_ge L h0 i
  have h2 := Script.Legacy.pcRep_succ L hi1
  have h3 := pcRep_mono L (a := i + 1) (b := 4) (by omega) (by omega)
  unfold legacySeg
  split_ifs with ha hb
  · exfalso; omega
  · rfl
  · exfalso; omega

/-- The crossed block of slot `i` reads the digests after `i + 1` separators. -/
private theorem legacySeg_cross (L : Script.Legacy) (h0 : 0 < L.N 0) {i : ℕ} (hi1 : 1 ≤ i)
    (hi3 : i ≤ 3) (ι : Fin 5) (hι : (ι : ℕ) = i + 1) {r : ℕ} (hr : r = 9 ∨ r = 10) :
    legacySeg L (L.pcRep 4 + 11 * (i - 1) + r) = ι := by
  have h1 := pcRep_ge L h0 4
  unfold legacySeg
  split_ifs with ha hb
  · exfalso; omega
  · exfalso; omega
  · apply Fin.ext
    show min 4 (2 + (L.pcRep 4 + 11 * (i - 1) + r - L.pcRep 4 - 1) / 11) = (ι : ℕ)
    omega

/-- The dummies among the signatures of slot `i`'s multisig are its list entries. -/
theorem dummiesIn_eq {L : Script.Legacy} {J : Fin L.K → Bytes} (hJ : legacyDummyOk L J)
    {T σ : Bytes} {D : ℕ} (hT : T.val.length = D) (hDJ : ∀ x, (J x).val.length ≠ D)
    (hσ : 29 ≤ σ.val.length) {es : List ℕ} (hes : ∀ x ∈ es, x < L.K) :
    dummiesIn J (T :: es.reverse.map (L.JAt J) ++ [σ]) =
      Finset.univ.filter fun x : Fin L.K => (x : ℕ) ∈ es := by
  ext x
  simp only [dummiesIn, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
    List.mem_cons, List.mem_map, List.mem_reverse, List.not_mem_nil, or_false]
  constructor
  · rintro ((h | ⟨y, hy, hyx⟩) | h)
    · exact absurd (by rw [h, hT]) (hDJ x)
    · have hyK := hes y hy
      have hJy : L.JAt J y = J ⟨y, hyK⟩ := by simp [Script.Legacy.JAt, hyK]
      rw [hJy] at hyx
      rw [← hJ.1 hyx]
      exact hy
    · have := (hJ.2 x).2.2
      rw [h] at this
      omega
  · intro hx
    refine Or.inl (Or.inr ⟨x, hx, ?_⟩)
    simp [Script.Legacy.JAt]

/-- Slot `i` (1 to 3) of an accepted stack gives the relaxed predicate of `pqsb-lean`: the
    multisig at the end of its block and its crossed block check the opening `Σ_i` and `T_i`
    under `A_i` and `B_i` at the digests of `(1, X_i)` and `(i + 1, ∅)`, `X_i` the dummies of
    its list entries. -/
theorem slot_relaxed {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (key : Bytes → Option Pt) (L : Script.Legacy)
    (h0 : 0 < L.N 0) (J : Fin L.K → Bytes) (hJ : legacyDummyOk L J) (wd : LegacyDigests L.K)
    (H' : Point → Answer) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    {p : Fin (L.S + L.K) → Bytes} {w : Script.Stack} {st : Script.Impl.XState} {ee : ℕ}
    (hO : L.OrdOK p J ((legacyChecks C key L J).env H' wd) w st i (L.pcRep i) ee)
    (hcr : ((legacyChecks C key L J).env H' wd).sigOk (L.pcRep 4 + 11 * (i - 1) + 9)
        (Script.Impl.fld (L.grp w i) (3 * L.ti i + 3))
        (Script.Impl.fld (L.grp w i) (3 * L.ti i)) = true ∧
      ((legacyChecks C key L J).env H' wd).sigOk (L.pcRep 4 + 11 * (i - 1) + 10)
        (Script.Impl.fld (L.grp w i) (3 * L.ti i + 2))
        (Script.Impl.fld (L.grp w i) (3 * L.ti i + 1)) = true)
    {s : ℕ} (hsq : s < qS)
    (hSg : Script.Impl.fld (L.grp w i) (3 * L.ti i + 3) = opening s)
    (X : Finset (Fin L.K)) (hX : ∀ x : Fin L.K, (x : ℕ) ∈ L.es w st i ↔ x ∈ X)
    (ι : Fin 5) (hι : (ι : ℕ) = i + 1) {D : ℕ} (hD : D = L.Di i) :
    _root_.PQSB.RelaxedAccepts C D (s : ZMod qS) (legDig wd ι ∅) (legDig wd 1 X)
      (legDig wd ι ∅ 1) (legDig wd 1 X 1) := by
  classical
  obtain ⟨-, -, -, hxK, -, -, hTlen, hms⟩ := hO
  have hms' := @of_decide_eq_true _ (Classical.propDecidable _) hms
  obtain ⟨hTB, hSgA⟩ := ms_ends C key _ _ _ _ _ _ _ hms'
  have hDJ : ∀ x, (J x).val.length ≠ L.Di i := by
    intro x
    have := (hJ.2 x).2.1 ⟨i, by omega⟩
    simpa [Script.Legacy.Di, show i < 4 by omega] using this
  have hσ29 : 29 ≤ (Script.Impl.fld (L.grp w i) (3 * L.ti i + 3)).val.length := by
    rw [hSg]
    exact length_opening s
  have hdum := dummiesIn_eq hJ hTlen hDJ hσ29 (fun x hx => (hxK x hx).1)
  rw [legacySeg_ms L h0 hi1 hi3, hdum] at hTB hSgA
  have hXe : Finset.univ.filter (fun x : Fin L.K => (x : ℕ) ∈ L.es w st i) = X := by
    ext x
    simp [hX]
  rw [hXe] at hTB hSgA
  have hc1 := @of_decide_eq_true _ (Classical.propDecidable _) hcr.1
  have hc2 := @of_decide_eq_true _ (Classical.propDecidable _) hcr.2
  rw [legacySeg_cross L h0 hi1 hi3 ι hι (Or.inl rfl)] at hc1
  rw [legacySeg_cross L h0 hi1 hi3 ι hι (Or.inr rfl)] at hc2
  exact relaxed_of_ecdsa C hr key hsq (legDig wd ι ∅) (legDig wd 1 X) hSg
    (by rw [hD]; exact hTlen.le) hSgA hc1 hTB hc2

/-! ## The released entries -/

private theorem xs_disj (xs : Fin 3 → List ℕ) (hnd : ((List.finRange 3).flatMap xs).Nodup) :
    ∀ a b : Fin 3, a ≠ b → ∀ x ∈ xs a, x ∉ xs b := by
  have h : (List.finRange 3).flatMap xs = xs 0 ++ xs 1 ++ xs 2 := by simp [List.finRange_succ]
  rw [h, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, d01⟩, -, d012⟩ := hnd
  intro a b hab x hxa hxb
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | exact d01 x hxa x hxb rfl
    | exact d01 x hxb x hxa rfl
    | exact d012 x (List.mem_append_left _ hxa) x hxb rfl
    | exact d012 x (List.mem_append_left _ hxb) x hxa rfl
    | exact d012 x (List.mem_append_right _ hxa) x hxb rfl
    | exact d012 x (List.mem_append_right _ hxb) x hxa rfl

/-- The script codes of the eight digests are distinct. -/
theorem a_inj (L : Script.Legacy) (htpos : ∀ j, 0 < L.t j) (xs : Fin 3 → List ℕ)
    (hxl : ∀ j, (xs j).length = L.t j) (hnd : ((List.finRange 3).flatMap xs).Nodup)
    (hxK : ∀ j, ∀ x ∈ xs j, x < L.K) : Function.Injective (Sum.elim (a0Of L) (a1Of L xs)) := by
  have hne : ∀ j : Fin 3, (Finset.univ.filter fun x : Fin L.K => (x : ℕ) ∈ xs j).Nonempty := by
    intro j
    have hl : xs j ≠ [] := by
      intro h
      have h1 := hxl j
      have h2 := htpos j
      rw [h] at h1
      simp at h1
      omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hl
    exact ⟨⟨x, hxK j x hx⟩, by simp [hx]⟩
  have hdis : ∀ a b : Fin 3, a ≠ b →
      Disjoint (Finset.univ.filter fun x : Fin L.K => (x : ℕ) ∈ xs a)
        (Finset.univ.filter fun x : Fin L.K => (x : ℕ) ∈ xs b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
    exact xs_disj xs hnd a b hab x hxa hxb
  have h01 : ∀ i j : Fin 4, a0Of L i ≠ a1Of L xs j := by
    intro i j h
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [a0Of, a1Of] at h
    · simp only [a0Of, a1Of, Fin.cons_succ, Prod.mk.injEq] at h
      exact (hne j').ne_empty h.2.symm
  have h11 : ∀ i j : Fin 4, a1Of L xs i = a1Of L xs j → i = j := by
    intro i j h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · simp [a1Of] at h
    · simp [a1Of] at h
    · simp only [a1Of, Fin.cons_succ, Prod.mk.injEq, true_and] at h
      by_contra hne'
      have hij : i' ≠ j' := fun hh => hne' (by rw [hh])
      obtain ⟨x, hx⟩ := hne i'
      have hx' : x ∈ (Finset.univ.filter fun x : Fin L.K => (x : ℕ) ∈ xs j') := h ▸ hx
      exact Finset.disjoint_left.mp (hdis i' j' hij) hx hx'
  intro u v huv
  rcases u with i | i <;> rcases v with j | j
  · simp only [Sum.elim_inl, a0Of, Prod.mk.injEq, and_true] at huv
    rw [Fin.succ_injective _ huv]
  · exact absurd huv (h01 i j)
  · exact absurd huv.symm (h01 j i)
  · rw [h11 i j huv]

/-- The three lists of the slots are pairwise disjoint when the two later ones avoid the
    entries taken before. -/
theorem disj_of_three {E1 E2 E3 : List ℕ} (d12 : ∀ x ∈ E2, x ∉ E1)
    (d13 : ∀ x ∈ E3, x ∉ E1) (d23 : ∀ x ∈ E3, x ∉ E2) :
    ∀ a b : Fin 3, a ≠ b →
      Disjoint (![E1, E2, E3] a).toFinset (![E1, E2, E3] b).toFinset := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [List.mem_toFinset] at hxa hxb
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | exact d12 x hxa hxb
    | exact d12 x hxb hxa
    | exact d13 x hxa hxb
    | exact d13 x hxb hxa
    | exact d23 x hxa hxb
    | exact d23 x hxb hxa

end LegacyForger
end Introspection.PQSB
