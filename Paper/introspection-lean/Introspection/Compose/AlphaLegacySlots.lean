import Introspection.Compose.AlphaLegacyEntries

/-! `ForgerBound` of PQSB-legacy, step 2: one component of `ValidA` and the slots of the
    certificate (`compQ_of_mem`, `cert_scalar`). Used by `AlphaLegacyForger.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace LegacyForger

/-! ## One component of `ValidA`, and what the extraction's components satisfy -/

/-- One component of `ValidA`: a regular opening, or an alias opening. -/
def VA (L : Script.Legacy) (H : Point → Answer) (p : Fin (L.S + L.K) → Bytes)
    (n : Sel (L.S + L.K)) (s : Bytes) : Prop :=
  (n.2 < legacyLen L.S L.K n.1 ∧
    walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H n.1 n.2
      (legacyLen L.S L.K n.1 - n.2) s = p n.1) ∨
  AliasOpen (legacyLen L.S L.K) (legacyAlias L.S L.K) H p n s

/-- A component of the extraction is a valid opening that follows from the released ones. -/
def CompQ (L : Script.Legacy) (h0 : 0 < L.N 0) (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) {t : ℕ}
    (rel : Fin t → Sel (L.S + L.K)) (x : (ℕ × ℕ) × Bytes) : Prop :=
  Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
    (fun j => some (rel j, walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H (rel j).1 0
      (min (rel j).2 (legacyLen L.S L.K (rel j).1)) (k.1 (rel j).1)))
    (L.toSel h0 x.1) x.2 ∧ VA L H k.2 (L.toSel h0 x.1) x.2

/-- An alias opening of a list entry that follows from the released components is the alias
    opening of its own chain, which `LegacyKeyOk` excludes. -/
theorem alias_absurd {L : Script.Legacy} (h0 : 0 < L.N 0) {H : Point → Answer}
    {k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)} {t : ℕ}
    (rel : Fin t → Sel (L.S + L.K)) (hk : LegacyKeyOk L H k) {e' : ℕ} (he' : e' < L.K)
    {σ : Bytes}
    (hF : Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
      (fun j => some (rel j, walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H (rel j).1 0
        (min (rel j).2 (legacyLen L.S L.K (rel j).1)) (k.1 (rel j).1)))
      (L.toSel h0 (L.S + e', 3)) σ)
    (hV : VA L H k.2 (L.toSel h0 (L.S + e', 3)) σ) : False := by
  have hx : L.S + e' < L.S + L.K := by omega
  have hn : L.toSel h0 (L.S + e', 3) = (⟨L.S + e', hx⟩, 3) := by
    simp [Script.Legacy.toSel, hx]
  rw [hn] at hF hV
  obtain ⟨j, -, h2, h3⟩ := follows_sel H k rel hF
  have hlen : legacyLen L.S L.K ⟨L.S + e', hx⟩ = 3 := by simp [legacyLen]
  have h2' : (rel j).2 ≤ 3 := h2
  have h3' : walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H ⟨L.S + e', hx⟩
      (rel j).2 (3 - (rel j).2) (walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
        ⟨L.S + e', hx⟩ 0 (min (rel j).2 3) (k.1 ⟨L.S + e', hx⟩)) = σ := by
    simpa only [hlen] using h3
  rw [Nat.min_eq_left h2'] at h3'
  have hσ : σ = walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H ⟨L.S + e', hx⟩ 0 3
      (k.1 ⟨L.S + e', hx⟩) := by
    rw [← h3']
    have := walk_add (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H ⟨L.S + e', hx⟩ 0
      (rel j).2 (3 - (rel j).2) (k.1 ⟨L.S + e', hx⟩)
    rw [Nat.zero_add, Nat.add_sub_cancel' h2'] at this
    exact this.symm
  rcases hV with ⟨hlt, -⟩ | hA
  · simp only [hlen] at hlt
    omega
  · exact hk.2.2 ⟨L.S + e', hx⟩ (by simp) (hσ ▸ hA)

/-- The components of the extraction are components of `implExt`. -/
theorem compQ_of_mem {L : Script.Legacy} (h0 : 0 < L.N 0) {H : Point → Answer}
    {k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)} {t : ℕ}
    {rel : Fin t → Sel (L.S + L.K)} {w : Script.Stack}
    (hlen : (L.op0 w :: L.certList w).length ≤ 4 + L.tsum)
    (hva : ∀ i : Fin (4 + L.tsum), VA L H k.2 ((L.implExt h0 w).1 i) ((L.implExt h0 w).2 i))
    (hfol : ∀ i : Fin (4 + L.tsum),
      Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
        (fun j => some (rel j, walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
          (rel j).1 0 (min (rel j).2 (legacyLen L.S L.K (rel j).1)) (k.1 (rel j).1)))
        ((L.implExt h0 w).1 i) ((L.implExt h0 w).2 i)) :
    ∀ x ∈ L.op0 w :: L.certList w, CompQ L h0 H k rel x := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  have hget : (L.op0 w :: L.certList w).getD i (L.op0 w) = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hix]
  have h1 := hfol ⟨i, lt_of_lt_of_le hi hlen⟩
  have h2 := hva ⟨i, lt_of_lt_of_le hi hlen⟩
  simp only [Script.Legacy.implExt, hget] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The slots of the certificate -/

private theorem exists_mem_zip {α β : Type} :
    ∀ (l : List α) (m : List β), l.length = m.length → ∀ x ∈ l, ∃ y, (x, y) ∈ l.zip m
  | [], _, _, x, hx => absurd hx (by simp)
  | a :: l, b :: m, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := exists_mem_zip l m (by simpa using h) x hx
      exact ⟨y, by simp [hy]⟩
  | _ :: _, [], h, _, _ => by simp at h

private theorem length_listTake (K : ℕ) :
    ∀ (ns u : List ℕ) (k : ℕ), (Script.Impl.listTake K u k ns).length = ns.length
  | [], _, _ => rfl
  | _ :: ns, u, k => by
    simp only [Script.Impl.listTake, List.length_cons, length_listTake K ns]

private theorem length_es (L : Script.Legacy) (w : Script.Stack) (st : Script.Impl.XState)
    (i : ℕ) : (L.es w st i).length = L.ti i := by
  simp [Script.Legacy.es, length_listTake, Script.Impl.idxNums]

private theorem length_slotList_le (L : Script.Legacy) (w : Script.Stack) (i : ℕ)
    (st : Script.Impl.XState) (kont : Script.Impl.XState → List ((ℕ × ℕ) × Bytes)) :
    (L.slotList w i st kont).length ≤ 1 + L.ti i + (kont (L.next w st i)).length := by
  unfold Script.Legacy.slotList
  rcases hT : L.target w st i with e' | ⟨jj, ee⟩ | _
  · simp
    omega
  · simp only [List.length_append, List.length_cons, List.length_map, List.length_zip,
      List.length_range, length_es]
    omega
  · simp

theorem length_cert_le (L : Script.Legacy) (w : Script.Stack) :
    (L.op0 w :: L.certList w).length ≤ 4 + L.tsum := by
  have h1 := length_slotList_le L w 1 L.st1
    (fun st2 => L.slotList w 2 st2 fun st3 => L.slotList w 3 st3 fun _ => [])
  have h2 := length_slotList_le L w 2 (L.next w L.st1 1)
    (fun st3 => L.slotList w 3 st3 fun _ => [])
  have h3 := length_slotList_le L w 3 (L.next w (L.next w L.st1 1) 2) (fun _ => [])
  have ht : L.ti 1 + L.ti 2 + L.ti 3 = L.tsum := rfl
  simp only [List.length_nil] at h3
  simp only [Script.Legacy.certList, List.length_cons]
  omega

private theorem region_sc {K : ℕ} {u sc : List ℕ} {m e : ℕ}
    (h : (Script.Impl.region K u sc)[m]? = some (.sc e)) :
    sc[m - (Script.Impl.auxTags K u).length - 1]? = some e := by
  unfold Script.Impl.region at h
  by_cases hm : m < (Script.Impl.auxTags K u).length
  · rw [List.getElem?_append_left hm] at h
    have hmem := List.mem_of_getElem? h
    simp only [Script.Impl.auxTags, List.mem_flatMap, List.mem_range] at hmem
    obtain ⟨e', -, hx⟩ := hmem
    split_ifs at hx <;> simp at hx
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨j, hj⟩ : ∃ j, m - (Script.Impl.auxTags K u).length = j := ⟨_, rfl⟩
    rcases j with _ | j
    · rw [hj] at h
      simp at h
    · rw [hj, List.getElem?_cons_succ, List.getElem?_map] at h
      obtain ⟨e', he', hee⟩ := Option.map_eq_some_iff.mp h
      cases hee
      rwa [show m - (Script.Impl.auxTags K u).length - 1 = j by omega]

private theorem target_scalar_get (L : Script.Legacy) {w : Script.Stack}
    {st : Script.Impl.XState} {i jj ee : ℕ} (h : L.target w st i = .scalar jj ee) :
    st.sc[jj]? = some ee := by
  unfold Script.Legacy.target at h
  rcases hm : (Script.Impl.region L.K st.u st.sc)[min (Script.Impl.num
      (Script.Impl.fld (L.grp w i) (3 * L.ti i + 4))) (L.cl i)]? with _ | x
  · simp [hm] at h
  · rcases x with e' | e' | _ | e'
    · simp [hm] at h
    · simp [hm] at h
    · simp [hm] at h
    · simp only [hm, Script.Impl.Target.scalar.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact region_sc hm

private theorem next_scalar (L : Script.Legacy) {w : Script.Stack} {st : Script.Impl.XState}
    {i jj ee : ℕ} (h : L.target w st i = .scalar jj ee) :
    L.next w st i = ⟨st.u ++ L.es w st i, st.sc.eraseIdx jj⟩ := by
  simp only [Script.Legacy.next, h]

/-- The slot is not an alias pair when no alias pair follows from the released components. -/
private theorem slot_scalar (L : Script.Legacy) (Q : (ℕ × ℕ) × Bytes → Prop)
    (hal : ∀ e' σ, e' < L.K → ¬ Q ((L.S + e', 3), σ))
    {p : Fin (L.S + L.K) → Bytes} {J : Fin L.K → Bytes} {env : Script.Env} {w : Script.Stack}
    {i pc : ℕ} {st : Script.Impl.XState} {kont : Script.Impl.XState → Prop}
    {kont' : Script.Impl.XState → List ((ℕ × ℕ) × Bytes)}
    (h : L.SlotOK p J env w i pc st kont) (hQ : ∀ x ∈ L.slotList w i st kont', Q x) :
    ∃ jj ee, L.target w st i = .scalar jj ee ∧ L.OrdOK p J env w st i pc ee ∧
      kont (L.next w st i) := by
  unfold Script.Legacy.SlotOK at h
  rcases hT : L.target w st i with e' | ⟨jj, ee⟩ | _ <;> rw [hT] at h <;> simp only at h
  · exfalso
    exact hal e' (Script.Impl.fld (L.grp w i) (3 * L.ti i + 3)) h.1
      (hQ _ (by simp only [Script.Legacy.slotList, hT, List.mem_singleton]))
  · exact ⟨jj, ee, rfl, h.1, h.2⟩

private theorem slot_Q (L : Script.Legacy) (Q : (ℕ × ℕ) × Bytes → Prop) {w : Script.Stack}
    {i : ℕ} {st : Script.Impl.XState}
    {kont' : Script.Impl.XState → List ((ℕ × ℕ) × Bytes)} {jj ee : ℕ}
    (hT : L.target w st i = .scalar jj ee)
    (hQ : ∀ x ∈ L.slotList w i st kont', Q x) :
    Q ((ee, 0), Script.Impl.fld (L.grp w i) (3 * L.ti i + 3)) ∧
    (∀ x ∈ L.es w st i, ∃ b, Q ((L.S + x, i - 1), b)) ∧
    ∀ y ∈ kont' (L.next w st i), Q y := by
  have hsl : L.slotList w i st kont' =
      ((ee, 0), Script.Impl.fld (L.grp w i) (3 * L.ti i + 3)) ::
        ((L.es w st i).zip ((List.range (L.ti i)).map fun k =>
          Script.Impl.fld (L.grp w i) (2 * L.ti i - 1 - k))).map
            (fun x => ((L.S + x.1, i - 1), x.2)) ++ kont' (L.next w st i) := by
    simp only [Script.Legacy.slotList, hT]
  rw [hsl] at hQ
  refine ⟨hQ _ (by simp), fun x hx => ?_, fun y hy => hQ _ (by simp [hy])⟩
  obtain ⟨b, hb⟩ := exists_mem_zip (L.es w st i) ((List.range (L.ti i)).map fun k =>
    Script.Impl.fld (L.grp w i) (2 * L.ti i - 1 - k)) (by simp [length_es]) x hx
  refine ⟨b, hQ _ ?_⟩
  simp only [List.mem_append, List.mem_cons, List.mem_map]
  exact Or.inl (Or.inr ⟨(x, b), hb, rfl⟩)

/-- Slot `i` in the ordinary case: its scalar entry, its checks, and what `Q` says of its
    openings. -/
private def SlotRes (L : Script.Legacy) (Q : (ℕ × ℕ) × Bytes → Prop)
    (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (env : Script.Env) (w : Script.Stack)
    (st : Script.Impl.XState) (i pc ee : ℕ) : Prop :=
  L.OrdOK p J env w st i pc ee ∧
    (∃ jj, L.target w st i = .scalar jj ee ∧ st.sc[jj]? = some ee ∧
      L.next w st i = ⟨st.u ++ L.es w st i, st.sc.eraseIdx jj⟩) ∧
    Q ((ee, 0), Script.Impl.fld (L.grp w i) (3 * L.ti i + 3)) ∧
    ∀ x ∈ L.es w st i, ∃ b, Q ((L.S + x, i - 1), b)

private theorem slot_res (L : Script.Legacy) (Q : (ℕ × ℕ) × Bytes → Prop)
    (hal : ∀ e' σ, e' < L.K → ¬ Q ((L.S + e', 3), σ))
    {p : Fin (L.S + L.K) → Bytes} {J : Fin L.K → Bytes} {env : Script.Env} {w : Script.Stack}
    {i pc : ℕ} {st : Script.Impl.XState} {kont : Script.Impl.XState → Prop}
    {kont' : Script.Impl.XState → List ((ℕ × ℕ) × Bytes)}
    (h : L.SlotOK p J env w i pc st kont) (hQ : ∀ x ∈ L.slotList w i st kont', Q x) :
    ∃ ee, SlotRes L Q p J env w st i pc ee ∧ kont (L.next w st i) ∧
      ∀ y ∈ kont' (L.next w st i), Q y := by
  obtain ⟨jj, ee, hT, hO, hk⟩ := slot_scalar L Q hal h hQ
  obtain ⟨hQ1, hQ2, hQ3⟩ := slot_Q L Q hT hQ
  exact ⟨ee, ⟨hO, ⟨jj, hT, target_scalar_get L hT, next_scalar L hT⟩, hQ1, hQ2⟩, hk, hQ3⟩

/-- The three slots of an accepted stack are in the ordinary case when no alias pair satisfies
    `Q`; they come with their scalar entries, the crossed blocks, and `Q` of their openings. -/
theorem cert_scalar (L : Script.Legacy) (Q : (ℕ × ℕ) × Bytes → Prop)
    (hal : ∀ e' σ, e' < L.K → ¬ Q ((L.S + e', 3), σ)) {pub : Bytes} {J : Fin L.K → Bytes}
    {p : Fin (L.S + L.K) → Bytes} {env : Script.Env} {w : Script.Stack}
    (h : L.CertOK pub J p env w) (hQ : ∀ x ∈ L.certList w, Q x) :
    ∃ ee1 ee2 ee3, SlotRes L Q p J env w L.st1 1 (L.pcRep 1) ee1 ∧
      SlotRes L Q p J env w (L.next w L.st1 1) 2 (L.pcRep 2) ee2 ∧
      SlotRes L Q p J env w (L.next w (L.next w L.st1 1) 2) 3 (L.pcRep 3) ee3 ∧
      L.CrossOK env w (L.pcRep 4) := by
  obtain ⟨-, h1⟩ := h
  obtain ⟨ee1, r1, h2, hq2⟩ := slot_res L Q hal h1 hQ
  obtain ⟨ee2, r2, h3, hq3⟩ := slot_res L Q hal h2 hq2
  obtain ⟨ee3, r3, h4, -⟩ := slot_res L Q hal h3 hq3
  exact ⟨ee1, ee2, ee3, r1, r2, r3, h4⟩

theorem not_mem_eraseIdx {l : List ℕ} (hl : l.Nodup) {j e : ℕ} (h : l[j]? = some e) :
    e ∉ l.eraseIdx j := by
  intro hm
  obtain ⟨i, hi, hij, hie⟩ := List.mem_eraseIdx_iff_getElem.mp hm
  obtain ⟨hj, hje⟩ := List.getElem?_eq_some_iff.mp h
  exact hij (hl.getElem_inj_iff.mp (hie.trans hje.symm))

end LegacyForger
end Introspection.PQSB
