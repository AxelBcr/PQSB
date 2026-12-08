import Introspection.Compose.AlphaLegacyCount
import Introspection.Compose.AlphaGate
import Introspection.Compose.AlphaGuard
import Introspection.PQSB.LegacyImpl
import PQSB.Legacy

/-! `ForgerBound` of PQSB-legacy from `pqsb-lean`, at the keys and oracles with `LegacyKeyOk`
    (slice FL).

    `legacy_forgerBound`: for the lock with the ECDSA checks of `legacyChecks`, `ext = implExt`,
    and any signer whose released signatures have the shape of the paper (`LegacyShape`), the
    signer that refuses the keys and oracles without `LegacyKeyOk` (`Construction.guard`) has
    `ForgerBound (legacyAlpha L)`: for a uniform challenge, an accepted variant of a released
    signature exists with probability at most `∏_i (p_{D_i} + Δ_{D_i} + 2 modBias)`
    (Section 7.2.2; `pqsb-lean`'s `relaxed_alpha_fixed`, `lemma1_secp`, through
    `prob_fixed_le`).

    Proof. Unfold `ForgerBound` and `guard`: a released `g₀` gives `LegacyKeyOk L H k` and, by
    `hsearch`, the released scalars `e` and list entries `xs` (`LegacyShape`). The check of
    `ofLock` is acceptance under some oracle `H'` with some co-signature: `Script.legacy_impl`
    (with `legacyChecks_coreSig`, `LegacyKeyOk` for the strict DER rule, `legacyDummyOk` for the
    20-byte rule) gives `L.CertOK`, whose extraction (`target`, `es`, `next`) does not read the
    oracle. The verification (`ValidA`) and the variant condition (`Follows`, the `mall` of
    `schemeA`, kept by `Redraw.deployedA`) are under the real `H`. `legacy_event` shows that
    they give `RelaxedAccepts C (D i) s_i` in every slot, at script codes that do not depend on
    the challenge:
    * every component of the extraction is a component of `implExt` (`compQ_of_mem`; the list
      has at most `4 + tsum` entries). An alias pair would be an alias opening of a released
      list entry, which `LegacyKeyOk` excludes (`alias_absurd`), so the three slots are in the
      ordinary case (`cert_scalar`);
    * the scalar of slot 0 has index below `N_0`; a scalar opening that follows is a released
      scalar (`follows_scalar`); the scalar entries of the slots are distinct (`st1.sc` has no
      repeat) and eligible, so they are the released ones (`scalar_selection_fixed`); the list
      entries of each slot are released entries of an earlier or the same slot
      (`follows_list`) and avoid those of the earlier slots (`OrdOK`), so they are the released
      ones (`aux_selection_fixed`); the dummies of slot `i`'s multisig are then those of
      `xs (i - 1)` (`dummiesIn_eq`; `legacyDummyOk`);
    * the opening of each slot is the secret of its scalar entry (depth 0), the opening of a
      scalar `s` (`LegacyKeyOk`, `scalarOf`), so the checks of `Slot0OK`, of `OrdOK`'s multisig
      and of `CrossOK` give the relaxed predicate (`relaxed_of_ecdsa`, from `derSig_inj`,
      `opening_val`, `length_derSig` of `AlphaGate.lean`) at the script codes
      `a1 0 = (0, ∅)`, `a0 0 = (1, ∅)`, `a1 i = (1, X_i)`, `a0 i = (i + 1, ∅)` (`legacySeg`).
    These eight script codes are distinct (`a_inj`: `0 < t_i`, the `X_i` disjoint and nonempty),
    so `prob_fixed_le` bounds the event by `legacyAlpha L`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace LegacyForger

/-! ## The entries of the layout -/

section vectors
variable (L : Script.Legacy)

private theorem off_one : L.off 1 = L.N 0 := by
  have h : L.off 1 = L.off 0 + L.Ni 0 := L.off_succ 0
  have h1 : L.off 0 = 0 := rfl
  have h2 : L.Ni 0 = L.N 0 := rfl
  omega

private theorem off_le_S {b : ℕ} (hb : b ≤ 4) : L.off b ≤ L.S := by
  interval_cases b <;> simp [Script.Legacy.off, Script.Legacy.Ni, Script.Legacy.S,
    List.range_succ] <;> omega

private theorem vecs_lt_S {i x : ℕ} (hi : i ≤ 3) (hx : x ∈ L.vecs 1 (i + 1)) : x < L.S := by
  have h1 := (mem_vecs L).mp hx
  have h2 := off_le_S L (b := i + 1) (by omega)
  omega

private theorem exists_vec {x : ℕ} :
    ∀ i : ℕ, L.off 1 ≤ x → x < L.off (i + 1) →
      ∃ j, 1 ≤ j ∧ j ≤ i ∧ L.off j ≤ x ∧ x < L.off (j + 1)
  | 0, h1, h2 => by simp only [Nat.zero_add] at h2; omega
  | i + 1, h1, h2 => by
    by_cases h : x < L.off (i + 1)
    · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_vec i h1 h
      exact ⟨j, hj1, by omega, hj3, hj4⟩
    · exact ⟨i + 1, by omega, le_rfl, by omega, h2⟩

private theorem e_lt (e : Fin 4 → ℕ) (he0 : e 0 < L.N 0)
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
private def fe (L : Script.Legacy) (h0 : 0 < L.N 0) (x : ℕ) : Fin (L.S + L.K) :=
  (L.toSel h0 (x, 0)).1

private theorem toSel_fst {L : Script.Legacy} (h0 : 0 < L.N 0) {x d : ℕ} (hx : x < L.S + L.K) :
    ((L.toSel h0 (x, d)).1 : ℕ) = x := by
  simp [Script.Legacy.toSel, hx]

/-- The scalar of released slot `i` (0 if its secret is not an opening). -/
private noncomputable def svOf (L : Script.Legacy) (h0 : 0 < L.N 0)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (e : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  (scalarOf (k.1 (fe L h0 (e i)))).getD 0

/-- The script codes of the digests `z0` of slot `i`: after `i + 1` separators, with no dummy
    deleted. -/
private def a0Of (L : Script.Legacy) : Fin 4 → Fin 5 × Finset (Fin L.K) := fun i => (i.succ, ∅)

/-- The script codes of the digests `z1`: `(0, ∅)` for slot 0 (before the first separator);
    for slot `i + 1` the code after the first separator with the dummies of the released list
    entries `xs i` deleted. -/
private def a1Of (L : Script.Legacy) (xs : Fin 3 → List ℕ) : Fin 4 → Fin 5 × Finset (Fin L.K) :=
  Fin.cons (0, ∅) fun j => (1, Finset.univ.filter fun x : Fin L.K => (x : ℕ) ∈ xs j)

private theorem mem_a1_succ (L : Script.Legacy) (xs : Fin 3 → List ℕ) (j : Fin 3) (x : Fin L.K) :
    x ∈ (a1Of L xs j.succ).2 ↔ (x : ℕ) ∈ xs j := by
  simp [a1Of]

/-- Every released component is a scalar opening of some `e m` at depth 0 or a list opening of
    an entry of some `xs m` at depth `m`. -/
private def RelCases (L : Script.Legacy) {t : ℕ} (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ)
    (rel : Fin t → Sel (L.S + L.K)) : Prop :=
  ∀ j, (∃ m : Fin 4, ((rel j).1 : ℕ) = e m ∧ (rel j).2 = 0) ∨
    ∃ m : Fin 3, ∃ x ∈ xs m, ((rel j).1 : ℕ) = L.S + x ∧ (rel j).2 = m

private theorem relCases_legacySelOf (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ)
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
private theorem follows_sel {L : Script.Legacy} {t : ℕ} (H : Point → Answer)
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
private theorem follows_scalar (hrel : RelCases L e xs rel) {ee : ℕ} (hee : ee < L.S)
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
private theorem follows_list (hrel : RelCases L e xs rel) (helt : ∀ m, e m < L.S) {x d : ℕ}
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

/-! ## One component of `ValidA`, and what the extraction's components satisfy -/

/-- One component of `ValidA`: a regular opening, or an alias opening. -/
private def VA (L : Script.Legacy) (H : Point → Answer) (p : Fin (L.S + L.K) → Bytes)
    (n : Sel (L.S + L.K)) (s : Bytes) : Prop :=
  (n.2 < legacyLen L.S L.K n.1 ∧
    walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H n.1 n.2
      (legacyLen L.S L.K n.1 - n.2) s = p n.1) ∨
  AliasOpen (legacyLen L.S L.K) (legacyAlias L.S L.K) H p n s

/-- A component of the extraction is a valid opening that follows from the released ones. -/
private def CompQ (L : Script.Legacy) (h0 : 0 < L.N 0) (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) {t : ℕ}
    (rel : Fin t → Sel (L.S + L.K)) (x : (ℕ × ℕ) × Bytes) : Prop :=
  Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
    (fun j => some (rel j, walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H (rel j).1 0
      (min (rel j).2 (legacyLen L.S L.K (rel j).1)) (k.1 (rel j).1)))
    (L.toSel h0 x.1) x.2 ∧ VA L H k.2 (L.toSel h0 x.1) x.2

/-- An alias opening of a list entry that follows from the released components is the alias
    opening of its own chain, which `LegacyKeyOk` excludes. -/
private theorem alias_absurd {L : Script.Legacy} (h0 : 0 < L.N 0) {H : Point → Answer}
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
private theorem compQ_of_mem {L : Script.Legacy} (h0 : 0 < L.N 0) {H : Point → Answer}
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

private theorem length_cert_le (L : Script.Legacy) (w : Script.Stack) :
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
private theorem cert_scalar (L : Script.Legacy) (Q : (ℕ × ℕ) × Bytes → Prop)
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

private theorem not_mem_eraseIdx {l : List ℕ} (hl : l.Nodup) {j e : ℕ} (h : l[j]? = some e) :
    e ∉ l.eraseIdx j := by
  intro hm
  obtain ⟨i, hi, hij, hie⟩ := List.mem_eraseIdx_iff_getElem.mp hm
  obtain ⟨hj, hje⟩ := List.getElem?_eq_some_iff.mp h
  exact hij (hl.getElem_inj_iff.mp (hie.trans hje.symm))

/-! ## From the signature checks to the relaxed predicate -/

private theorem dig_self {y : Fin 256 → ZMod qS} (v : Fin 256) :
    _root_.PQSB.dig y v (y 1) = y v := by
  unfold _root_.PQSB.dig
  split_ifs with h
  · rw [h]
  · rfl

section ecdsa
variable (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
  (C : _root_.PQSB.CurveData qS Pt)

/-- Four ECDSA checks of the opening `Σ` of `s` and of a signature `T` under two keys, at two
    digest tables, give the relaxed predicate of `pqsb-lean`. -/
private theorem relaxed_of_ecdsa (hr : C.r.val = _root_.PQSB.secpR) (key : Bytes → Option Pt)
    {s : ℕ} (hsq : s < qS) {D : ℕ} (y0 y1 : Fin 256 → ZMod qS)
    {Sg T A B : Bytes} (hSg : Sg = opening s) (hT : T.val.length ≤ D)
    (h1 : EcdsaOk hq C key y1 Sg A) (h2 : EcdsaOk hq C key y0 Sg B)
    (h3 : EcdsaOk hq C key y1 T B) (h4 : EcdsaOk hq C key y0 T A) :
    _root_.PQSB.RelaxedAccepts C D (s : ZMod qS) y0 y1 (y0 1) (y1 1) := by
  have hq256 : qS < 2 ^ 256 := _root_.PQSB.secpQ_range.2
  have hrF : rFix < 2 ^ 256 := by norm_num [rFix]
  have hs256 : s < 2 ^ 256 := lt_trans hsq hq256
  have hop : (opening s).val = derSig rFix s 1 := opening_val hs256
  obtain ⟨-, -, A1, x1, t1, v1, hA1, hs1, hx1, hx1q, ht1, ht1q, e1⟩ := h1
  obtain ⟨-, -, B2, x2, t2, v2, hB2, hs2, hx2, hx2q, ht2, ht2q, e2⟩ := h2
  obtain ⟨-, -, B3, x3, t3, v3, hB3, hs3, hx3, hx3q, ht3, ht3q, e3⟩ := h3
  obtain ⟨-, -, A4, x4, t4, v4, hA4, hs4, hx4, hx4q, ht4, ht4q, e4⟩ := h4
  subst hSg
  obtain ⟨hx1', ht1', hv1'⟩ := derSig_inj hrF hs256 (lt_trans hx1q hq256)
    (lt_trans ht1q hq256) (hop.symm.trans hs1)
  obtain ⟨hx2', ht2', hv2'⟩ := derSig_inj hrF hs256 (lt_trans hx2q hq256)
    (lt_trans ht2q hq256) (hop.symm.trans hs2)
  obtain ⟨hx34, ht34, hv34⟩ := derSig_inj (lt_trans hx3q hq256) (lt_trans ht3q hq256)
    (lt_trans hx4q hq256) (lt_trans ht4q hq256) (hs3.symm.trans hs4)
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
  · have := length_derSig (x := x3) (t := t3) hx3 ht3 (lt_trans hx3q hq256)
      (lt_trans ht3q hq256) v3
    rw [← hs3] at this
    omega
  · rw [dig_self]
    exact e3
  · rw [dig_self]
    exact e4

end ecdsa

/-- The first and the last signature of a multisig with the same digest. -/
private theorem ms_ends {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt)
    (dg : Fin 256 → ZMod qS) (T σ B A : Bytes) (l pubs : List Bytes)
    (h : (T :: l ++ [σ]).length = (B :: pubs ++ [A]).length ∧
      ∀ (m : ℕ) (hs : m < (T :: l ++ [σ]).length) (hk : m < (B :: pubs ++ [A]).length),
        EcdsaOk hq C key dg (T :: l ++ [σ])[m] (B :: pubs ++ [A])[m]) :
    EcdsaOk hq C key dg T B ∧ EcdsaOk hq C key dg σ A := by
  obtain ⟨hlen, hP⟩ := h
  simp only [List.length_append, List.length_cons] at hlen
  have hpl : pubs.length = l.length := by omega
  refine ⟨?_, ?_⟩
  · have := hP 0 (by simp) (by simp)
    simpa using this
  · have := hP (l.length + 1) (by simp) (by simp [hpl])
    simpa [hpl] using this

/-! ## The digests of the checks -/

private theorem pcRep_ge (L : Script.Legacy) (h0 : 0 < L.N 0) (i : ℕ) : 30 ≤ L.pcRep i := by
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
private theorem dummiesIn_eq {L : Script.Legacy} {J : Fin L.K → Bytes} (hJ : legacyDummyOk L J)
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
private theorem slot_relaxed {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (key : Bytes → Option Pt) (L : Script.Legacy)
    (h0 : 0 < L.N 0) (J : Fin L.K → Bytes) (hJ : legacyDummyOk L J) (wd : LegacyDigests L.K)
    (H' : Point → Answer) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    {p : Fin (L.S + L.K) → Bytes} {w : Script.Stack} {st : Script.Impl.XState} {ee : ℕ}
    (hO : L.OrdOK p J ((legacyChecks hq C key L J).env H' wd) w st i (L.pcRep i) ee)
    (hcr : ((legacyChecks hq C key L J).env H' wd).sigOk (L.pcRep 4 + 11 * (i - 1) + 9)
        (Script.Impl.fld (L.grp w i) (3 * L.ti i + 3))
        (Script.Impl.fld (L.grp w i) (3 * L.ti i)) = true ∧
      ((legacyChecks hq C key L J).env H' wd).sigOk (L.pcRep 4 + 11 * (i - 1) + 10)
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
  obtain ⟨hTB, hSgA⟩ := ms_ends hq C key _ _ _ _ _ _ _ hms'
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
  exact relaxed_of_ecdsa hq C hr key hsq (legDig wd ι ∅) (legDig wd 1 X) hSg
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
private theorem a_inj (L : Script.Legacy) (htpos : ∀ j, 0 < L.t j) (xs : Fin 3 → List ℕ)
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
private theorem disj_of_three {E1 E2 E3 : List ℕ} (d12 : ∀ x ∈ E2, x ∉ E1)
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

/-! ## The accepted variants of a released signature -/

/-- An accepted variant of a released signature passes the relaxed predicate in every slot, at
    the digests of `a0Of` and `a1Of`. -/
private theorem legacy_event (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (key : Bytes → Option Pt) (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) (pub : Bytes)
    (J : Fin L.K → Bytes) (hJ : legacyDummyOk L J) (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (hk : LegacyKeyOk L H k)
    (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) (he0 : e 0 < L.N 0)
    (hes : ∀ j : Fin 3, e j.succ ∈ L.vecs (j + 1) (j + 2))
    (hxl : ∀ j, (xs j).length = L.t j) (hxnd : ∀ j, (xs j).Nodup)
    (hxK : ∀ j, ∀ x ∈ xs j, x < L.K) (wd : LegacyDigests L.K) (w : Script.Stack)
    (H' : Point → Answer)
    (hacc : Script.AcceptsBare ((legacyChecks hq C key L J).env H' wd)
      (Script.legacyLock L pub J k.2) w)
    (hva : ∀ i : Fin (4 + L.tsum),
      VA L H k.2 ((L.implExt h0 w).1 i) ((L.implExt h0 w).2 i))
    (hfol : ∀ i : Fin (4 + L.tsum),
      Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
        (fun j => some (legacySelOf L h0 e xs j, walk (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) H (legacySelOf L h0 e xs j).1 0
          (min (legacySelOf L h0 e xs j).2 (legacyLen L.S L.K (legacySelOf L h0 e xs j).1))
          (k.1 (legacySelOf L h0 e xs j).1)))
        ((L.implExt h0 w).1 i) ((L.implExt h0 w).2 i)) :
    ∀ i : Fin 4, _root_.PQSB.RelaxedAccepts C (L.D i) ((svOf L h0 k e i : ℕ) : ZMod qS)
      (legDig wd (a0Of L i).1 (a0Of L i).2) (legDig wd (a1Of L xs i).1 (a1Of L xs i).2)
      (legDig wd (a0Of L i).1 (a0Of L i).2 1) (legDig wd (a1Of L xs i).1 (a1Of L xs i).2 1) := by
  classical
  have hrel := relCases_legacySelOf L h0 e xs he0 hes hxK
  have helt := e_lt L e he0 hes
  have hcert := Script.legacy_impl L hL pub J k.2 (fun x => (hJ.2 x).1) hk.1 _
    (legacyChecks_coreSig hq C key L J H' wd) w hacc
  have hQ0 := compQ_of_mem h0 (length_cert_le L w) hva hfol
  have hal : ∀ e' σ, e' < L.K →
      ¬ CompQ L h0 H k (legacySelOf L h0 e xs) ((L.S + e', 3), σ) :=
    fun e' σ he' hq' => alias_absurd h0 _ hk he' hq'.1 hq'.2
  obtain ⟨ee1, ee2, ee3, r1, r2, r3, hcross⟩ := cert_scalar L _ hal hcert
    (fun x hx => hQ0 x (List.mem_cons_of_mem _ hx))
  -- slot 0
  obtain ⟨-, -, -, hT0, -, h8, h15, h17, h19⟩ := hcert.1
  have hj0 : L.j0 w < L.N 0 := by
    unfold Script.Legacy.j0
    have : L.Ni 0 = L.N 0 := rfl
    omega
  have hjS : L.j0 w < L.S := lt_of_lt_of_le hj0 (by unfold Script.Legacy.S; omega)
  have hq0 : Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
      (fun j => some (legacySelOf L h0 e xs j, walk (enc (legacyTag L.S L.K))
        (dec (legacyTag L.S L.K)) H (legacySelOf L h0 e xs j).1 0
        (min (legacySelOf L h0 e xs j).2 (legacyLen L.S L.K (legacySelOf L h0 e xs j).1))
        (k.1 (legacySelOf L h0 e xs j).1)))
      (L.toSel h0 (L.j0 w, 0)) (Script.Impl.fld w 4) := (hQ0 _ List.mem_cons_self).1
  obtain ⟨hm0, hSg0⟩ := follows_scalar h0 hrel hjS hq0
  -- slots 1 to 3
  obtain ⟨hO1, ⟨jj1, hT1, hsc1, hnx1⟩, hqs1, hql1⟩ := r1
  obtain ⟨hO2, ⟨jj2, hT2, hsc2, hnx2⟩, hqs2, hql2⟩ := r2
  obtain ⟨hO3, ⟨jj3, hT3, hsc3, hnx3⟩, hqs3, hql3⟩ := r3
  have hee1 : ee1 < L.S := vecs_lt_S L (by norm_num) hO1.1
  have hee2 : ee2 < L.S := vecs_lt_S L (by norm_num) hO2.1
  have hee3 : ee3 < L.S := vecs_lt_S L (by norm_num) hO3.1
  obtain ⟨hm1, hSg1⟩ := follows_scalar h0 hrel hee1 hqs1.1
  obtain ⟨hm2, hSg2⟩ := follows_scalar h0 hrel hee2 hqs2.1
  obtain ⟨hm3, hSg3⟩ := follows_scalar h0 hrel hee3 hqs3.1
  dsimp only at hSg1 hSg2 hSg3
  -- the scalars are the released ones
  have hnd1 : (L.vecs 1 4).Nodup := List.Nodup.map (add_right_injective _) List.nodup_range
  have hsc1' : (L.vecs 1 4)[jj1]? = some ee1 := hsc1
  have hsc2' : ((L.vecs 1 4).eraseIdx jj1)[jj2]? = some ee2 := by
    rw [hnx1] at hsc2
    exact hsc2
  have hsc3' : (((L.vecs 1 4).eraseIdx jj1).eraseIdx jj2)[jj3]? = some ee3 := by
    rw [hnx2, hnx1] at hsc3
    exact hsc3
  have hnd2 : ((L.vecs 1 4).eraseIdx jj1).Nodup := hnd1.sublist (List.eraseIdx_sublist _ _)
  have d12 : ee1 ≠ ee2 := fun h =>
    not_mem_eraseIdx hnd1 hsc1' (h ▸ List.mem_of_getElem? hsc2')
  have d13 : ee1 ≠ ee3 := fun h => not_mem_eraseIdx hnd1 hsc1'
    (h ▸ (List.eraseIdx_sublist _ _).subset (List.mem_of_getElem? hsc3'))
  have d23 : ee2 ≠ ee3 := fun h =>
    not_mem_eraseIdx hnd2 hsc2' (h ▸ List.mem_of_getElem? hsc3')
  have off1 := off_one L
  have hjn1 : L.j0 w ≠ ee1 := by
    have := (mem_vecs L).mp hO1.1
    omega
  have hjn2 : L.j0 w ≠ ee2 := by
    have := (mem_vecs L).mp hO2.1
    omega
  have hjn3 : L.j0 w ≠ ee3 := by
    have := (mem_vecs L).mp hO3.1
    omega
  let ℓ : Fin 4 → ℕ := ![L.j0 w, ee1, ee2, ee3]
  have hinj : Function.Injective ℓ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [ℓ] at hab; omega)
  let I : Fin 4 → Finset ℕ := fun i => (L.vecs i (i + 1)).toFinset
  have hsI : ∀ i, e i ∈ I i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show e 0 ∈ (L.vecs 0 (0 + 1)).toFinset
      rw [List.mem_toFinset, mem_vecs]
      have h00 : L.off 0 = 0 := rfl
      simp only [Nat.zero_add]
      omega
    · show e j.succ ∈ (L.vecs (j + 1) (j + 1 + 1)).toFinset
      exact List.mem_toFinset.mpr (hes j)
  have hdisjI : ∀ a b : Fin 4, a ≠ b → Disjoint (I a) (I b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [I, List.mem_toFinset, mem_vecs] at hxa hxb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · have := off_mono L (a := (a : ℕ) + 1) (b := b) (by omega)
      omega
    · have := off_mono L (a := (b : ℕ) + 1) (b := a) (by omega)
      omega
  have heligAux : ∀ (i x : ℕ), 1 ≤ i → i ≤ 3 → L.off 1 ≤ x → x < L.off (i + 1) →
      ∃ j : Fin 4, (j : ℕ) ≤ i ∧ x ∈ I j := by
    intro i x hi1 hi3 h1 h2
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_vec L i h1 h2
    exact ⟨⟨j, by omega⟩, hj2, by simp only [I, List.mem_toFinset, mem_vecs]; exact ⟨hj3, hj4⟩⟩
  have heligI : ∀ i : Fin 4, ∃ j ≤ i, ℓ i ∈ I j := by
    intro i
    fin_cases i
    · refine ⟨0, le_rfl, ?_⟩
      show L.j0 w ∈ (L.vecs 0 (0 + 1)).toFinset
      rw [List.mem_toFinset, mem_vecs]
      have h00 : L.off 0 = 0 := rfl
      simp only [Nat.zero_add]
      omega
    · obtain ⟨j, hj, hjI⟩ := heligAux 1 ee1 le_rfl (by norm_num) ((mem_vecs L).mp hO1.1).1
        ((mem_vecs L).mp hO1.1).2
      exact ⟨j, Fin.le_def.mpr hj, hjI⟩
    · obtain ⟨j, hj, hjI⟩ := heligAux 2 ee2 (by norm_num) (by norm_num) ((mem_vecs L).mp hO2.1).1
        ((mem_vecs L).mp hO2.1).2
      exact ⟨j, Fin.le_def.mpr hj, hjI⟩
    · obtain ⟨j, hj, hjI⟩ := heligAux 3 ee3 (by norm_num) le_rfl ((mem_vecs L).mp hO3.1).1
        ((mem_vecs L).mp hO3.1).2
      exact ⟨j, Fin.le_def.mpr hj, hjI⟩
  have hdisc : ∀ i : Fin 4, ∃ j, ℓ i = e j := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  have hℓ := _root_.PQSB.scalar_selection_fixed I hdisjI e ℓ hsI hinj heligI hdisc
  have e0 : L.j0 w = e 0 := congrFun hℓ 0
  have e1 : ee1 = e 1 := congrFun hℓ 1
  have e2 : ee2 = e 2 := congrFun hℓ 2
  have e3 : ee3 = e 3 := congrFun hℓ 3
  -- the list entries are the released ones
  have hK1 : ∀ x ∈ L.es w L.st1 1, x < L.K := fun x hx => (hO1.2.2.2.1 x hx).1
  have hK2 : ∀ x ∈ L.es w (L.next w L.st1 1) 2, x < L.K := fun x hx => (hO2.2.2.2.1 x hx).1
  have hK3 : ∀ x ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3, x < L.K :=
    fun x hx => (hO3.2.2.2.1 x hx).1
  have hav : ∀ (i : ℕ) (st : Script.Impl.XState), (∀ x ∈ L.es w st i, x < L.K) →
      (∀ x ∈ L.es w st i,
        ∃ b, CompQ L h0 H k (legacySelOf L h0 e xs) ((L.S + x, i - 1), b)) →
      ∀ x ∈ L.es w st i, ∃ m : Fin 3, x ∈ xs m ∧ (m : ℕ) ≤ i - 1 := by
    intro i st hK hq' x hx
    obtain ⟨b, hb⟩ := hq' x hx
    exact follows_list h0 hrel helt (hK x hx) hb.1
  have hu2 : (L.next w L.st1 1).u = L.es w L.st1 1 := by
    rw [hnx1]
    simp [Script.Legacy.st1]
  have hu3 : (L.next w (L.next w L.st1 1) 2).u =
      L.es w L.st1 1 ++ L.es w (L.next w L.st1 1) 2 := by
    rw [hnx2, hu2]
  have dis12 : ∀ x ∈ L.es w (L.next w L.st1 1) 2, x ∉ L.es w L.st1 1 := by
    intro x hx hx1
    have := (hO2.2.2.2.1 x hx).2
    rw [hu2] at this
    exact this hx1
  have dis13 : ∀ x ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3, x ∉ L.es w L.st1 1 := by
    intro x hx hx1
    have := (hO3.2.2.2.1 x hx).2
    rw [hu3] at this
    exact this (List.mem_append_left _ hx1)
  have dis23 : ∀ x ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3,
      x ∉ L.es w (L.next w L.st1 1) 2 := by
    intro x hx hx2
    have := (hO3.2.2.2.1 x hx).2
    rw [hu3] at this
    exact this (List.mem_append_right _ hx2)
  have hX := _root_.PQSB.aux_selection_fixed (fun j => (xs j).toFinset)
    (fun j => (![L.es w L.st1 1, L.es w (L.next w L.st1 1) 2,
      L.es w (L.next w (L.next w L.st1 1) 2) 3] j).toFinset)
    (by
      intro j
      fin_cases j
      · show (L.es w L.st1 1).toFinset.card = (xs 0).toFinset.card
        rw [List.toFinset_card_of_nodup hO1.2.2.2.2.1, List.toFinset_card_of_nodup (hxnd 0),
          hO1.2.2.1, hxl 0]
        rfl
      · show (L.es w (L.next w L.st1 1) 2).toFinset.card = (xs 1).toFinset.card
        rw [List.toFinset_card_of_nodup hO2.2.2.2.2.1, List.toFinset_card_of_nodup (hxnd 1),
          hO2.2.2.1, hxl 1]
        rfl
      · show (L.es w (L.next w (L.next w L.st1 1) 2) 3).toFinset.card = (xs 2).toFinset.card
        rw [List.toFinset_card_of_nodup hO3.2.2.2.2.1, List.toFinset_card_of_nodup (hxnd 2),
          hO3.2.2.1, hxl 2]
        rfl)
    (disj_of_three dis12 dis13 dis23)
    (by
      intro j x hx
      rw [List.mem_toFinset] at hx
      fin_cases j
      · obtain ⟨m, hxm, hmle⟩ := hav 1 L.st1 hK1 hql1 x hx
        exact ⟨m, Fin.le_def.mpr (by show (m : ℕ) ≤ 0; omega), List.mem_toFinset.mpr hxm⟩
      · obtain ⟨m, hxm, hmle⟩ := hav 2 (L.next w L.st1 1) hK2 hql2 x hx
        exact ⟨m, Fin.le_def.mpr (by show (m : ℕ) ≤ 1; omega), List.mem_toFinset.mpr hxm⟩
      · obtain ⟨m, hxm, hmle⟩ := hav 3 (L.next w (L.next w L.st1 1) 2) hK3 hql3 x hx
        exact ⟨m, Fin.le_def.mpr (by show (m : ℕ) ≤ 2; omega), List.mem_toFinset.mpr hxm⟩)
  have hXi : ∀ (j : Fin 3) (x : ℕ),
      x ∈ ![L.es w L.st1 1, L.es w (L.next w L.st1 1) 2,
        L.es w (L.next w (L.next w L.st1 1) 2) 3] j ↔ x ∈ xs j := by
    intro j x
    have h : (![L.es w L.st1 1, L.es w (L.next w L.st1 1) 2,
        L.es w (L.next w (L.next w L.st1 1) 2) 3] j).toFinset = (xs j).toFinset := congrFun hX j
    rw [← List.mem_toFinset, h, List.mem_toFinset]
  have hX1 : ∀ x : Fin L.K, (x : ℕ) ∈ L.es w L.st1 1 ↔ x ∈ (a1Of L xs 1).2 := by
    intro x
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, mem_a1_succ]
    exact hXi 0 x
  have hX2 : ∀ x : Fin L.K, (x : ℕ) ∈ L.es w (L.next w L.st1 1) 2 ↔ x ∈ (a1Of L xs 2).2 := by
    intro x
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, mem_a1_succ]
    exact hXi 1 x
  have hX3 : ∀ x : Fin L.K, (x : ℕ) ∈ L.es w (L.next w (L.next w L.st1 1) 2) 3 ↔
      x ∈ (a1Of L xs 3).2 := by
    intro x
    rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, mem_a1_succ]
    exact hXi 2 x
  -- the scalars are openings
  have hscal : ∀ i : Fin 4, ∃ s, svOf L h0 k e i = s ∧ s < qS ∧
      opening s = k.1 (fe L h0 (e i)) := by
    intro i
    have hlt : ((fe L h0 (e i) : Fin (L.S + L.K)) : ℕ) < L.S := by
      have := helt i
      rw [fe, toSel_fst h0 (by omega)]
      exact this
    obtain ⟨s, hs, -, hsq, hso⟩ := scalarOf_spec (hk.2.1 (fe L h0 (e i)) hlt)
    exact ⟨s, by simp [svOf, hs], hsq, hso⟩
  -- the slots
  have F0 : _root_.PQSB.RelaxedAccepts C (L.D 0) ((svOf L h0 k e 0 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 0).1 (a0Of L 0).2) (legDig wd (a1Of L xs 0).1 (a1Of L xs 0).2)
      (legDig wd (a0Of L 0).1 (a0Of L 0).2 1) (legDig wd (a1Of L xs 0).1 (a1Of L xs 0).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 0
    rw [hsv]
    have hSg : Script.Impl.fld w 4 = opening s := by rw [hSg0, e0, hso]
    have s8 := @of_decide_eq_true _ (Classical.propDecidable _) h8
    have s15 := @of_decide_eq_true _ (Classical.propDecidable _) h15
    have s17 := @of_decide_eq_true _ (Classical.propDecidable _) h17
    have s19 := @of_decide_eq_true _ (Classical.propDecidable _) h19
    have hp4 := pcRep_ge L h0 4
    have g8 : legacySeg L 8 = 0 := by
      unfold legacySeg
      simp
    have g15 : legacySeg L 15 = 0 := by
      unfold legacySeg
      simp
    have g17 : legacySeg L 17 = 1 := by
      unfold legacySeg
      split_ifs <;> first | rfl | (exfalso; omega)
    have g19 : legacySeg L 19 = 1 := by
      unfold legacySeg
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [g8] at s8
    rw [g15] at s15
    rw [g17] at s17
    rw [g19] at s19
    exact relaxed_of_ecdsa hq C hr key hsq (legDig wd 1 ∅) (legDig wd 0 ∅) hSg
      (le_of_eq hT0) s8 s19 s15 s17
  have F1 : _root_.PQSB.RelaxedAccepts C (L.D 1) ((svOf L h0 k e 1 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 1).1 (a0Of L 1).2) (legDig wd (a1Of L xs 1).1 (a1Of L xs 1).2)
      (legDig wd (a0Of L 1).1 (a0Of L 1).2 1) (legDig wd (a1Of L xs 1).1 (a1Of L xs 1).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 1
    rw [hsv]
    have hSg : Script.Impl.fld (L.grp w 1) (3 * L.ti 1 + 3) = opening s := by
      rw [hSg1, e1, hso]
    exact slot_relaxed hq C hr key L h0 J hJ wd H' (i := 1) (by norm_num) (by norm_num)
      hO1 (hcross 1 (by simp)) hsq hSg (a1Of L xs 1).2 hX1 (a0Of L 1).1 rfl rfl
  have F2 : _root_.PQSB.RelaxedAccepts C (L.D 2) ((svOf L h0 k e 2 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 2).1 (a0Of L 2).2) (legDig wd (a1Of L xs 2).1 (a1Of L xs 2).2)
      (legDig wd (a0Of L 2).1 (a0Of L 2).2 1) (legDig wd (a1Of L xs 2).1 (a1Of L xs 2).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 2
    rw [hsv]
    have hSg : Script.Impl.fld (L.grp w 2) (3 * L.ti 2 + 3) = opening s := by
      rw [hSg2, e2, hso]
    exact slot_relaxed hq C hr key L h0 J hJ wd H' (i := 2) (by norm_num) (by norm_num)
      hO2 (hcross 2 (by simp)) hsq hSg (a1Of L xs 2).2 hX2 (a0Of L 2).1 rfl rfl
  have F3 : _root_.PQSB.RelaxedAccepts C (L.D 3) ((svOf L h0 k e 3 : ℕ) : ZMod qS)
      (legDig wd (a0Of L 3).1 (a0Of L 3).2) (legDig wd (a1Of L xs 3).1 (a1Of L xs 3).2)
      (legDig wd (a0Of L 3).1 (a0Of L 3).2 1) (legDig wd (a1Of L xs 3).1 (a1Of L xs 3).2 1) := by
    obtain ⟨s, hsv, hsq, hso⟩ := hscal 3
    rw [hsv]
    have hSg : Script.Impl.fld (L.grp w 3) (3 * L.ti 3 + 3) = opening s := by
      rw [hSg3, e3, hso]
    exact slot_relaxed hq C hr key L h0 J hJ wd H' (i := 3) (by norm_num) (by norm_num)
      hO3 (hcross 3 (by simp)) hsq hSg (a1Of L xs 3).2 hX3 (a0Of L 3).1 rfl rfl
  intro i
  fin_cases i
  · exact F0
  · exact F1
  · exact F2
  · exact F3

end LegacyForger

open LegacyForger

/-- **`α` of PQSB-legacy**: the forger's bound of Theorem 2 for the lock with ECDSA checks,
    `∏_i (p_{D_i} + Δ_{D_i} + 2 modBias)`, at the keys and oracles with `LegacyKeyOk`. -/
theorem legacy_forgerBound (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) {A : Type}
    (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) (htpos : ∀ j, 0 < L.t j) (N Lw : ℕ)
    (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (ht : 0 < 4 + L.tsum) (pub : Bytes)
    (J : Fin L.K → Bytes) (hJ : legacyDummyOk L J)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) →
      LegacyDigests L.K → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (L.implExt h0 (Script.empty :: g)).2 = fun i =>
        (legacyBase L N Lw n aux cell (4 + L.tsum) ht).sign H k i
          ((L.implExt h0 (Script.empty :: g)).1 i))
    (hsearch : ∀ H k w g, search H k w = some g →
      LegacyShape L h0 (L.implExt h0 (Script.empty :: g)).1) :
    ((legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks hq C key L J) pub J search
      (fun g => L.implExt h0 (Script.empty :: g)) hs).guard
        fun H k => LegacyKeyOk L H k).ForgerBound (legacyAlpha L) := by
  classical
  set c := ((legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks hq C key L J) pub J search
      (fun g => L.implExt h0 (Script.empty :: g)) hs).guard
        fun H k => LegacyKeyOk L H k) with hc'
  intro H k g₀ ⟨w₀, hw₀⟩
  have hw₀' : (if LegacyKeyOk L H k then search H k w₀ else none) = some g₀ := hw₀
  have hk : LegacyKeyOk L H k := by
    by_contra hk
    rw [ite_eq_right hk] at hw₀'
    cases hw₀'
  rw [ite_eq_left hk] at hw₀'
  obtain ⟨e, xs, hsel, he0, hes, hxl, hnd, hxK⟩ := hsearch H k w₀ g₀ hw₀'
  have hsg := hs H k w₀ g₀ hw₀'
  have hxnd : ∀ j, (xs j).Nodup := fun j =>
    (List.nodup_flatMap.mp hnd).1 j (List.mem_finRange j)
  have hfull : c.full g₀ = fun j => some (legacySelOf L h0 e xs j,
      walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H (legacySelOf L h0 e xs j).1 0
        (min (legacySelOf L h0 e xs j).2 (legacyLen L.S L.K (legacySelOf L h0 e xs j).1))
        (k.1 (legacySelOf L h0 e xs j).1)) := by
    funext j
    show some ((L.implExt h0 (Script.empty :: g₀)).1 j, (L.implExt h0 (Script.empty :: g₀)).2 j) = _
    rw [hsg, hsel]
    rfl
  refine le_trans (prEvent_mono _ _ _ (fun wd hwd => ?_))
    (prob_fixed_le hq C hr hc L.D (fun i => (svOf L h0 k e i : ZMod qS))
      (a0Of L) (a1Of L xs) (a_inj L htpos xs hxl hnd hxK))
  obtain ⟨g, hchk, -, hmall⟩ := hwd
  obtain ⟨H', cs, hacc⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hchk
  obtain ⟨hmv, hmf⟩ := hmall
  have hva : ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
      (legacyAlias L.S L.K) H k.2 (L.implExt h0 (Script.empty :: g)).1
      (L.implExt h0 (Script.empty :: g)).2 := by
    have h := hmv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hva' : ∀ i : Fin (4 + L.tsum),
      VA L H k.2 ((L.implExt h0 (cs :: g)).1 i) ((L.implExt h0 (cs :: g)).2 i) := by
    rw [L.implExt_cons h0 cs Script.empty g]
    exact hva
  have hfol' : ∀ i : Fin (4 + L.tsum),
      Follows (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H
        (fun j => some (legacySelOf L h0 e xs j, walk (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) H (legacySelOf L h0 e xs j).1 0
          (min (legacySelOf L h0 e xs j).2 (legacyLen L.S L.K (legacySelOf L h0 e xs j).1))
          (k.1 (legacySelOf L h0 e xs j).1)))
        ((L.implExt h0 (cs :: g)).1 i) ((L.implExt h0 (cs :: g)).2 i) := by
    rw [L.implExt_cons h0 cs Script.empty g]
    intro i
    have h := hmf i
    rw [hfull] at h
    exact h
  exact legacy_event hq C hr key L hL h0 pub J hJ H k hk e xs he0 hes hxl hxnd hxK wd (cs :: g)
    H' hacc hva' hfol'

end Introspection.PQSB
