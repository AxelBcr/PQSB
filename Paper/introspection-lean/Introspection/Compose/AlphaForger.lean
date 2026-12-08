import Introspection.Compose.AlphaPool
import Introspection.Compose.AlphaGate
import Introspection.Compose.AlphaCount

/-! `ForgerBound` of PQSB-segwit from `pqsb-lean` (slice F).

    * `segwit_forger_event`: a payload that the lock accepts at the digests `w` (under some
      oracle `H'`, with some co-signature) and whose base signature is a variant of the
      released one (every component follows from a released component, `Chain.Follows`) gives an
      arrangement `f` of the released disclosure (`IsArrangement E c G Tg`, `G` the released
      gate entries, `Tg` the released pins' entries) at which every position passes the relaxed
      predicate at the digests of `w`, with the scalars of the key. The released selection is
      `segwitSel hE h c (List.ofFn es₀) r.1` for the order `es₀` and the pool run `r` that
      `segwitOrderSel` uses.
    * `segwit_forgerBound`: `ForgerBound` of `segwitConA` with `α = segwitAlpha μ D =
      μ ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i + (h + 1) modBias` (`pqsb-lean`,
      `arrNum_div`): the released disclosures have at most `μ` arrangements (`segwitRel`), and
      `prob_pinned_le` counts the digests.

    Proof plan. `segwit_forger_event`: `Script.segwit_impl` at `env = (segwitChecks ..).env H' w`
    (`segwitChecks_keyLen`; 20-byte commitments from `SegwitKeyOk`; `lims = List.ofFn D` has
    length `h`; `E + 3 h + 1 < 256^3` from `E ≤ 110`) gives `es ts pool`, `Opened`, the gates
    and `|g ++ [cs]| = 5 h + c + 1`. `segwitExtAll_of_opened` gives the selection
    `segwitSel hE h c es ts`. For a position `i`, `Follows` at depth 0 gives a released
    component `j` with `segwitSel hE h c (ofFn es₀) r.1 j = (es[i], 0)`, so `j < h`,
    `es₀ j = es[i]`, and the value `g.getD (grp c i + 2)` is `k.1 es[i]` (depth 0: `walk` of 0
    links; `Chain.scheme`'s `sign` at depth 0 is the secret). For a pin `i`, `Follows` at
    depth 1 gives an entry of `G` (depth 0) or of `Tg` (depth 1); `(es ++ ts).Nodup` and
    `|es| = h = |G|` (`es` injective, `es ⊆ G`, `Finset.eq_of_subset_of_card_le`) rule out `G`.
    So `f := fun i => es[i]` is an arrangement: injective, image `G`, and `PinsWithin` from
    `hpr` (`picks` is `poolRun` of `pqsb-lean`: `poolRun_eq_pqsb`). Each gate: `SegwitKeyOk`
    gives `k.1 e = opening s` with `0 < s < q` (`scalarOf`, `Exists.choose_spec`), and
    `gate_relaxed` at `g := gatePc E c (List.ofFn D)` gives `RelaxedAccepts` with
    `lim = (List.ofFn D)[i] = D i`.
    `segwit_forgerBound`: unfold `ForgerBound`; from `∃ w₀, search H k w₀ = some g₀`,
    `keySearch` and `segwitOrderSel` give `segwitOrd .. = some es₀` (`segwitOrd_some`:
    `SegwitKeyOk`, `es₀ ∈ segwitRel`), the run `r` and `g₀ = segwitFill ..`, so `full g₀` is the
    released components of `segwitSel hE h c (ofFn es₀) r.1` (`segwitFill_read`). The check of
    `ofLock` is `decide (∃ H', segwitFlight ..)` (`of_decide_eq_true` with
    `Classical.propDecidable`), the variant condition is `mall` of `Chain.scheme` (`withRetry`
    keeps it). `prEvent_mono` to the event of `segwit_forger_event`, then `prob_pinned_le`, and
    `arrNum` is monotone in the count (`unfold arrNum arrMain; gcongr`), which is at most `μ`
    by `segwitRel` (its `ts` is `r.1`: `picks`, `poolRun_eq_pqsb`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- The scalar of an entry whose secret is the opening of one: it is that opening's. -/
private theorem forger_scalarOf {b : Bytes} (hb : (scalarOf b).isSome = true) :
    ∃ s, scalarOf b = some s ∧ 0 < s ∧ s < qS ∧ opening s = b := by
  classical
  unfold scalarOf at hb ⊢
  by_cases hs : ∃ s, 0 < s ∧ s < qS ∧ opening s = b
  · simp only [hs, ↓reduceDIte]
    exact ⟨_, rfl, hs.choose_spec⟩
  · simp [hs] at hb

/-- A relation of the signer: its order is injective and its disclosure has at most `μ`
    arrangements. -/
private theorem forger_rel {E c h μ : ℕ} {es : Fin h → Fin E} (hes : es ∈ segwitRel E c h μ) :
    Function.Injective es ∧ ∃ ts, _root_.PQSB.picks E c (List.ofFn es) = some ts ∧
      _root_.PQSB.arrangementCount E c h (Finset.univ.image es) ts.toFinset ≤ μ := by
  classical
  unfold segwitRel at hes
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hes

private theorem forger_sel_lt {E : ℕ} (hE : 0 < E) (h c : ℕ) (es ts : List (Fin E))
    {j : Fin (h + c)} (hj : (j : ℕ) < h) :
    segwitSel hE h c es ts j = (es.getD j ⟨0, hE⟩, 0) := ite_eq_left hj

private theorem forger_sel_ge {E : ℕ} (hE : 0 < E) (h c : ℕ) (es ts : List (Fin E))
    {j : Fin (h + c)} (hj : ¬ (j : ℕ) < h) :
    segwitSel hE h c es ts j = (ts.getD (j - h) ⟨0, hE⟩, 1) := ite_eq_right hj

private theorem forger_getD {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- An accepted variant of a released PQSB-segwit signature is an arrangement of its
    disclosure at which every position passes the relaxed predicate. -/
theorem segwit_forger_event (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E) (hE110 : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ)
    (ht : 0 < h + c) (hh : 0 < h) (hch : c ≤ h) (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ)
    (pub : Bytes) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes))
    (hk : SegwitKeyOk D k) (es₀ : Fin h → Fin E) (hes₀ : es₀ ∈ segwitRel E c h μ)
    (r : List (Fin E) × List (Fin E))
    (hr₀ : Script.poolRun c 0 (List.finRange E) (List.ofFn es₀) = some r)
    (w : Digests h) (g : Script.Stack)
    (hacc : ∃ (H' : Point → Answer) (cs : Bytes), Script.AcceptsWitness
      ((segwitChecks hq C key h (Script.gatePc E c (List.ofFn D))).env H' w)
      (Script.segwitLock k.2 pub (List.ofFn D) c) (g ++ [cs]))
    (hfol : ∀ i, Follows (enc segwitTag) (dec segwitTag) H
      (fun j => some (segwitSel hE h c (List.ofFn es₀) r.1 j,
        (segwitBase Lw aux N (h + c) ht).sign H k j (segwitSel hE h c (List.ofFn es₀) r.1 j)))
      ((segwitExtAll hE h c g).1 i) ((segwitExtAll hE h c g).2 i)) :
    ∃ f : Fin h → Fin E,
      _root_.PQSB.IsArrangement E c (Finset.univ.image es₀) r.1.toFinset f ∧
      ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (segwitScalar k.1 (f i)) (digAt w i.succ)
        (digAt w i.castSucc) (zOf w i.succ) (zOf w i.castSucc) := by
  classical
  obtain ⟨H', cs, hacc⟩ := hacc
  have hlenD : (List.ofFn D).length = h := List.length_ofFn
  have hkey := segwitChecks_keyLen hq C key h (Script.gatePc E c (List.ofFn D)) w
  obtain ⟨hlen, es, ts, pool, hes, hts, hnd, hpr, hop, hgate, -⟩ :=
    Script.segwit_impl ((segwitChecks hq C key h (Script.gatePc E c (List.ofFn D))).env H' w)
      hkey k.2 hk.1 pub (List.ofFn D) (by omega) (by omega) (by omega)
      (lt_of_le_of_lt (show E + 3 * (List.ofFn D).length + 1 ≤ 441 by omega) (by norm_num))
      (g ++ [cs]) hacc
  have hes' : es.length = h := hes.trans hlenD
  have hg : g.length = 5 * h + c := by
    simp only [List.length_append, List.length_singleton, hlenD] at hlen
    omega
  have hpr' : _root_.PQSB.poolRun c 0 (List.finRange E) es = some (ts, pool) := by
    rw [← poolRun_eq_pqsb]
    exact hpr
  have hext : (segwitExtAll hE h c g).1 = segwitSel hE h c es ts :=
    segwitExtAll_of_opened hE H' k.2 g cs hg es ts pool hes' hpr hop
  have hget : ∀ m, m < 5 * h + c → (g ++ [cs]).getD m Script.empty = g.getD m Script.empty :=
    fun m hm => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  obtain ⟨hinj₀, -⟩ := forger_rel hes₀
  have hnd_es : es.Nodup := (List.nodup_append.mp hnd).1
  -- A position's entry is a released one, and its opening is the secret of that entry.
  have hpos : ∀ i : Fin h, (∃ j : Fin h, es₀ j = es.getD i ⟨0, hE⟩) ∧
      g.getD (Script.grp c i + 2) Script.empty = k.1 (es.getD i ⟨0, hE⟩) := by
    intro i
    have hf := hfol (Fin.castAdd c i)
    rw [hext, forger_sel_lt hE h c es ts (j := Fin.castAdd c i) (by simp)] at hf
    obtain ⟨j, d', r', hτ, hd, hw⟩ := hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hτ
    obtain ⟨hn0, hr'⟩ := hτ
    by_cases hj : (j : ℕ) < h
    · rw [forger_sel_lt hE h c _ _ hj] at hn0 hr'
      simp only [Prod.mk.injEq] at hn0
      obtain ⟨hn1, hd0⟩ := hn0
      subst hd0
      have hj1 : (List.ofFn es₀).getD j ⟨0, hE⟩ = es₀ ⟨j, hj⟩ := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hj1] at hn1 hr'
      refine ⟨⟨⟨j, hj⟩, by simpa using hn1⟩, ?_⟩
      have hw' : r' = (segwitExtAll hE h c g).2 (Fin.castAdd c i) := hw
      have hsnd : (segwitExtAll hE h c g).2 (Fin.castAdd c i) =
          g.getD (Script.grp c i + 2) Script.empty := by
        simp [segwitExtAll]
      rw [← hsnd, ← hw']
      simp only [Fin.val_castAdd] at hn1
      rw [hn1] at hr'
      exact hr'.symm
    · rw [forger_sel_ge hE h c _ _ hj] at hn0
      simp only [Prod.mk.injEq] at hn0
      omega
  have hsubG : ∀ e ∈ es, e ∈ Finset.univ.image es₀ := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hi' : i < h := hes' ▸ hi
    obtain ⟨⟨j, hj⟩, -⟩ := hpos ⟨i, hi'⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj]
    exact forger_getD es _ hi
  have hG : es.toFinset = Finset.univ.image es₀ := by
    refine Finset.eq_of_subset_of_card_le (fun e he => hsubG e (List.mem_toFinset.mp he)) ?_
    rw [Finset.card_image_of_injective _ hinj₀, List.toFinset_card_of_nodup hnd_es]
    simp [hes']
  have hr1 : r.1.length = c := by
    have := _root_.PQSB.length_tags_of_poolRun (List.ofFn es₀) 0 (List.finRange E) r.1 r.2
      (by rw [← poolRun_eq_pqsb]; exact hr₀)
    simp only [List.length_ofFn, Nat.sub_zero] at this
    omega
  -- A pin's entry is not a released gate entry: it is a pin of the released signature.
  have hpin : ∀ j : Fin c, ts.getD j ⟨0, hE⟩ ∈ r.1 := by
    intro j
    have hf := hfol (Fin.natAdd h j)
    rw [hext, forger_sel_ge hE h c es ts (j := Fin.natAdd h j) (by simp)] at hf
    obtain ⟨j', d', r', hτ, hd, hw⟩ := hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hτ
    obtain ⟨hn0, -⟩ := hτ
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left] at hn0
    by_cases hj' : (j' : ℕ) < h
    · exfalso
      rw [forger_sel_lt hE h c _ _ hj'] at hn0
      simp only [Prod.mk.injEq] at hn0
      obtain ⟨hn1, -⟩ := hn0
      have hj1 : (List.ofFn es₀).getD j' ⟨0, hE⟩ = es₀ ⟨j', hj'⟩ := by
        simp [List.getD_eq_getElem?_getD, hj']
      rw [hj1] at hn1
      have hmem : ts.getD j ⟨0, hE⟩ ∈ es.toFinset := by
        rw [hG, ← hn1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [forger_getD ts _ (by omega)] at hmem
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hmem) _
        (List.getElem_mem _) rfl
    · rw [forger_sel_ge hE h c _ _ hj'] at hn0
      simp only [Prod.mk.injEq] at hn0
      obtain ⟨hn1, -⟩ := hn0
      rw [← hn1, forger_getD r.1 _ (by omega)]
      exact List.getElem_mem _
  -- Each position passes the relaxed predicate at its secret's scalar.
  have hrel : ∀ i : Fin h, _root_.PQSB.RelaxedAccepts C (D i)
      (segwitScalar k.1 (es.getD i ⟨0, hE⟩)) (digAt w i.succ) (digAt w i.castSucc)
      (zOf w i.succ) (zOf w i.castSucc) := by
    intro i
    obtain ⟨s, hs, hs0, hsq, hso⟩ := forger_scalarOf (hk.2.1 (es.getD i ⟨0, hE⟩))
    have hseg : segwitScalar k.1 (es.getD i ⟨0, hE⟩) = (s : ZMod qS) := by
      unfold segwitScalar
      rw [hs]
      rfl
    rw [hseg]
    have hgi := hgate i (by omega)
    have hσ : (g ++ [cs]).getD (Script.grp c i + 2) Script.empty = opening s := by
      rw [hget _ (by simp only [Script.grp]; omega), (hpos i).2, hso]
    rw [hσ] at hgi
    simp only [List.getElem_ofFn] at hgi
    exact gate_relaxed hq C hr key _ H' w i (D i) s hs0 hsq _ _ _ hgi
  have hof : List.ofFn (fun i : Fin h => es.getD i ⟨0, hE⟩) = es := by
    refine List.ext_getElem (by simp [hes']) fun i hi hi' => ?_
    rw [List.getElem_ofFn]
    exact forger_getD es _ hi'
  refine ⟨fun i => es.getD i ⟨0, hE⟩, ⟨?_, ?_, ?_⟩, hrel⟩
  · exact List.nodup_ofFn.mp (by rw [hof]; exact hnd_es)
  · rw [← hG]
    ext a
    have hmem := List.mem_ofFn (f := fun i : Fin h => es.getD i ⟨0, hE⟩) (a := a)
    rw [hof] at hmem
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    exact hmem.symm
  · rw [hof]
    refine ⟨ts, by simp [_root_.PQSB.picks, hpr'], fun t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.mem_toFinset, ← forger_getD ts ⟨0, hE⟩ hj]
    exact hpin ⟨j, by omega⟩

private theorem forger_arrNum_mono {A B h : ℕ} (D : Fin h → ℕ) (hAB : A ≤ B) :
    _root_.PQSB.arrNum A D ≤ _root_.PQSB.arrNum B D := by
  unfold _root_.PQSB.arrNum _root_.PQSB.arrMain
  gcongr

/-- **`α` of PQSB-segwit**: the forger's bound of Theorem 2 for the lock with ECDSA checks and
    the signer of Proposition 3, from `pqsb-lean`'s count of arrangements. -/
theorem segwit_forgerBound (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E)
    (hEb : E < 256 ^ 3) (hE110 : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (hch : c ≤ h) (ht : 0 < h + c)
    (hh : 0 < h) (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) :
    (segwitConA hq C key hE hEb Lw aux N h c hch ht μ D gate pub).ForgerBound
      (segwitAlpha μ D) := by
  classical
  intro H k g₀ ⟨w₀, hw₀⟩
  have hw₀' : (segwitOrderSel hE h c (segwitOrd c h μ D) k w₀).map (fun n =>
      segwitFill hE h c gate ((segwitBase Lw aux N (h + c) ht).pk k) w₀ n
        fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (n i)) = some g₀ := hw₀
  obtain ⟨n₀, hn₀, hg₀⟩ := Option.map_eq_some_iff.mp hw₀'
  obtain ⟨es₀, hes₀', hn₀'⟩ := Option.bind_eq_some_iff.mp hn₀
  obtain ⟨r, hr₀, rfl⟩ := Option.map_eq_some_iff.mp hn₀'
  obtain ⟨hk, hes₀, -⟩ := segwitOrd_some hes₀'
  have hread : segwitExtAll hE h c g₀ = (segwitSel hE h c (List.ofFn es₀) r.1,
      fun i => (segwitBase Lw aux N (h + c) ht).sign H k i
        (segwitSel hE h c (List.ofFn es₀) r.1 i)) := by
    rw [← hg₀]
    exact segwitFill_read hE hEb hch (segwitOrd c h μ D)
      (fun k' => gate ((segwitBase Lw aux N (h + c) ht).pk k')) k w₀ _ _ hn₀
  have hfull : (segwitConA hq C key hE hEb Lw aux N h c hch ht μ D gate pub).full g₀ =
      fun j => some (segwitSel hE h c (List.ofFn es₀) r.1 j,
        (segwitBase Lw aux N (h + c) ht).sign H k j (segwitSel hE h c (List.ofFn es₀) r.1 j)) := by
    funext j
    show some ((segwitExtAll hE h c g₀).1 j, (segwitExtAll hE h c g₀).2 j) = _
    rw [hread]
  have hpicks : _root_.PQSB.picks E c (List.ofFn es₀) = some r.1 := by
    simp only [_root_.PQSB.picks, ← poolRun_eq_pqsb, hr₀, Option.map_some]
  have hbound := prob_pinned_le hq C hr hc (p := c) D hD (segwitScalar k.1)
    (Finset.univ.image es₀) r.1.toFinset
  refine (prEvent_mono _ _ _ ?_).trans (hbound.trans ?_)
  · rintro w ⟨g, hchk, -, hmall⟩
    obtain ⟨H', cs, hcs⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hchk
    refine segwit_forger_event hq C hr key hE hE110 Lw aux N h c ht hh hch hhc μ D pub H k hk
      es₀ hes₀ r hr₀ w g ⟨H', cs, hcs⟩ fun i => ?_
    have hi := hmall.2 i
    rw [hfull] at hi
    exact hi
  · obtain ⟨-, ts, hts, hcount⟩ := forger_rel hes₀
    obtain rfl : ts = r.1 := Option.some.inj (hts.symm.trans hpicks)
    unfold segwitAlpha
    gcongr
    exact_mod_cast forger_arrNum_mono D hcount

end Introspection.PQSB
