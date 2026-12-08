import Introspection.Compose.PoolBasic
import Introspection.Compose.AlphaGate
import Introspection.Compose.AlphaCount

/-! `ForgerBound` of a lock with a pool rule.

    * `pool_forger_event`: a payload that the lock accepts at the digests `w` (under some
      oracle `H'`, with some co-signature) and whose base signature is a variant of the
      released one (every component follows from a released component, `Chain.Follows`) gives
      an order `f` of the released gate entries `G = image es₀` that the rule accepts with
      further entries among the released ones `ts₀`, at which every position passes the
      relaxed predicate at the digests of `w`, with the scalars of the key. `segwit_forger_event`
      (`AlphaForger.lean`) is its instance at the lock with pins.
    * `pool_forgerBound`: `ForgerBound` of `poolConA` with `α = segwitAlpha μ D`, for any
      `PoolLock` with `Impl`, `AimOk` and `Reads`, and a signer's count `cnt` of the disclosures
      that bounds the orders a forger can use (`orderCount L G Tg ≤ cnt G Tg`). At the lock
      with pins (`pinsLock`, `cnt = arrangementCount`, `Compose/PoolPins.lean`) it is the `α`
      of `segwit_lock_in_flight_ecdsa`; at the lock with tags (`tagsPool`, `cnt = tagPairCount`)
      that of `tags_lock_in_flight_ecdsa`.

    Proof. `pool_forger_event`: an accepted variant `g` gives through `Impl` the entries
    `es ts` of the rule, `ext g` their selection, and the gates on the items
    `item i + 1, ..., item i + 4`. `Follows` at depth 0 puts `es` in `G`; at depth 1 a further
    entry is in `G` or in `ts₀`, and `(es ++ ts).Nodup` with `|es| = h = |G|` rules out `G`. So
    `fun i => es[i]` is such an order, and each position passes `RelaxedAccepts`
    (`gate_relaxed` at `g := L.g0`). `pool_forgerBound`: the released payload is `fill` of the
    selection `segwitSel (ofFn es₀) ts₀` of an order `es₀ ∈ poolRel L cnt μ` (`poolOrd`,
    `orderSel`), `ts₀ = aim (ofFn es₀)` of length `c` (`AimOk`), which `ext` reads back
    (`Reads`). `pool_forger_event` puts the forger's event in that of `prob_orders_le` with `S`
    the orders that `orderCount L G ts₀.toFinset` counts, which bounds the probability by
    `arrNum (orderCount ..) D / q^(h+1) + (h + 1) modBias ≤ segwitAlpha μ D`
    (`orderCount ≤ cnt ≤ μ`, `arrNum` monotone). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- An accepted variant of a released signature of a pool lock is an order of the released gate
    entries that the rule accepts with further entries among the released ones, at which every
    position passes the relaxed predicate. -/
theorem pool_forger_event {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (D : Fin h → ℕ)
    (L : PoolLock E h c) (hL : L.Impl hE (List.ofFn D)) (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes))
    (hk : (∀ e, (k.2 e).val.length = 20) ∧ ∀ e, (scalarOf (k.1 e)).isSome)
    (es₀ : Fin h → Fin E) (hinj₀ : Function.Injective es₀) (ts₀ : List (Fin E))
    (hlen₀ : ts₀.length = c) (w : Digests h) (g : Script.Stack)
    (hacc : ∃ (H' : Point → Answer) (cs : Bytes), Script.AcceptsWitness
      ((segwitChecks C key h L.g0).env H' w) (L.lock k.2) (g ++ [cs]))
    (hfol : ∀ i, Follows (enc segwitTag) (dec segwitTag) H
      (fun j => some (segwitSel hE h c (List.ofFn es₀) ts₀ j,
        (segwitBase Lw aux N (h + c) ht).sign H k j (segwitSel hE h c (List.ofFn es₀) ts₀ j)))
      ((L.ext g).1 i) ((L.ext g).2 i)) :
    ∃ f : Fin h → Fin E, (Function.Injective f ∧ Finset.univ.image f = Finset.univ.image es₀ ∧
        ∃ ts, L.rule (List.ofFn f) ts ∧ ∀ t ∈ ts, t ∈ ts₀.toFinset) ∧
      ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (segwitScalar k.1 (f i)) (digAt w i.succ)
        (digAt w i.castSucc) (zOf w i.succ) (zOf w i.castSucc) := by
  classical
  have sel_lt : ∀ (as bs : List (Fin E)) (j : Fin (h + c)), (j : ℕ) < h →
      segwitSel hE h c as bs j = (as.getD j ⟨0, hE⟩, 0) := fun _ _ _ hj => ite_eq_left hj
  have sel_ge : ∀ (as bs : List (Fin E)) (j : Fin (h + c)), ¬ (j : ℕ) < h →
      segwitSel hE h c as bs j = (bs.getD (j - h) ⟨0, hE⟩, 1) := fun _ _ _ hj => ite_eq_right hj
  obtain ⟨H', cs, hcs⟩ := hacc
  obtain ⟨-, es, ts, hes, hts, hnd, hru, hext, hop, -, hgate⟩ :=
    hL ((segwitChecks C key h L.g0).env H' w) (segwitChecks_keyLen C key h L.g0 w) k.2 hk.1
      g cs hcs
  have hnd_es : es.Nodup := (List.nodup_append.mp hnd).1
  -- A position's entry is a released one, and its opening is the secret of that entry.
  have hpos : ∀ i : Fin h, (∃ j : Fin h, es₀ j = es.getD i ⟨0, hE⟩) ∧
      (L.ext g).2 (Fin.castAdd c i) = k.1 (es.getD i ⟨0, hE⟩) := by
    intro i
    have hf := hfol (Fin.castAdd c i)
    rw [hext, sel_lt es ts _ (by simp)] at hf
    obtain ⟨j, d', r', hτ, hd, hw⟩ := hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hτ
    obtain ⟨hn0, hr'⟩ := hτ
    by_cases hj : (j : ℕ) < h
    · rw [sel_lt _ _ _ hj] at hn0 hr'
      simp only [Prod.mk.injEq] at hn0
      obtain ⟨hn1, hd0⟩ := hn0
      subst hd0
      have hj1 : (List.ofFn es₀).getD j ⟨0, hE⟩ = es₀ ⟨j, hj⟩ := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hj1] at hn1 hr'
      refine ⟨⟨⟨j, hj⟩, by simpa using hn1⟩, ?_⟩
      have hw' : r' = (L.ext g).2 (Fin.castAdd c i) := hw
      rw [← hw']
      simp only [Fin.val_castAdd] at hn1
      rw [hn1] at hr'
      exact hr'.symm
    · rw [sel_ge _ _ _ hj] at hn0
      simp only [Prod.mk.injEq] at hn0
      omega
  have hsubG : ∀ e ∈ es, e ∈ Finset.univ.image es₀ := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨⟨j, hj⟩, -⟩ := hpos ⟨i, by omega⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj]
    simp [List.getD_eq_getElem?_getD, hi]
  have hG : es.toFinset = Finset.univ.image es₀ := by
    refine Finset.eq_of_subset_of_card_le (fun e he => hsubG e (List.mem_toFinset.mp he)) ?_
    rw [Finset.card_image_of_injective _ hinj₀, List.toFinset_card_of_nodup hnd_es]
    simp [hes]
  -- A further entry is not a released gate entry: it is a released further entry.
  have hpin : ∀ j : Fin c, ts.getD j ⟨0, hE⟩ ∈ ts₀ := by
    intro j
    have hf := hfol (Fin.natAdd h j)
    rw [hext, sel_ge es ts _ (by simp)] at hf
    obtain ⟨j', d', r', hτ, hd, hw⟩ := hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hτ
    obtain ⟨hn0, -⟩ := hτ
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left] at hn0
    by_cases hj' : (j' : ℕ) < h
    · exfalso
      rw [sel_lt _ _ _ hj'] at hn0
      simp only [Prod.mk.injEq] at hn0
      obtain ⟨hn1, -⟩ := hn0
      have hj1 : (List.ofFn es₀).getD j' ⟨0, hE⟩ = es₀ ⟨j', hj'⟩ := by
        simp [List.getD_eq_getElem?_getD, hj']
      rw [hj1] at hn1
      have hmem : ts.getD j ⟨0, hE⟩ ∈ es.toFinset := by
        rw [hG, ← hn1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show (j : ℕ) < ts.length by omega), Option.getD_some] at hmem
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hmem) _
        (List.getElem_mem _) rfl
    · rw [sel_ge _ _ _ hj'] at hn0
      simp only [Prod.mk.injEq] at hn0
      obtain ⟨hn1, -⟩ := hn0
      rw [← hn1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show (j' : ℕ) - h < ts₀.length by omega), Option.getD_some]
      exact List.getElem_mem _
  -- Each position passes the relaxed predicate at its secret's scalar.
  have hrel : ∀ i : Fin h, _root_.PQSB.RelaxedAccepts C (D i)
      (segwitScalar k.1 (es.getD i ⟨0, hE⟩)) (digAt w i.succ) (digAt w i.castSucc)
      (zOf w i.succ) (zOf w i.castSucc) := by
    intro i
    obtain ⟨s, hs, -, hsq, hso⟩ := scalarOf_spec (hk.2 (es.getD i ⟨0, hE⟩))
    have hseg : segwitScalar k.1 (es.getD i ⟨0, hE⟩) = (s : ZMod qS) := by
      unfold segwitScalar
      rw [hs]
      rfl
    rw [hseg]
    have hgi := hgate i (by simp)
    rw [← (hop i).1, (hpos i).2, ← hso] at hgi
    simp only [List.getElem_ofFn] at hgi
    exact gate_relaxed C hr key _ H' w i (D i) s hsq _ _ _ hgi
  have hof : List.ofFn (fun i : Fin h => es.getD i ⟨0, hE⟩) = es := by
    refine List.ext_getElem (by simp [hes]) fun i hi hi' => ?_
    simp [List.getD_eq_getElem?_getD, hi']
  refine ⟨fun i => es.getD i ⟨0, hE⟩, ⟨?_, ?_, ?_⟩, hrel⟩
  · exact List.nodup_ofFn.mp (by rw [hof]; exact hnd_es)
  · rw [← hG]
    ext a
    have hmem := List.mem_ofFn (f := fun i : Fin h => es.getD i ⟨0, hE⟩) (a := a)
    rw [hof] at hmem
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    exact hmem.symm
  · rw [hof]
    refine ⟨ts, hru, fun t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have hj' : ts.getD j ⟨0, hE⟩ ∈ ts₀ := hpin ⟨j, by omega⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hj'
    exact List.mem_toFinset.mpr hj'

/-- **`α` of a lock with a pool rule**: the forger's bound of Theorem 2 for the lock with ECDSA
    checks and the signer of Proposition 3, from the count of the orders. -/
theorem pool_forgerBound {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E)
    (Lw : ℕ) [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ)
    (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (L : PoolLock E h c) (hL : L.Impl hE (List.ofFn D))
    (haim : L.AimOk) (hread : L.Reads hE) (cnt : Finset (Fin E) → Finset (Fin E) → ℕ)
    (hcnt : ∀ G Tg, orderCount L G Tg ≤ cnt G Tg) :
    (poolConA C key hE Lw aux N h c ht μ D gate L cnt hread).ForgerBound (segwitAlpha μ D) := by
  classical
  intro H k g₀ ⟨w₀, hw₀⟩
  -- The released payload: the order `es₀` of the signer's rule, its further entries `ts₀`.
  have hw₀' : (orderSel hE h c L.aim (poolOrd (poolRel L cnt μ) D) k w₀).map (fun n =>
      L.fill n (fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (n i))
        (gate ((segwitBase Lw aux N (h + c) ht).pk k) w₀ n
          fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (n i))) = some g₀ := hw₀
  obtain ⟨n₀, hn₀, hg₀⟩ := Option.map_eq_some_iff.mp hw₀'
  obtain ⟨es₀, hes₀', hn₀'⟩ := Option.bind_eq_some_iff.mp hn₀
  obtain ⟨ts₀, hts₀, rfl⟩ := Option.map_eq_some_iff.mp hn₀'
  have hord : SegwitKeyOk D k ∧ es₀ ∈ poolRel L cnt μ := by
    unfold poolOrd at hes₀'
    split_ifs at hes₀' with hw
    cases hes₀'
    exact ⟨hw.1, hw.2.choose_spec.1⟩
  obtain ⟨hk, hes₀⟩ := hord
  have hrel₀ : Function.Injective es₀ ∧ ∃ ts, L.aim (List.ofFn es₀) = some ts ∧
      cnt (Finset.univ.image es₀) ts.toFinset ≤ μ := by
    unfold poolRel at hes₀
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hes₀
  obtain ⟨hinj₀, ts, hts, hcnt₀⟩ := hrel₀
  have hc₀ : cnt (Finset.univ.image es₀) ts₀.toFinset ≤ μ := by
    rw [← Option.some.inj (hts.symm.trans hts₀)]
    exact hcnt₀
  have hext₀ : L.ext g₀ = (segwitSel hE h c (List.ofFn es₀) ts₀, fun i =>
      (segwitBase Lw aux N (h + c) ht).sign H k i (segwitSel hE h c (List.ofFn es₀) ts₀ i)) := by
    rw [← hg₀]
    exact hread es₀ ts₀ hts₀ _ _
  have hfull : (poolConA C key hE Lw aux N h c ht μ D gate L cnt hread).full g₀ =
      fun j => some (segwitSel hE h c (List.ofFn es₀) ts₀ j,
        (segwitBase Lw aux N (h + c) ht).sign H k j (segwitSel hE h c (List.ofFn es₀) ts₀ j)) := by
    funext j
    show some ((L.ext g₀).1 j, (L.ext g₀).2 j) = _
    rw [hext₀]
  -- The orders that a forger can use: those of `orderCount L G ts₀.toFinset`.
  let S : Finset (Fin h → Fin E) := Finset.univ.filter fun f => Function.Injective f ∧
    Finset.univ.image f = Finset.univ.image es₀ ∧
      ∃ ts, L.rule (List.ofFn f) ts ∧ ∀ t ∈ ts, t ∈ ts₀.toFinset
  have hbound := prob_orders_le C hr hc D hD (segwitScalar k.1) (Finset.univ.image es₀) S
    fun f hf => by
      obtain ⟨hf1, hf2, -⟩ := (Finset.mem_filter.mp hf).2
      exact ⟨hf1, hf2⟩
  refine (prEvent_mono _ _ _ ?_).trans (hbound.trans ?_)
  · rintro w ⟨g, hchk, -, hmall⟩
    obtain ⟨H', cs, hcs⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hchk
    obtain ⟨f, hf, hrel⟩ := pool_forger_event C hr key hE Lw aux N h c ht D L hL H k
      ⟨hk.1, hk.2.1⟩ es₀ hinj₀ ts₀ (haim es₀ ts₀ hts₀).1 w g ⟨H', cs, hcs⟩ fun i => by
        have hi := hmall.2 i
        rw [hfull] at hi
        exact hi
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hrel⟩
  · -- `|S| ≤ orderCount ≤ cnt ≤ μ`, and `arrNum` is monotone in the count.
    have hS : S.card ≤ orderCount L (Finset.univ.image es₀) ts₀.toFinset := by
      unfold orderCount
      refine Finset.card_le_card fun f hf => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
    have hμ : S.card ≤ μ := hS.trans ((hcnt _ _).trans hc₀)
    have hmono : _root_.PQSB.arrNum S.card D ≤ _root_.PQSB.arrNum μ D := by
      unfold _root_.PQSB.arrNum _root_.PQSB.arrMain
      gcongr
    unfold segwitAlpha
    gcongr

end Introspection.PQSB
