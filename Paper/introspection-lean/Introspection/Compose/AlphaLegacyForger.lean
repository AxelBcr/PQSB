import Introspection.Compose.AlphaLegacyEvent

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
    so `prob_fixed_le` bounds the event by `legacyAlpha L`.

    The steps are in `AlphaLegacyEntries.lean`, `AlphaLegacySlots.lean`, `AlphaLegacyChecks.lean`,
    `AlphaLegacyEvent.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

open LegacyForger

/-- **`α` of PQSB-legacy**: the forger's bound of Theorem 2 for the lock with ECDSA checks,
    `∏_i (p_{D_i} + Δ_{D_i} + 2 modBias)`, at the keys and oracles with `LegacyKeyOk`. -/
theorem legacy_forgerBound {Pt : Type} [AddCommGroup Pt]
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
    ((legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
      (fun g => L.implExt h0 (Script.empty :: g)) hs).guard
        fun H k => LegacyKeyOk L H k).ForgerBound (legacyAlpha L) := by
  classical
  set c := ((legacyCon L N Lw n aux cell (4 + L.tsum) ht (legacyChecks C key L J) pub J search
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
    (prob_fixed_le C hr hc L.D (fun i => (svOf L h0 k e i : ZMod qS))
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
  exact legacy_event C hr key L hL h0 pub J hJ H k hk e xs he0 hes hxl hxnd hxK wd (cs :: g)
    H' hacc hva' hfol'

end Introspection.PQSB
