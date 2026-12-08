import Introspection.Compose.PoolForger
import Introspection.Compose.PoolPins

/-! The forger's event of PQSB-segwit from `pqsb-lean` (slice F).

    `segwit_forger_event`: a payload that the lock accepts at the digests `w` (under some
    oracle `H'`, with some co-signature) and whose base signature is a variant of the released
    one (every component follows from a released component, `Chain.Follows`) gives an
    arrangement `f` of the released disclosure (`IsArrangement E c G Tg`, `G` the released gate
    entries, `Tg` the released pins' entries) at which every position passes the relaxed
    predicate at the digests of `w`, with the scalars of the key. The released selection is
    `segwitSel hE h c (List.ofFn es₀) r.1` for the order `es₀` and the pool run `r` that
    `segwitOrderSel` uses. The Favilla KEY's bound (`favilla_forgerBound`) reads it.

    It is the instance of `pool_forger_event` (`PoolForger.lean`) at the lock with pins
    (`pinsLock`, `Compose/PoolPins.lean`, `pins_impl`): the order that `pool_forger_event`
    gives is an arrangement, since the pool rule of `pinsLock` is `picks` of `pqsb-lean`
    (`poolRun_eq_pqsb`) and the released pins `r.1` number `c` (`length_tags_of_poolRun`). The
    bound `ForgerBound (segwitAlpha μ D)` of the lock with pins is `pool_forgerBound` at
    `pinsLock` with the cap counted by `arrangementCount` (`pins_orderCount`), as used by
    `segwit_lock_in_flight_ecdsa`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- An accepted variant of a released PQSB-segwit signature is an arrangement of its
    disclosure at which every position passes the relaxed predicate. -/
theorem segwit_forger_event {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E) (hE110 : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ)
    (ht : 0 < h + c) (hh : 0 < h) (hch : c ≤ h) (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ)
    (pub : Bytes) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes))
    (hk : (∀ e, (k.2 e).val.length = 20) ∧ ∀ e, (scalarOf (k.1 e)).isSome)
    (es₀ : Fin h → Fin E) (hes₀ : es₀ ∈ segwitRel E c h μ)
    (r : List (Fin E) × List (Fin E))
    (hr₀ : Script.poolRun c 0 (List.finRange E) (List.ofFn es₀) = some r)
    (w : Digests h) (g : Script.Stack)
    (hacc : ∃ (H' : Point → Answer) (cs : Bytes), Script.AcceptsWitness
      ((segwitChecks C key h (Script.gatePc E c (List.ofFn D))).env H' w)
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
  have hinj₀ : Function.Injective es₀ := by
    unfold segwitRel at hes₀
    exact (Finset.mem_filter.mp hes₀).2.1
  have hr1 : r.1.length = c := by
    have := _root_.PQSB.length_tags_of_poolRun (List.ofFn es₀) 0 (List.finRange E) r.1 r.2
      (by rw [← poolRun_eq_pqsb]; exact hr₀)
    simp only [List.length_ofFn, Nat.sub_zero] at this
    omega
  obtain ⟨f, ⟨hinj, himg, ts, ⟨pool, hpr⟩, hts⟩, hrel⟩ := pool_forger_event C hr key hE Lw aux
    N h c ht D (pinsLock hE h c pub (List.ofFn D))
    (pins_impl hE hh hch hhc
      (lt_of_le_of_lt (show E + 3 * h + 1 ≤ 441 by omega) (by norm_num)) pub _ List.length_ofFn)
    H k hk es₀ hinj₀ r.1 hr1 w g hacc hfol
  exact ⟨f, ⟨hinj, himg, ts,
    _root_.PQSB.picks_eq_some_iff.mpr ⟨pool, (poolRun_eq_pqsb c _ _ _).symm.trans hpr⟩, hts⟩,
    hrel⟩

end Introspection.PQSB
