import Introspection.Compose.AlphaBasic
import Introspection.Compose.Segwit

/-! The pool rule of `pqsb-lean` is the script's; a witness reads as its pool run; the signer
    as Construction 2.

    * `poolRun_eq_pqsb`: `Script.poolRun` (`ScriptPoolBasic.lean`) and `pqsb-lean`'s `poolRun`
      (`PQSB/Pins.lean`), on which `picks`, `PinsWithin` and `arrangementCount` rest, are the
      same function.
    * `segwitExtAll_of_opened`: a witness whose index items name the entries `es` of a run of the
      pool rule (`Script.Opened`, as `segwit_impl` gives) reads as the selection of `es` and of
      the pins' entries `ts` (`segwitSel`), as in the proof of `segwit_bridge`.
    * `segwitSearch_sign`: the signer's payload carries the honest openings and tags of its
      selection (`segwitFill_read`); `segwitConA`: Construction 2 with the ECDSA checks, the
      signer and `ext = segwitExtAll`. -/
namespace Introspection.PQSB
open Introspection.Malleable.Chain

/-- The pool rule of the script model is `pqsb-lean`'s. -/
theorem poolRun_eq_pqsb {α : Type} [DecidableEq α] (c : ℕ) :
    ∀ (es : List α) (i : ℕ) (pool : List α),
      Script.poolRun c i pool es = _root_.PQSB.poolRun c i pool es := by
  intro es
  induction es with
  | nil => intro i pool; rw [Script.poolRun_nil, _root_.PQSB.poolRun_nil]
  | cons e es ih =>
    intro i pool
    simp only [Script.poolRun, _root_.PQSB.poolRun, ih]
    split_ifs
    · cases (pool.eraseIdx (pool.idxOf e))[pool.idxOf e + i]? <;> simp
    all_goals simp

/-- A witness whose index items name the entries of a run of the pool rule reads as that run. -/
theorem segwitExtAll_of_opened {E h c : ℕ} (hE : 0 < E) (H : Point → Answer)
    (p : Fin E → Bytes) (g : Script.Stack) (cs : Bytes) (hg : g.length = 5 * h + c)
    (es ts pool : List (Fin E)) (hes : es.length = h)
    (hpr : Script.poolRun c 0 (List.finRange E) es = some (ts, pool))
    (hop : Script.Opened H p c (g ++ [cs]) es ts) :
    (segwitExtAll hE h c g).1 = segwitSel hE h c es ts := by
  have hget : ∀ k, k < 5 * h + c →
      (g ++ [cs]).getD k Script.empty = g.getD k Script.empty := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have hent : segwitEntries E c g h = es := by
    rw [← hes]
    refine segwitEntries_eq g es fun i hi => ?_
    rw [← hget _ (by simp only [Script.grp]; omega)]
    exact hop.1 i hi
  have hts : ((Script.poolRun c 0 (List.finRange E) es).map Prod.fst).getD [] = ts := by
    rw [hpr]
    rfl
  simp only [segwitExtAll, hent, hts]

/-- The signer's payload carries the honest openings and tags of its selection. -/
theorem segwitSearch_sign {E : ℕ} (hE : 0 < E) (hEb : E < 256 ^ 3) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (hch : c ≤ h)
    (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :
    ∀ H k w g, segwitSearch hE Lw aux N h c ht μ D gate H k w = some g →
      (segwitExtAll hE h c g).2 =
        fun i => (segwitBase Lw aux N (h + c) ht).sign H k i ((segwitExtAll hE h c g).1 i) :=
  Script.Construction.keySearch_sign _ _ _ _ fun k w n hn s =>
    segwitFill_read hE hEb hch (segwitOrd c h μ D)
      (fun k' => gate ((segwitBase Lw aux N (h + c) ht).pk k')) k w n s hn

/-- Construction 2 on PQSB-segwit with the ECDSA checks of `segwitChecks` (gates from
    `gatePc`, exact lengths `D`), the signer `segwitSearch` and `ext = segwitExtAll`. -/
noncomputable abbrev segwitConA (hq : Fact (Nat.Prime _root_.PQSB.secpQ)) {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod _root_.PQSB.secpQ) Pt]
    (C : _root_.PQSB.CurveData _root_.PQSB.secpQ Pt) (key : Bytes → Option Pt) {E : ℕ}
    (hE : 0 < E) (hEb : E < 256 ^ 3) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (hch : c ≤ h) (ht : 0 < h + c) (μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) :=
  segwitCon Lw aux N h c ht (segwitChecks hq C key h (Script.gatePc E c (List.ofFn D))) pub
    (List.ofFn D) (segwitSearch hE Lw aux N h c ht μ D gate) (segwitExtAll hE h c)
    (segwitSearch_sign hE hEb Lw aux N h c hch ht μ D gate)

end Introspection.PQSB
