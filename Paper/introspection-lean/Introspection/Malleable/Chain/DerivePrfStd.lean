import Introspection.Malleable.Chain.DerivePrf
import VCVio.CryptoFoundations.PRF
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-! The PRF game of `Chain/DerivePrf.lean` is VCVio's standard one (`PRFScheme.prfAdvantage` in
    `VCVio.CryptoFoundations.PRF`): for a finite domain, a distinguisher `D` has the same
    advantage as the VCVio PRF adversary `toPrfAdv D` against the scheme `⟨$ᵗ S, F⟩` with a uniform
    key (`prfAdvantage_eq_std`).

    VCVio's adversary has oracle access to uniform sampling and to the function; its ideal world
    answers with a lazily sampled random function (`romImpl`), which for a finite domain has the
    law of a uniform table (`evalDist_simulateQ_romImpl_run'_eq_completeTable`). `toPrfAdv D`
    lifts the coins of `D`, asks each query of `D` as a `functionQuery`, and returns the verdict
    of `D` as a Boolean. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive
open Fav

section std
variable {S X Y : Type}

open Classical in
/-- The algorithm `T` as a VCVio PRF adversary: each query is a `functionQuery`, and the verdict
    is lifted from `ProbComp` and read as a Boolean. -/
noncomputable def OTree.toPrf :
    OTree X Y (ProbComp Prop) → OracleComp (PRFScheme.PRFOracleSpec X Y) Bool
  | .done p => (liftM ((fun b => decide b) <$> p) : OracleComp (PRFScheme.PRFOracleSpec X Y) Bool)
  | .query x next => PRFScheme.functionQuery x >>= fun y => (next y).toPrf

/-- A distinguisher as a VCVio PRF adversary: its coins lifted from `ProbComp`, then `toPrf`. -/
noncomputable def toPrfAdv (D : ProbComp (OTree X Y (ProbComp Prop))) :
    OracleComp (PRFScheme.PRFOracleSpec X Y) Bool :=
  (liftM D : OracleComp (PRFScheme.PRFOracleSpec X Y) (OTree X Y (ProbComp Prop))) >>=
    OTree.toPrf

open Classical in
theorem simulateQ_real_toPrf (prf : PRFScheme S X Y) (k : S) (T : OTree X Y (ProbComp Prop)) :
    simulateQ (prf.prfRealQueryImpl k) T.toPrf = (fun b => decide b) <$> T.run (prf.eval k) := by
  induction T with
  | done p =>
    rw [OTree.toPrf, ← liftComp_eq_liftM, PRFScheme.simulateQ_prfRealQueryImpl_liftComp]
    rfl
  | query x next ih =>
    rw [OTree.toPrf, simulateQ_bind, PRFScheme.simulateQ_prfRealQueryImpl_functionQuery,
      pure_bind, ih]
    rfl

open Classical in
theorem simulateQ_table_toPrf (g : X → Y) (T : OTree X Y (ProbComp Prop)) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (spec := X →ₒ Y) g)) T.toPrf =
      (fun b => decide b) <$> T.run g := by
  induction T with
  | done p =>
    rw [OTree.toPrf, simulateQ_unifFwdAnswerImpl_liftM]
    rfl
  | query x next ih =>
    have hq : simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (spec := X →ₒ Y) g))
        (PRFScheme.functionQuery x >>= fun y => (next y).toPrf) =
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (spec := X →ₒ Y) g)) (next (g x)).toPrf := by
      simp [PRFScheme.functionQuery, unifFwdAnswerImpl]
      rfl
    rw [OTree.toPrf, hq, ih]
    rfl

open Classical in
/-- For a finite domain, the PRF advantage of `D` is VCVio's PRF advantage of `toPrfAdv D`
    against the keyed function `F` with a uniform key. -/
theorem prfAdvantage_eq_std [Fintype X] [DecidableEq X] [SampleableType S] [SampleableType Y]
    (F : S → X → Y) (D : ProbComp (OTree X Y (ProbComp Prop))) :
    prfAdvantage F D = PRFScheme.prfAdvantage ⟨$ᵗ S, F⟩ (toPrfAdv D) := by
  have hr : PRFScheme.prfRealExperiment ⟨$ᵗ S, F⟩ (toPrfAdv D) =
      ($ᵗ S >>= fun k => D >>= fun T => (fun b => decide b) <$> T.run (F k)) := by
    simp only [PRFScheme.prfRealExperiment, toPrfAdv, simulateQ_bind, ← liftComp_eq_liftM,
      PRFScheme.simulateQ_prfRealQueryImpl_liftComp, simulateQ_real_toPrf]
  have hi : 𝒟[PRFScheme.prfIdealExperiment (toPrfAdv D)] =
      𝒟[$ᵗ ((t : X) → (X →ₒ Y).Range t) >>= fun g =>
        D >>= fun T => (fun b => decide b) <$> T.run g] := by
    unfold PRFScheme.prfIdealExperiment PRFScheme.prfIdealQueryImpl
    rw [evalDist_simulateQ_romImpl_run'_eq_completeTable (toPrfAdv D) ∅]
    simp only [completeTable_empty, toPrfAdv, simulateQ_bind, simulateQ_unifFwdAnswerImpl_liftM,
      simulateQ_table_toPrf]
  unfold PRFScheme.prfAdvantage MeasureTheory.Measure.boolDist prfAdvantage
  rw [hr, hi, ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  simp only [prfReal, prfIdeal, map_bind, Functor.map_map, decide_eq_true_eq, id_map']
  congr 1

/-- `toPrf T` makes at most `q` queries to the function (the right summand) on every path when
    `T` makes at most `q` queries. -/
theorem OTree.toPrf_isQueryBoundP {T : OTree X Y (ProbComp Prop)} {q : ℕ} (h : T.Within q) :
    IsQueryBoundP T.toPrf (fun i => i.isRight = true) q := by
  induction h with
  | done p q => exact (isQueryBoundP_liftM_isRight _).mono (Nat.zero_le _)
  | query x next q _ ih =>
    simp only [OTree.toPrf, PRFScheme.functionQuery, isQueryBoundP_query_bind_iff]
    exact ⟨by simp, fun u => by simpa using ih u⟩

/-- The VCVio adversary `toPrfAdv D` makes at most `q` queries to the function on every path when
    every algorithm that `D` draws makes at most `q` queries; its other queries are its coins
    (uniform sampling). -/
theorem toPrfAdv_isQueryBoundP {D : ProbComp (OTree X Y (ProbComp Prop))} {q : ℕ}
    (h : ∀ T ∈ support D, T.Within q) :
    IsQueryBoundP (toPrfAdv D) (fun i => i.isRight = true) q :=
  isQueryBoundP_bind_le (n := 0) (isQueryBoundP_liftM_isRight _)
    (fun T hT => OTree.toPrf_isQueryBoundP (h T ((mem_support_liftComp_iff _ T).mp hT)))
    (Nat.zero_add _).le

end std

end Derive

end Introspection.Malleable.Chain
