import Introspection.Malleable.Chain.RealScan
import Introspection.Malleable.Chain.RealLazy
import Introspection.Malleable.CommitRevealChainRedrawAlias

/-! The real builders, which draw again until they accept (appendix `app:redraw`): the
    step from the capped builders to the real ones.

    Semantics (`Chain/RealBasic.lean`). The law of a program that loops until acceptance is
    the supremum over the fuel `N` of the law of its fuel-`N` program, which stops with no
    result after `N + 1` refusals (least fixed point); a run that never stops contributes no
    win. `Unbounded.advantageReal sch kg adv` is the supremum over `N` of the probability
    `Unbounded.advantageOpt sch (kg N) adv` that the fuel-`N` builder returns a key and the
    adversary wins against it. The loops of PQSB-legacy's builder share the fuel `N`; one
    fuel per loop gives the same supremum (`Unbounded.advantageReal_redrawFuel_eq_iSup`,
    `Chain/RealFuel.lean`).

    * `advantageOpt_monotone`, `tendsto_advantageReal`: when every win of the fuel-`N`
      builder is at most a win of the fuel-`N + 1` builder, the fuel-`N` advantages
      increase and tend to the real advantage.
    * `advantageReal_le`: then a bound for every fuel `N ≥ T` bounds the real advantage.
    * PQSB-segwit. `advantageOpt_rerun_eq`: the fuel-`N` win probability of `rerunFuel` is
      the probability, against `Scheme.withRetry acc N`, of a win with an accepted key, so
      at most its advantage (`advantageOpt_rerun_le`). `advantageReal_rerun_le`: a bound on
      the advantage for every cap `N ≥ T` on the runs bounds the real advantage.
    * PQSB-legacy. `advantageOpt_redraw_eq`: the fuel-`N` win probability of `redrawFuel`
      is the probability, in the game of `Redraw.deployed (T := N)`, of a win in which no
      entry has its `N + 1` candidates refused (`Redraw.Exhausted`), so at most the capped
      advantage (`advantageOpt_redraw_le`, and `advantageOpt_redrawA_le` with the alias
      openings of `Chain.schemeA`). `advantageReal_redraw_le`, `advantageReal_redrawA_le`: a
      bound on the advantage for every cap `N ≥ T` on the draws bounds the real advantage.

    Proofs. Monotonicity: `untilOk_mono`, `drawUpTo_mono`. PQSB-segwit: `untilOk_retry`.
    PQSB-legacy: `prEvent_drawUpTo` turns the lazy draws into the table of candidates of
    `Redraw.bigSecrets`, and `scanUpTo_of_exhausted`, `scanUpTo_of_not_exhausted` read the
    selection of `Redraw.deployedKey` from it. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec Topology
open scoped ENNReal

namespace Unbounded

/-! ## Any builder with fuel -/

section generic
variable {X V K P Nm S : Type} {t : ℕ} [Fintype X] [SampleableType V]
  (sch : Scheme X V K P Nm S t) (adv : Adversary X V P Nm S t)

/-- The fuel-`N` advantages increase with `N` when every win with fuel `N` is at most the
    win with fuel `N + 1`. -/
theorem advantageOpt_monotone {kg : ℕ → (X → V) → ProbComp (Option K)}
    (hmono : ∀ N H (G : K → ProbComp Prop),
      prEvent (kg N H >>= fun o => o.elim (pure False) G) ≤
        prEvent (kg (N + 1) H >>= fun o => o.elim (pure False) G)) :
    Monotone fun N => advantageOpt sch (kg N) adv :=
  monotone_nat_of_le_succ fun N =>
    CommitReveal.prEvent_bind_mono _ _ _ fun H _ => hmono N H _

/-- So the fuel-`N` advantages tend to the real advantage. -/
theorem tendsto_advantageReal {kg : ℕ → (X → V) → ProbComp (Option K)}
    (hmono : ∀ N H (G : K → ProbComp Prop),
      prEvent (kg N H >>= fun o => o.elim (pure False) G) ≤
        prEvent (kg (N + 1) H >>= fun o => o.elim (pure False) G)) :
    Filter.Tendsto (fun N => advantageOpt sch (kg N) adv) Filter.atTop
      (𝓝 (advantageReal sch kg adv)) :=
  tendsto_atTop_iSup (advantageOpt_monotone sch adv hmono)

/-- A bound on the fuel-`N` advantages for every `N ≥ T` bounds the real advantage. -/
theorem advantageReal_le {kg : ℕ → (X → V) → ProbComp (Option K)}
    (hmono : ∀ N H (G : K → ProbComp Prop),
      prEvent (kg N H >>= fun o => o.elim (pure False) G) ≤
        prEvent (kg (N + 1) H >>= fun o => o.elim (pure False) G))
    (T : ℕ) {β : ℝ≥0∞} (h : ∀ N, T ≤ N → advantageOpt sch (kg N) adv ≤ β) :
    advantageReal sch kg adv ≤ β :=
  iSup_le fun N =>
    (advantageOpt_monotone sch adv hmono (le_max_left N T)).trans (h _ (le_max_right N T))

/-! ## PQSB-segwit: the builder run again until it accepts -/

variable [DecidableEq X]

/-- The fuel-`N` win probability of the builder run again until `acc` accepts is the
    probability, against the builder with at most `N + 1` runs, of a win with an accepted
    key. -/
theorem advantageOpt_rerun_eq (acc : P → Bool) (N : ℕ) :
    advantageOpt sch (rerunFuel sch acc N) adv =
      Pr{let w ← experiment (sch.withRetry acc N) adv}[
        wins sch w.1 w.2.1 w.2.2 ∧ acc (sch.pk w.2.1) = true] := by
  have hk : ∀ H, (sch.withRetry acc N).keygen H =
      retry N (sch.keygen H) fun k => acc (sch.pk k) := fun _ => rfl
  have hpk : ∀ k, (sch.withRetry acc N).pk k = sch.pk k := fun _ => rfl
  simp only [advantageOpt, rerunFuel, experiment, prEvent_norm, hk, hpk]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  rw [untilOk_retry]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
  cases acc (sch.pk k) <;> simp

theorem advantageOpt_rerun_le (acc : P → Bool) (N : ℕ) :
    advantageOpt sch (rerunFuel sch acc N) adv ≤ advantage (sch.withRetry acc N) adv := by
  have hw : ∀ H k a, wins (sch.withRetry acc N) H k a = wins sch H k a := fun H k a => by
    unfold wins
    rw [run_withRetry]
    rfl
  rw [advantageOpt_rerun_eq]
  unfold advantage
  simp only [hw]
  exact prEvent_mono _ _ _ fun _ h => h.1

/-- PQSB-segwit run again until it accepts: a bound on the advantage against the builder
    with at most `N + 1` runs, for every `N ≥ T`, bounds the advantage against the real
    builder. -/
theorem advantageReal_rerun_le (acc : P → Bool) (T : ℕ) {β : ℝ≥0∞}
    (h : ∀ N, T ≤ N → advantage (sch.withRetry acc N) adv ≤ β) :
    advantageReal sch (rerunFuel sch acc) adv ≤ β :=
  advantageReal_le (kg := rerunFuel sch acc) sch adv
    (fun N H G => untilOk_mono (sch.keygen H) (fun k => acc (sch.pk k)) G N) T fun N hN =>
      (advantageOpt_rerun_le sch adv acc N).trans (h N hN)

end generic

/-! ## PQSB-legacy: each secret drawn again until it is accepted -/

section redraw
variable {A R B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)

omit [Fintype D] [DecidableEq D] [SampleableType Y] in
/-- More fuel, more wins. -/
theorem redrawFuel_mono (N : ℕ) (H : D → Y) (G : (Fin E → B) × (Fin E → B) → ProbComp Prop) :
    prEvent (redrawFuel len enc dec Dset aux f N H >>= fun o => o.elim (pure False) G) ≤
      prEvent (redrawFuel len enc dec Dset aux f (N + 1) H >>= fun o =>
        o.elim (pure False) G) := by
  have h : ∀ o : Option (Fin E → B),
      (o.map fun x => (x, pkOf len enc dec H x)).elim (pure False) G =
        o.elim (pure False) fun x => G (x, pkOf len enc dec H x) := fun o => by cases o <;> rfl
  simp only [redrawFuel, bind_assoc]
  simp only [pure_bind, h]
  exact CommitReveal.prEvent_bind_mono _ _ _ fun a _ =>
    drawUpTo_mono len enc dec Dset f H a N E le_rfl _

omit [DecidableEq D] in
/-- The fuel-`N` win probability of the real PQSB-legacy builder is the probability, in the
    game of the builder with at most `N + 1` draws per secret, of a win in which no secret
    has its `N + 1` draws refused. `sch` is any scheme whose public key is the commitments
    (`Chain.scheme`, `Chain.schemeA`). -/
theorem advantageOpt_redraw_eq
    {sch : Scheme D Y ((Fin E → B) × (Fin E → B)) (Fin E → B) (Sel E) B t}
    (hpk : ∀ k, sch.pk k = k.2) (adv : Adversary D Y (Fin E → B) (Sel E) B t) (N : ℕ) :
    advantageOpt sch (redrawFuel len enc dec Dset aux f N) adv =
      Pr{let H ← $ᵗ (D → Y)
         let x ← Redraw.bigSecrets (T := N) aux f
         let a ← adv (Redraw.deployedKey len enc dec Dset H x).2}[
        ¬ Redraw.Exhausted Dset (Redraw.comOf len enc dec H x) ∧
          wins sch H (Redraw.deployedKey len enc dec Dset H x) a] := by
  unfold advantageOpt
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  simp only [redrawFuel, Redraw.bigSecrets, bind_assoc]
  simp only [pure_bind]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun a => ?_
  rw [prEvent_drawUpTo]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
  by_cases hX : Redraw.Exhausted Dset
    (Redraw.comOf len enc dec H fun c => f a (Redraw.ent c) (r c))
  · rw [scanUpTo_of_exhausted len enc dec Dset H _ hX]
    simp [hX]
  · rw [scanUpTo_of_not_exhausted len enc dec Dset H _ hX]
    simp [hX, hpk, Redraw.deployedKey]

/-- The fuel-`N` win probability of the real PQSB-legacy builder is at most the advantage
    against the builder with at most `N + 1` draws per secret. -/
theorem advantageOpt_redraw_le
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (N : ℕ) :
    advantageOpt (scheme len enc dec (Redraw.oneShot aux f) allowed adm ht)
        (redrawFuel len enc dec Dset aux f N) adv ≤
      advantage (Redraw.deployed (T := N) len enc dec Dset aux f allowed adm ht) adv := by
  rw [advantageOpt_redraw_eq len enc dec Dset aux f (fun _ => rfl) adv N,
    Redraw.advantage_deployed_form]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  exact prEvent_mono _ _ _ fun _ h => h.2

/-- `advantageOpt_redraw_le` with the alias openings of `Chain.schemeA`. -/
theorem advantageOpt_redrawA_le (al : Alias E B D Y)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (N : ℕ) :
    advantageOpt (schemeA len enc dec al (Redraw.oneShot aux f) allowed adm ht)
        (redrawFuel len enc dec Dset aux f N) adv ≤
      advantage (Redraw.deployedA (T := N) len enc dec al Dset aux f allowed adm ht) adv := by
  rw [advantageOpt_redraw_eq len enc dec Dset aux f (fun _ => rfl) adv N,
    Redraw.advantage_deployedA_form]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  exact prEvent_mono _ _ _ fun _ h => h.2

/-- PQSB-legacy, each secret drawn again until it is accepted: a bound on the advantage
    against the builder with at most `N + 1` draws per secret, for every `N ≥ T`, bounds
    the advantage against the real builder. -/
theorem advantageReal_redraw_le
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (T : ℕ) {β : ℝ≥0∞}
    (h : ∀ N, T ≤ N →
      advantage (Redraw.deployed (T := N) len enc dec Dset aux f allowed adm ht) adv ≤ β) :
    advantageReal (scheme len enc dec (Redraw.oneShot aux f) allowed adm ht)
      (redrawFuel len enc dec Dset aux f) adv ≤ β :=
  advantageReal_le _ adv (redrawFuel_mono len enc dec Dset aux f) T fun N hN =>
    (advantageOpt_redraw_le len enc dec Dset aux f allowed adm ht adv N).trans (h N hN)

/-- `advantageReal_redraw_le` with the alias openings of `Chain.schemeA`. -/
theorem advantageReal_redrawA_le (al : Alias E B D Y)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (T : ℕ) {β : ℝ≥0∞}
    (h : ∀ N, T ≤ N →
      advantage (Redraw.deployedA (T := N) len enc dec al Dset aux f allowed adm ht) adv ≤ β) :
    advantageReal (schemeA len enc dec al (Redraw.oneShot aux f) allowed adm ht)
      (redrawFuel len enc dec Dset aux f) adv ≤ β :=
  advantageReal_le _ adv (redrawFuel_mono len enc dec Dset aux f) T fun N hN =>
    (advantageOpt_redrawA_le len enc dec Dset aux f al allowed adm ht adv N).trans (h N hN)

end redraw

end Unbounded

end Introspection.Malleable.Chain
