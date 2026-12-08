import Introspection.Malleable.Chain.DerivePrfLazyWin

/-! A lazily sampling distinguisher for the PRF step of `Chain/DerivePrf.lean`.

    `D_A` (`Derive.prfDist`) and `D_R` (`Derive.keyDist`) draw the whole hash table
    `H ← $ᵗ (D → Y)` in their verdict. No efficient algorithm does that, and a PRF assumption
    constrains only efficient distinguishers. Here the verdict samples the hash oracle lazily,
    as VCVio's random oracle does (`OracleSpec.romImpl`, from the empty cache: a point gets its
    uniform answer the first time it is queried), and has the output law of the table version.
    The two distinguishers have the same PRF advantage, for every `F`.

    Oracle algorithms.
    * `OTree.bind`, `OTree.finSeq`, `OTree.all`, `OTree.any`: algorithms run one after the
      other, with their query counts (`OTree.Within.bind`, `OTree.Within.mono`,
      `OTree.finSeq_within`).
    * `walkTree`, `pkTree`, `runTree`, `winTree`: the walk of a chain, the commitments, the run
      of an adversary tree against the chain scheme, and the win check, as algorithms. Run
      against a table `H`, they compute `walk`, `pkOf`, `run` and `wins` of `Chain.scheme`
      (`run_walkTree`, `run_pkTree`, `run_runTree`, `winTree_run`, for every distribution of
      the secrets), and they query few points (`walkTree_within`, `pkTree_within`,
      `runTree_within`, `winTree_within`).
    * `OTree.toComp`: an algorithm as an oracle computation with the hash oracle `D →ₒ Y` beside
      uniform sampling. Against a table `H` it is the run of the algorithm
      (`OTree.simulateQ_toComp`).

    The lazy distinguisher. The key derivation is `K f H = build f (pkOf H (secOf f))` (`hK`)
    with `core (build f p) = (secOf f, p)` (`hcore`): the secrets come from the answers `f` of
    `F`, and only the commitments read the oracle. `lazyComp f` queries the oracle for the
    commitments (`pkTree`), runs the adversary once on the commitments and the leak of the key
    (`lazyComp_eq`), checks the win (`winTree`), and returns `w ∧ P (build f p)`.
    `lazyVerdict f` runs it under the lazy random oracle. `lazyKeyComp` and `lazyKeyVerdict` do
    the same for an event `R` of the key alone (`keyVerdict`).

    * `evalDist_lazyVerdict`, `prEvent_lazyVerdict`, `evalDist_lazyKeyVerdict`,
      `prEvent_lazyKeyVerdict`: the lazy verdicts have the output law of `verdict` and
      `keyVerdict`. Proof: the lazy oracle from the empty cache has the output law of a uniform
      table (`evalDist_simulateQ_romImpl_run'_eq_completeTable`), and against a table the
      computation is `verdict` (`OTree.simulateQ_toComp`, `run_pkTree`, `winTree_run`).
    * `prfDistLazy`, `keyDistLazy`: the distinguishers that query every item and then run the
      lazy verdict. `prfAdvantage_prfDistLazy`, `prfAdvantage_keyDistLazy`: for every `F`, the
      PRF advantage of `prfDistLazy` is that of `prfDist`, and that of `keyDistLazy` is that of
      `keyDist`. The bounds of `Chain/DerivePrf.lean` (`prf_le`, `keyEvent_prf_le`) read with the
      lazy distinguishers after a rewrite with these equalities.

    Cost. Running time is not a notion of Lean; what is counted is queries.
    * `prfDistLazy_within`, `keyDistLazy_within`: `Fintype.card J` queries to `F`.
    * `lazyComp_isQueryBoundP`: when the adversary makes at most `Q` hash queries on every tree
      it can draw and every chain has at most `L` links, every path of `lazyComp` makes at most
      `E·L + (Q + t·L + (t·L + t·(t·L)))` queries to the hash oracle: `E·L` for the
      commitments, `Q` for the adversary, `t·L` for the signatures of its at most `t` requests,
      `t·L` for the walks of the verification, `t·(t·L)` for the walks of `Follows`
      (`winTree_within`). `lazyKeyComp_isQueryBoundP`: `E·L` for `lazyKeyComp`. The bound `Q`
      is used by the cost lemmas only, not by the equal-law statements.
    * `lazyComp_enncard_le`, `lazyKeyComp_enncard_le`: in every run of the lazy simulation the
      lazily sampled oracle ends with at most that many entries, so it samples at most that many
      uniform answers.
    * One adversary run: `adv` occurs once in `lazyComp` (`lazyComp_eq`).
    * Not counted: every local computation. That is the coins of the adversary and one uniform
      sample per fresh hash point, `secOf` and `build` (in the instance: the sampler of the
      items, the cells, the openings), the leak, the comparisons and decisions of the win check,
      the bookkeeping of the cache, and the time that the adversary spends between its
      queries. The cost of evaluating `F` is not counted either: the queries to `F` are those
      of `queryAll`.

    The steps are in `DerivePrfLazyTree.lean`, `DerivePrfLazyWin.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive

/-! ## The lazy distinguisher -/

section lazy
variable {J Kt Λ B D Y : Type} {E t : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool)

/-- What the lazy `D_A` does with the answers `f` of its queries to `F`, as a computation with
    access to the hash oracle `D →ₒ Y`: the key is `build f p` for the commitments `p`, which
    it computes by querying the hash oracle (`pkTree`, on the secrets `secOf f`); it runs the
    adversary once, on the commitments and the leak of the key; it checks whether the
    adversary wins (`winTree`); and it accepts when it wins with a key in `P`. -/
def lazyComp (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (f : J → Y) : OracleComp (unifSpec + (D →ₒ Y)) Prop := do
  let p ← (pkTree len enc dec (secOf f)).toComp
  let a ← (liftM (adv (p, leak (build f p))) : OracleComp (unifSpec + (D →ₒ Y)) _)
  let w ← (winTree len enc dec allowed adm (secOf f, p) a).toComp
  return w ∧ P (build f p)

/-- `lazyComp` is the commitments, one run of the adversary, the win check and the verdict: the
    adversary occurs once. -/
theorem lazyComp_eq (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (f : J → Y) :
    lazyComp len enc dec allowed adm secOf build leak adv P f =
      (pkTree len enc dec (secOf f)).toComp >>= fun p =>
        (liftM (adv (p, leak (build f p))) : OracleComp (unifSpec + (D →ₒ Y)) _) >>= fun a =>
          (winTree len enc dec allowed adm (secOf f, p) a).toComp >>= fun w =>
            pure (w ∧ P (build f p)) := rfl

/-- The lazy `verdict`: `lazyComp` with the hash oracle sampled lazily (`romImpl`, from the
    empty cache): a point gets its uniform answer the first time it is queried. -/
noncomputable def lazyVerdict [DecidableEq D] [SampleableType Y]
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (f : J → Y) : ProbComp Prop :=
  (simulateQ (D →ₒ Y).romImpl (lazyComp len enc dec allowed adm secOf build leak adv P f)).run' ∅

/-- The lazy `keyVerdict`'s computation: the commitments by queries to the hash oracle, then the
    event of the key. -/
def lazyKeyComp (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (R : Kt → Prop) (f : J → Y) : OracleComp (unifSpec + (D →ₒ Y)) Prop := do
  let p ← (pkTree len enc dec (secOf f)).toComp
  return R (build f p)

/-- The lazy `keyVerdict`: `lazyKeyComp` under the lazy random oracle. -/
noncomputable def lazyKeyVerdict [DecidableEq D] [SampleableType Y]
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt) (R : Kt → Prop)
    (f : J → Y) : ProbComp Prop :=
  (simulateQ (D →ₒ Y).romImpl (lazyKeyComp len enc dec secOf build R f)).run' ∅

section law
variable [Fintype D] [DecidableEq D] [SampleableType Y]

section verdict
variable [DecidableEq B]

/-- The lazy `verdict` has the output law of `verdict`, which draws the whole oracle: the lazy
    random oracle is the uniform table (`evalDist_simulateQ_romImpl_run'_eq_completeTable`),
    and the algorithm that `lazyComp` makes of the commitments and the win check computes what
    `verdict` computes from the table (`run_pkTree`, `winTree_run`). The key derivation `K` is
    given by `secOf` and `build` (`hK`), and `core` of the key is the secrets and the
    commitments (`hcore`). -/
theorem evalDist_lazyVerdict (secrets : ProbComp (Fin E → B)) (ht : 0 < t)
    (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (hK : ∀ f H, K f H = build f (pkOf len enc dec H (secOf f)))
    (hcore : ∀ f p, core (build f p) = (secOf f, p))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (f : J → Y) :
    𝒟[lazyVerdict len enc dec allowed adm secOf build leak adv P f] =
      𝒟[verdict len enc dec secrets allowed adm ht K core leak adv P f] := by
  rw [lazyVerdict, evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [completeTable_empty]
  congr 1
  unfold verdict
  refine bind_congr fun g => ?_
  simp only [lazyComp, simulateQ_bind, OTree.simulateQ_toComp, run_pkTree, pure_bind,
    simulateQ_unifFwdAnswerImpl_liftM, simulateQ_pure, hK, hcore,
    winTree_run len enc dec allowed secrets adm ht g]

/-- The event `prEvent` of the lazy `verdict` is that of `verdict`. -/
theorem prEvent_lazyVerdict (secrets : ProbComp (Fin E → B)) (ht : 0 < t)
    (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (hK : ∀ f H, K f H = build f (pkOf len enc dec H (secOf f)))
    (hcore : ∀ f p, core (build f p) = (secOf f, p))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (f : J → Y) :
    prEvent (lazyVerdict len enc dec allowed adm secOf build leak adv P f) =
      prEvent (verdict len enc dec secrets allowed adm ht K core leak adv P f) := by
  rw [prEvent_def, prEvent_def, evalDist_lazyVerdict len enc dec allowed adm secrets ht K core
    secOf build hK hcore leak adv P f]

end verdict

/-- The lazy `keyVerdict` has the output law of `keyVerdict`. -/
theorem evalDist_lazyKeyVerdict (K : (J → Y) → (D → Y) → Kt)
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (hK : ∀ f H, K f H = build f (pkOf len enc dec H (secOf f))) (R : Kt → Prop)
    (f : J → Y) :
    𝒟[lazyKeyVerdict len enc dec secOf build R f] = 𝒟[keyVerdict K R f] := by
  rw [lazyKeyVerdict, evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [completeTable_empty]
  congr 1
  unfold keyVerdict
  refine bind_congr fun g => ?_
  simp only [lazyKeyComp, simulateQ_bind, OTree.simulateQ_toComp, run_pkTree, pure_bind,
    simulateQ_pure, hK]

/-- The event `prEvent` of the lazy `keyVerdict` is that of `keyVerdict`. -/
theorem prEvent_lazyKeyVerdict (K : (J → Y) → (D → Y) → Kt)
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (hK : ∀ f H, K f H = build f (pkOf len enc dec H (secOf f))) (R : Kt → Prop)
    (f : J → Y) :
    prEvent (lazyKeyVerdict len enc dec secOf build R f) = prEvent (keyVerdict K R f) := by
  rw [prEvent_def, prEvent_def, evalDist_lazyKeyVerdict len enc dec K secOf build hK R f]

end law

section dist
variable [DecidableEq D] [Fintype J] [DecidableEq J] [SampleableType Y] [Inhabited Y]

/-- The lazy `D_A`: it queries every item (`queryAll`, `Fintype.card J` queries), then
    `lazyVerdict`, which samples the hash oracle lazily. -/
noncomputable def prfDistLazy (secOf : (J → Y) → Fin E → B)
    (build : (J → Y) → (Fin E → B) → Kt) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    ProbComp (OTree J Y (ProbComp Prop)) :=
  pure (queryAll (lazyVerdict len enc dec allowed adm secOf build leak adv P))

/-- The lazy `D_A` makes one query per item. -/
theorem prfDistLazy_within (secOf : (J → Y) → Fin E → B)
    (build : (J → Y) → (Fin E → B) → Kt) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    ∀ T ∈ support (prfDistLazy len enc dec allowed adm secOf build leak adv P),
      T.Within (Fintype.card J) := by
  intro T hT
  simp only [prfDistLazy, support_pure, Set.mem_singleton_iff] at hT
  exact hT ▸ queryAll_within _

/-- The lazy `D_R` of an event `R` of the key: it queries every item, then `lazyKeyVerdict`. -/
noncomputable def keyDistLazy (secOf : (J → Y) → Fin E → B)
    (build : (J → Y) → (Fin E → B) → Kt) (R : Kt → Prop) :
    ProbComp (OTree J Y (ProbComp Prop)) :=
  pure (queryAll (lazyKeyVerdict len enc dec secOf build R))

/-- The lazy `D_R` makes one query per item. -/
theorem keyDistLazy_within (secOf : (J → Y) → Fin E → B)
    (build : (J → Y) → (Fin E → B) → Kt) (R : Kt → Prop) :
    ∀ T ∈ support (keyDistLazy len enc dec secOf build R), T.Within (Fintype.card J) := by
  intro T hT
  simp only [keyDistLazy, support_pure, Set.mem_singleton_iff] at hT
  exact hT ▸ queryAll_within _

section advantage
variable [Fintype D] {S : Type} [SampleableType S] (F : S → J → Y)

/-- The lazy `D_R` has the PRF advantage of `D_R`, for every `F`. -/
theorem prfAdvantage_keyDistLazy (K : (J → Y) → (D → Y) → Kt) (secOf : (J → Y) → Fin E → B)
    (build : (J → Y) → (Fin E → B) → Kt)
    (hK : ∀ f H, K f H = build f (pkOf len enc dec H (secOf f))) (R : Kt → Prop) :
    prfAdvantage F (keyDistLazy len enc dec secOf build R) = prfAdvantage F (keyDist K R) := by
  have hr : prEvent (prfReal F (keyDistLazy len enc dec secOf build R)) =
      prEvent (prfReal F (keyDist K R)) := by
    simp only [prfReal, keyDistLazy, keyDist, pure_bind, run_queryAll]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun s =>
      prEvent_lazyKeyVerdict len enc dec K secOf build hK R (F s)
  have hi : prEvent (prfIdeal (keyDistLazy len enc dec secOf build R)) =
      prEvent (prfIdeal (keyDist K R)) := by
    simp only [prfIdeal, keyDistLazy, keyDist, pure_bind, run_queryAll]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun f =>
      prEvent_lazyKeyVerdict len enc dec K secOf build hK R f
  unfold prfAdvantage
  rw [hr, hi]

section verdict
variable [DecidableEq B]

/-- The lazy `D_A` has the PRF advantage of `D_A`, for every `F`. -/
theorem prfAdvantage_prfDistLazy
    (secrets : ProbComp (Fin E → B)) (ht : 0 < t)
    (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt)
    (hK : ∀ f H, K f H = build f (pkOf len enc dec H (secOf f)))
    (hcore : ∀ f p, core (build f p) = (secOf f, p))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    prfAdvantage F (prfDistLazy len enc dec allowed adm secOf build leak adv P) =
      prfAdvantage F (prfDist len enc dec secrets allowed adm ht K core leak adv P) := by
  have hr : prEvent (prfReal F (prfDistLazy len enc dec allowed adm secOf build leak adv P)) =
      prEvent (prfReal F (prfDist len enc dec secrets allowed adm ht K core leak adv P)) := by
    simp only [prfReal, prfDistLazy, prfDist, pure_bind, run_queryAll]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun s =>
      prEvent_lazyVerdict len enc dec allowed adm secrets ht K core secOf build hK hcore leak adv
        P (F s)
  have hi : prEvent (prfIdeal (prfDistLazy len enc dec allowed adm secOf build leak adv P)) =
      prEvent (prfIdeal (prfDist len enc dec secrets allowed adm ht K core leak adv P)) := by
    simp only [prfIdeal, prfDistLazy, prfDist, pure_bind, run_queryAll]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun f =>
      prEvent_lazyVerdict len enc dec allowed adm secrets ht K core secOf build hK hcore leak adv
        P f
  unfold prfAdvantage
  rw [hr, hi]

end verdict

end advantage

end dist

end lazy

/-! ## Cost -/

section cost

/-- The queries of an oracle algorithm are the hash queries of its oracle computation: if `T`
    queries at most `q` points on every path, `T.toComp` makes at most `q` queries to the hash
    oracle (the right summand), on every path. -/
theorem OTree.toComp_isQueryBoundP {D Y α : Type} {T : OTree D Y α} {q : ℕ} (h : T.Within q) :
    IsQueryBoundP T.toComp (fun i => i.isRight = true) q := by
  induction h with
  | done a q => exact isQueryBoundP_pure _ a q
  | query x next q _ ih =>
    simp only [OTree.toComp, isQueryBoundP_query_bind_iff]
    exact ⟨by simp, fun u => by simpa using ih u⟩

variable {J Kt Λ B D Y : Type} {E t : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool)

/-- Cost of the lazy `D_A`, in the hash queries of `lazyComp`. When the adversary makes at most
    `Q` hash queries (`hQ`) and every chain has at most `L` links (`hL`), every path of
    `lazyComp` that the adversary can produce makes at most `E·L + Q + t·L + (t·L + t·(t·L))`
    queries to the hash oracle: `E·L` for the commitments, then (the adversary run makes none)
    `Q + t·L` for the adversary's queries and the signatures of at most `t` requests, `t·L`
    for the walks of the verification, and `t·(t·L)` for the walks of `Follows` (`winTree_within`).
    The adversary is run once, as `lazyComp` is written. -/
theorem lazyComp_isQueryBoundP {L Q : ℕ} (hL : ∀ e, len e ≤ L)
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (f : J → Y) :
    IsQueryBoundP (lazyComp len enc dec allowed adm secOf build leak adv P f)
      (fun i => i.isRight = true) (E * L + (Q + t * L + (t * L + t * (t * L)))) := by
  unfold lazyComp
  refine isQueryBoundP_bind_le (m := Q + t * L + (t * L + t * (t * L)))
    (OTree.toComp_isQueryBoundP (pkTree_within_of_le len enc dec hL (secOf f))) (fun p _ => ?_)
    le_rfl
  refine isQueryBoundP_bind_le (n := 0) (isQueryBoundP_liftM_isRight _) (fun a ha => ?_)
    (Nat.zero_add _).le
  have ha' : a ∈ support (adv (p, leak (build f p))) := (mem_support_liftComp_iff _ a).mp ha
  exact isQueryBoundP_bind_le (m := 0)
    (OTree.toComp_isQueryBoundP (winTree_within len enc dec allowed hL adm (secOf f, p)
      (hQ _ a ha'))) (fun w _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le

/-- The lazy `D_R` of an event of the key makes at most `E·L` hash queries, the commitments. -/
theorem lazyKeyComp_isQueryBoundP {L : ℕ} (hL : ∀ e, len e ≤ L)
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt) (R : Kt → Prop)
    (f : J → Y) :
    IsQueryBoundP (lazyKeyComp len enc dec secOf build R f) (fun i => i.isRight = true)
      (E * L) := by
  unfold lazyKeyComp
  exact isQueryBoundP_bind_le (m := 0)
    (OTree.toComp_isQueryBoundP (pkTree_within_of_le len enc dec hL (secOf f)))
    (fun _ _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le

section cache
variable [DecidableEq D] [SampleableType Y]

/-- In every run of the lazy simulation of `lazyComp` (`lazyVerdict` is the output of this run),
    the lazily sampled oracle ends with at most `E·L + Q + t·L + (t·L + t·(t·L))` entries: it
    samples that many hash values at most, one for each point that is queried for the first
    time (`lazyComp_isQueryBoundP`, and VCVio's
    `enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle`). -/
theorem lazyComp_enncard_le {L Q : ℕ} (hL : ∀ e, len e ≤ L)
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (f : J → Y)
    {z : Prop × (D →ₒ Y).QueryCache}
    (hz : z ∈ support ((simulateQ (D →ₒ Y).romImpl
      (lazyComp len enc dec allowed adm secOf build leak adv P f)).run ∅)) :
    QueryCache.enncard z.2 ≤ ((E * L + (Q + t * L + (t * L + t * (t * L))) : ℕ) : ℝ≥0∞) :=
  enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle
    (lazyComp_isQueryBoundP len enc dec allowed adm hL secOf build leak adv P hQ f) hz

/-- The same for `lazyKeyComp`: at most `E·L` entries. -/
theorem lazyKeyComp_enncard_le {L : ℕ} (hL : ∀ e, len e ≤ L)
    (secOf : (J → Y) → Fin E → B) (build : (J → Y) → (Fin E → B) → Kt) (R : Kt → Prop)
    (f : J → Y) {z : Prop × (D →ₒ Y).QueryCache}
    (hz : z ∈ support ((simulateQ (D →ₒ Y).romImpl
      (lazyKeyComp len enc dec secOf build R f)).run ∅)) :
    QueryCache.enncard z.2 ≤ ((E * L : ℕ) : ℝ≥0∞) :=
  enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle
    (lazyKeyComp_isQueryBoundP len enc dec hL secOf build R f) hz

end cache

end cost

end Derive

end Introspection.Malleable.Chain
