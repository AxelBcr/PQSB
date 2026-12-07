import Introspection.Malleable.Chain.DerivePrf
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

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
      of `queryAll`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive

/-! ## Composition of oracle algorithms -/

section tree
variable {X Y α β : Type}

/-- Run `T`, then the algorithm `k` of its result, against the same oracle. -/
def OTree.bind : OTree X Y α → (α → OTree X Y β) → OTree X Y β
  | .done a, k => k a
  | .query x next, k => .query x fun y => (next y).bind k

/-- Running `T.bind k` runs `T`, then `k` of its result. -/
theorem OTree.run_bind (f : X → Y) (T : OTree X Y α) (k : α → OTree X Y β) :
    (T.bind k).run f = (k (T.run f)).run f := by
  induction T with
  | done a => rfl
  | query x next ih => simp only [OTree.bind, OTree.run, ih]

/-- A bound on the queries is a bound for every larger number. -/
theorem OTree.Within.mono {T : OTree X Y α} {q q' : ℕ} (h : T.Within q) (hq : q ≤ q') :
    T.Within q' := by
  induction h generalizing q' with
  | done a q => exact .done a q'
  | query x next q _ ih =>
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    exact .query x next q'' fun y => ih y (by omega)

/-- The queries of `T.bind k` are those of `T` and those of `k`. -/
theorem OTree.Within.bind {T : OTree X Y α} {k : α → OTree X Y β} {q r : ℕ} (hT : T.Within q)
    (hk : ∀ a, (k a).Within r) : (T.bind k).Within (q + r) := by
  induction hT with
  | done a q => exact (hk a).mono (Nat.le_add_left r q)
  | query x next q _ ih =>
    rw [show q + 1 + r = q + r + 1 by omega]
    exact .query _ _ _ fun y => ih y

/-- The results of `n` algorithms, run one after the other. -/
def OTree.finSeq : (n : ℕ) → (Fin n → OTree X Y α) → OTree X Y (Fin n → α)
  | 0, _ => .done Fin.elim0
  | n + 1, T => (T 0).bind fun a => (OTree.finSeq n fun i => T i.succ).bind fun r =>
      .done (Fin.cons a r)

/-- `finSeq` returns the results of the algorithms. -/
theorem OTree.run_finSeq (f : X → Y) : ∀ (n : ℕ) (T : Fin n → OTree X Y α),
    (OTree.finSeq n T).run f = fun i => (T i).run f
  | 0, T => funext fun i => i.elim0
  | n + 1, T => by
    funext i
    simp only [OTree.finSeq, OTree.run_bind, OTree.run_finSeq f n, OTree.run]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `finSeq` queries at most the sum of the bounds of the algorithms. -/
theorem OTree.finSeq_within : ∀ (n : ℕ) (T : Fin n → OTree X Y α) (q : Fin n → ℕ),
    (∀ i, (T i).Within (q i)) → (OTree.finSeq n T).Within (∑ i, q i)
  | 0, T, q, _ => by simpa [OTree.finSeq] using OTree.Within.done (Fin.elim0 : Fin 0 → α) 0
  | n + 1, T, q, h => by
    rw [Fin.sum_univ_succ]
    refine (h 0).bind fun a => ?_
    exact (((OTree.finSeq_within n (fun i => T i.succ) (fun i => q i.succ) fun i => h i.succ).bind
      fun r => OTree.Within.done (Fin.cons a r : Fin (n + 1) → α) 0)).mono (Nat.add_zero _).le

/-- Run the algorithms `T 0, ..., T (n - 1)`; true when all of them return true. -/
def OTree.all (n : ℕ) (T : Fin n → OTree X Y Prop) : OTree X Y Prop :=
  (OTree.finSeq n T).bind fun ps => .done (∀ i, ps i)

/-- Run the algorithms `T 0, ..., T (n - 1)`; true when one of them returns true. -/
def OTree.any (n : ℕ) (T : Fin n → OTree X Y Prop) : OTree X Y Prop :=
  (OTree.finSeq n T).bind fun ps => .done (∃ i, ps i)

theorem OTree.run_all (f : X → Y) (n : ℕ) (T : Fin n → OTree X Y Prop) :
    (OTree.all n T).run f = ∀ i, (T i).run f := by
  simp [OTree.all, OTree.run_bind, OTree.run_finSeq, OTree.run]

theorem OTree.run_any (f : X → Y) (n : ℕ) (T : Fin n → OTree X Y Prop) :
    (OTree.any n T).run f = ∃ i, (T i).run f := by
  simp [OTree.any, OTree.run_bind, OTree.run_finSeq, OTree.run]

/-- `all` of `n` algorithms of at most `L` queries each queries at most `n * L` points. -/
theorem OTree.all_within {n L : ℕ} {T : Fin n → OTree X Y Prop} (h : ∀ i, (T i).Within L) :
    (OTree.all n T).Within (n * L) := by
  unfold OTree.all
  simpa using (OTree.finSeq_within n T (fun _ => L) h).bind
    (k := fun ps => (OTree.done (∀ i, ps i) : OTree X Y Prop)) (r := 0) fun _ => .done _ 0

/-- `any` of `n` algorithms of at most `L` queries each queries at most `n * L` points. -/
theorem OTree.any_within {n L : ℕ} {T : Fin n → OTree X Y Prop} (h : ∀ i, (T i).Within L) :
    (OTree.any n T).Within (n * L) := by
  unfold OTree.any
  simpa using (OTree.finSeq_within n T (fun _ => L) h).bind
    (k := fun ps => (OTree.done (∃ i, ps i) : OTree X Y Prop)) (r := 0) fun _ => .done _ 0

end tree

/-! ## The walks and the commitments as oracle algorithms -/

section chain
variable {B D Y : Type} {E : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

/-- The walk of `j` links of entry `e` from depth `d`, as an oracle algorithm: link `d + i`
    queries `enc e (d + i) b` and reads the answer through `dec e (d + i)`. -/
def walkTree (e : Fin E) : ℕ → ℕ → B → OTree D Y B
  | _, 0, b => .done b
  | d, j + 1, b => .query (enc e d b) fun y => walkTree e (d + 1) j (dec e d y)

/-- Against the table `H`, `walkTree` computes `walk`. -/
theorem run_walkTree (H : D → Y) (e : Fin E) :
    ∀ (j d : ℕ) (b : B), (walkTree enc dec e d j b).run H = walk enc dec H e d j b
  | 0, _, _ => rfl
  | j + 1, d, b => by
    simp only [walkTree, OTree.run, run_walkTree H e j, walk_succ']

/-- A walk of `j` links queries `j` points. -/
theorem walkTree_within (e : Fin E) :
    ∀ (j d : ℕ) (b : B), (walkTree enc dec e d j b : OTree D Y B).Within j
  | 0, _, _ => .done _ _
  | j + 1, d, _ => .query _ _ _ fun _ => walkTree_within e j (d + 1) _

/-- The commitments `pkOf len enc dec H x` as an oracle algorithm: the chains of the entries,
    one after the other. -/
def pkTree (x : Fin E → B) : OTree D Y (Fin E → B) :=
  OTree.finSeq E fun e => walkTree enc dec e 0 (len e) (x e)

/-- Against the table `H`, `pkTree` computes the commitments `pkOf`. -/
theorem run_pkTree (H : D → Y) (x : Fin E → B) :
    (pkTree len enc dec x).run H = pkOf len enc dec H x := by
  simp only [pkTree, OTree.run_finSeq, run_walkTree]
  rfl

/-- The commitments query one point per link: the sum of the chain lengths. -/
theorem pkTree_within (x : Fin E → B) :
    (pkTree len enc dec x : OTree D Y (Fin E → B)).Within (∑ e, len e) :=
  OTree.finSeq_within E _ len fun e => walkTree_within enc dec e (len e) 0 (x e)

/-- `E * L` queries when every chain has at most `L` links. -/
theorem pkTree_within_of_le {L : ℕ} (hL : ∀ e, len e ≤ L) (x : Fin E → B) :
    (pkTree len enc dec x : OTree D Y (Fin E → B)).Within (E * L) := by
  refine (pkTree_within len enc dec x).mono ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ len L fun e _ => hL e

end chain

/-! ## From oracle algorithms to oracle computations -/

section bridge
variable {D Y α : Type}

/-- The oracle algorithm as an oracle computation with a hash oracle `D →ₒ Y` beside the
    uniform one: each query is a query of the hash oracle. -/
def OTree.toComp : OTree D Y α → OracleComp (unifSpec + (D →ₒ Y)) α
  | .done a => pure a
  | .query x next =>
    (liftM ((unifSpec + (D →ₒ Y)).query (Sum.inr x)) : OracleComp (unifSpec + (D →ₒ Y)) Y) >>=
      fun y => (next y).toComp

/-- Answering the hash queries with a fixed function `H` runs the algorithm against `H`. -/
theorem OTree.simulateQ_toComp (H : D → Y) (T : OTree D Y α) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H : QueryImpl (D →ₒ Y) Id)) T.toComp =
      pure (T.run H) := by
  induction T with
  | done a => simp [OTree.toComp, OTree.run]
  | query x next ih =>
    have h : (unifFwdAnswerImpl (QueryImpl.ofFn H : QueryImpl (D →ₒ Y) Id)) (Sum.inr x) =
        (pure (H x) : ProbComp Y) := by
      simp [unifFwdAnswerImpl]
      rfl
    simp only [OTree.toComp, OTree.run, simulateQ_bind, simulateQ_spec_query, h, pure_bind, ih]

end bridge

/-! ## The win check as an oracle algorithm -/

section win
variable {B D Y : Type} {E t : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)

/-- The run of the adversary tree `a` against the chain scheme on the secrets `x`, from the
    answered requests `τ` (`run` of `Malleable/Basic.lean`): a hash query of the tree is a query,
    and the signature of a request is the walk of its secret. -/
def runTree (x : Fin E → B) :
    Tree D Y (Sel E) B t → Requests (Sel E) B t →
      OTree D Y (Option ((Fin t → Sel E) × (Fin t → B) × Requests (Sel E) B t))
  | .done n s, τ => .done (some (n, s, τ))
  | .query y next, τ => .query y fun v => runTree x (next v) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      (walkTree enc dec n.1 0 (min n.2 (len n.1)) (x n.1)).bind fun s =>
        runTree x (next s) (Function.update τ i (some (n, s)))
    else .done none

/-- The number of components that have no answered request yet. -/
def openSlots {N S : Type} (τ : Requests N S t) : ℕ :=
  (Finset.univ.filter fun i => (τ i).isNone).card

theorem openSlots_empty {N S : Type} : openSlots (Requests.empty : Requests N S t) = t := by
  simp [openSlots, Requests.empty]

theorem openSlots_pos {N S : Type} {τ : Requests N S t} {i : Fin t} (h : (τ i).isNone = true) :
    0 < openSlots τ :=
  Finset.card_pos.mpr ⟨i, by simpa using h⟩

/-- An answered request closes one component. -/
theorem openSlots_update {N S : Type} {τ : Requests N S t} {i : Fin t}
    (h : (τ i).isNone = true) (v : N × S) :
    openSlots (Function.update τ i (some v)) + 1 = openSlots τ := by
  unfold openSlots
  have hs : (Finset.univ.filter fun j => (Function.update τ i (some v) j).isNone) =
      (Finset.univ.filter fun j => (τ j).isNone).erase i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hs]
  exact Finset.card_erase_add_one (by simpa using h)

/-- If the tree `a` makes at most `Q` hash queries and at most `r` components have no answered
    request yet (`openSlots τ ≤ r`), `runTree` from the requests `τ` queries at most
    `Q + r·L` points: `Q` for the tree, and at most `L` (a walk of at most `L` links) for the
    signature of each of the at most `r` requests that it can still answer. -/
theorem runTree_within {L : ℕ} (hL : ∀ e, len e ≤ L) (x : Fin E → B)
    (a : Tree D Y (Sel E) B t) :
    ∀ (Q : ℕ), a.Within Q → ∀ (τ : Requests (Sel E) B t) (r : ℕ), openSlots τ ≤ r →
      (runTree len enc dec allowed x a τ).Within (Q + r * L) := by
  induction a with
  | done n s => exact fun _ _ _ _ _ => .done _ _
  | query y next ih =>
    intro Q hq τ r hr
    cases hq with
    | query _ _ q hq =>
      rw [show q + 1 + r * L = q + r * L + 1 by omega]
      exact .query _ _ _ fun v => ih v q (hq v) τ r hr
  | request i n next ih =>
    intro Q hq τ r hr
    cases hq with
    | request _ _ _ _ hq =>
      simp only [runTree]
      split_ifs with hc
      · have hτ : (τ i).isNone = true := (Bool.and_eq_true_iff.mp hc).1
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := openSlots_pos hτ; omega⟩
        have hw := (walkTree_within enc dec n.1 (min n.2 (len n.1)) 0 (x n.1)).mono
          ((min_le_right _ _).trans (hL n.1))
        refine (hw.bind fun s => ih s Q (hq s) _ r' ?_).mono (le_of_eq ?_)
        · have := openSlots_update hτ (n, s)
          omega
        · ring
      · exact .done _ _

/-- The walks of the verification: every opening `s i` is walked forward from its depth
    `(n i).2`, and its end compared with the commitment of its entry. -/
def walksTree (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) : OTree D Y Prop :=
  OTree.all t fun i =>
    (walkTree enc dec (n i).1 (n i).2 (len (n i).1 - (n i).2) (s i)).bind fun v =>
      .done (v = p (n i).1)

/-- Against the table `H`, `walksTree` checks that every opening walks to the commitment of its
    entry (the second part of `Valid`). -/
theorem run_walksTree (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) :
    (walksTree len enc dec p n s).run H =
      ∀ i, walk enc dec H (n i).1 (n i).2 (len (n i).1 - (n i).2) (s i) = p (n i).1 := by
  simp [walksTree, OTree.run_all, OTree.run_bind, run_walkTree, OTree.run]

/-- `walksTree` queries at most `t·L` points when every chain has at most `L` links. -/
theorem walksTree_within {L : ℕ} (hL : ∀ e, len e ≤ L) (p : Fin E → B) (n : Fin t → Sel E)
    (s : Fin t → B) : (walksTree len enc dec p n s : OTree D Y Prop).Within (t * L) :=
  OTree.all_within fun i => by
    have h := (walkTree_within enc dec (n i).1 (len (n i).1 - (n i).2) (n i).2 (s i)).bind
      (k := fun v => (OTree.done (v = p (n i).1) : OTree D Y Prop)) (r := 0) fun _ => .done _ 0
    exact h.mono (by have := hL (n i).1; omega)

/-- Whether the opening `y` of the selection `n` follows from the answered requests `τ`
    (`Follows`): the requests for the same entry at a depth `d ≤ n.2` are walked forward. -/
def followsTree (τ : Requests (Sel E) B t) (n : Sel E) (y : B) : OTree D Y Prop :=
  OTree.any t fun j =>
    match τ j with
    | none => .done False
    | some ((e, d), r) =>
      if e = n.1 ∧ d ≤ n.2 then
        (walkTree enc dec e d (n.2 - d) r).bind fun v => .done (v = y)
      else .done False

/-- Against the table `H`, `followsTree` decides `Follows`. -/
theorem run_followsTree (H : D → Y) (τ : Requests (Sel E) B t) (n : Sel E) (y : B) :
    (followsTree enc dec τ n y).run H ↔ Follows enc dec H τ n y := by
  rw [followsTree, OTree.run_any]
  unfold Follows
  refine exists_congr fun j => ?_
  rcases hτ : τ j with _ | ⟨⟨e, d⟩, r⟩
  · simp [OTree.run]
  · by_cases hc : e = n.1 ∧ d ≤ n.2
    · obtain ⟨rfl, hd⟩ := hc
      simp [hd, OTree.run_bind, run_walkTree, OTree.run]
    · simp only [hc, ite_false, OTree.run, false_iff]
      rintro ⟨d', r', h, hd, -⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨he, rfl⟩, -⟩ := h
      exact hc ⟨he, hd⟩

/-- `followsTree` queries at most `t·L` points when the depth of the selection is at most `L`. -/
theorem followsTree_within {L : ℕ} (τ : Requests (Sel E) B t) (n : Sel E) (y : B)
    (hn : n.2 ≤ L) : (followsTree enc dec τ n y : OTree D Y Prop).Within (t * L) :=
  OTree.any_within fun j => by
    rcases τ j with _ | ⟨⟨e, d⟩, r⟩
    · exact .done _ _
    · dsimp only
      split_ifs
      · exact ((walkTree_within enc dec e (n.2 - d) d r).bind
          (k := fun v => (OTree.done (v = y) : OTree D Y Prop)) (r := 0) fun _ => .done _ 0).mono
          (by omega)
      · exact .done _ _

/-- The win check of the chain scheme on the key `k = (secrets, commitments)` as an oracle
    algorithm: run the tree `a` (`runTree`); if it ends with the openings `s` of the selections
    `n` and the answered requests `τ`, check that the selections pass `adm` and their depths
    are below the chain lengths, walk the openings to the commitments (`walksTree`), and
    check that some opening does not follow from `τ` (`followsTree`). -/
def winTree (adm : (Fin t → Sel E) → Bool) (k : (Fin E → B) × (Fin E → B))
    (a : Tree D Y (Sel E) B t) : OTree D Y Prop :=
  (runTree len enc dec allowed k.1 a Requests.empty).bind fun
    | none => .done False
    | some (n, s, τ) =>
      if adm n = true ∧ ∀ i, (n i).2 < len (n i).1 then
        (walksTree len enc dec k.2 n s).bind fun w =>
          (OTree.all t fun i => followsTree enc dec τ (n i) (s i)).bind fun f =>
            .done (w ∧ ¬ f)
      else .done False

/-- If the tree `a` makes at most `Q` hash queries and every chain has at most `L` links, the
    win check queries at most `Q + t·L + (t·L + t·(t·L))` points: the tree and the signatures
    of at most `t` requests (`Q + t·L`), the `t` walks of the verification (`t·L`), and for each
    of the `t` selections the walks of the at most `t` requests (`t·(t·L)`; they are made only
    when the depths are below the chain lengths, so below `L`). -/
theorem winTree_within {L Q : ℕ} (hL : ∀ e, len e ≤ L) (adm : (Fin t → Sel E) → Bool)
    (k : (Fin E → B) × (Fin E → B)) {a : Tree D Y (Sel E) B t} (ha : a.Within Q) :
    (winTree len enc dec allowed adm k a : OTree D Y Prop).Within
      (Q + t * L + (t * L + t * (t * L))) := by
  refine (runTree_within len enc dec allowed hL k.1 a Q ha Requests.empty t
    openSlots_empty.le).bind ?_
  rintro (_ | ⟨n, s, τ⟩)
  · exact .done _ _
  · dsimp only
    split_ifs with hc
    · refine (walksTree_within len enc dec hL k.2 n s).bind fun w => ?_
      have h2 : ∀ i, (followsTree enc dec τ (n i) (s i) : OTree D Y Prop).Within (t * L) :=
        fun i => followsTree_within enc dec τ (n i) (s i)
          (by have := hc.2 i; have := hL (n i).1; omega)
      exact ((OTree.all_within h2).bind fun f => OTree.Within.done (w ∧ ¬ f) 0).mono
        (le_of_eq (by ring))
    · exact .done _ _

section scheme
variable [DecidableEq B] (secrets : ProbComp (Fin E → B)) (adm : (Fin t → Sel E) → Bool)
  (ht : 0 < t)

theorem scheme_allowed :
    (Chain.scheme len enc dec secrets allowed adm ht).allowed = allowed := rfl

theorem scheme_pk (k : (Fin E → B) × (Fin E → B)) :
    (Chain.scheme len enc dec secrets allowed adm ht).pk k = k.2 := rfl

theorem scheme_sign (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (i : Fin t) (n : Sel E) :
    (Chain.scheme len enc dec secrets allowed adm ht).sign H k i n =
      walk enc dec H n.1 0 (min n.2 (len n.1)) (k.1 n.1) := rfl

theorem scheme_verify (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) :
    (Chain.scheme len enc dec secrets allowed adm ht).verify H p n s =
      (adm n && decide (Valid len enc dec H p n s)) := rfl

theorem mem_scheme_mall (H : D → Y) (p : Fin E → B) (τ : Requests (Sel E) B t)
    (z : (Fin t → Sel E) × (Fin t → B)) :
    z ∈ (Chain.scheme len enc dec secrets allowed adm ht).mall H p τ ↔
      (adm z.1 && decide (Valid len enc dec H p z.1 z.2)) = true ∧
        ∀ i, Follows enc dec H τ (z.1 i) (z.2 i) := Iff.rfl

/-- `runTree` is `run` of the chain scheme on the key `(x, p)`. -/
theorem run_runTree (H : D → Y) (x p : Fin E → B) (a : Tree D Y (Sel E) B t) :
    ∀ τ : Requests (Sel E) B t, (runTree len enc dec allowed x a τ).run H =
      run (Chain.scheme len enc dec secrets allowed adm ht) H (x, p) a τ := by
  induction a with
  | done n s => intro τ; rfl
  | query y next ih =>
    intro τ
    simp only [runTree, OTree.run, run]
    exact ih (H y) τ
  | request i n next ih =>
    intro τ
    simp only [runTree, run, scheme_allowed, scheme_sign]
    by_cases hc : ((τ i).isNone && allowed τ.asked i n) = true
    · simp only [hc, ↓reduceIte, OTree.run_bind, run_walkTree]
      exact ih _ _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, OTree.run]

/-- The win check, run, is `wins` of the chain scheme on the key `k`, for every distribution of
    the secrets. -/
theorem winTree_run (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) :
    (winTree len enc dec allowed adm k a).run H ↔
      wins (Chain.scheme len enc dec secrets allowed adm ht) H k a := by
  obtain ⟨x, p⟩ := k
  rw [winTree, OTree.run_bind, run_runTree len enc dec allowed secrets adm ht H x p]
  unfold wins
  rcases hr : run (Chain.scheme len enc dec secrets allowed adm ht) H (x, p) a Requests.empty with
    _ | ⟨n, s, τ⟩
  · simp [OTree.run]
  · constructor
    · intro h
      dsimp only at h
      by_cases hc : adm n = true ∧ ∀ i, (n i).2 < len (n i).1
      · rw [ite_eq_left hc] at h
        simp only [OTree.run_bind, run_walksTree, OTree.run_all, run_followsTree, OTree.run] at h
        refine ⟨n, s, τ, rfl, ?_, fun hm => h.2 ((mem_scheme_mall len enc dec allowed secrets adm
          ht H p τ (n, s)).mp hm).2⟩
        simp only [scheme_pk, scheme_verify, Bool.and_eq_true, decide_eq_true_eq, Valid]
        exact ⟨hc.1, fun i => ⟨hc.2 i, h.1 i⟩⟩
      · rw [ite_eq_right hc] at h
        exact h.elim
    · rintro ⟨n', s', τ', h, hv, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [scheme_pk, scheme_verify, Bool.and_eq_true, decide_eq_true_eq, Valid] at hv
      have hc : adm n = true ∧ ∀ i, (n i).2 < len (n i).1 := ⟨hv.1, fun i => (hv.2 i).1⟩
      dsimp only
      rw [ite_eq_left hc]
      simp only [OTree.run_bind, run_walksTree, OTree.run_all, run_followsTree, OTree.run]
      refine ⟨fun i => (hv.2 i).2, fun hf => hm ?_⟩
      refine (mem_scheme_mall len enc dec allowed secrets adm ht H p τ (n, s)).mpr ⟨?_, hf⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Valid]
      exact hv

end scheme

end win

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
