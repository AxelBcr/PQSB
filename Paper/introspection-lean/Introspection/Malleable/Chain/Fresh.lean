import Introspection.Malleable.Chain.Program

/-! Proposition 1 for hash chains: fresh oracle answers that land on a chain.

    In the ideal game with distinct chain values, the adversary's queries at
    points that are not programmed are answered by the uniform table `g`.
    * `advHit_le`: one of its at most `Q` queries is answered with one of the
      `E' = ∑ e, len e` link values: probability at most `Q·E'/|X|`.
    * `verHit_le`: verification of the decisive opening hashes it forward at
      most `L` times; a step at a point the adversary did not query lands on the
      next value of the decisive chain: probability at most `(Q+L)·L/|X|`.

    Proof. Fix the secrets `x` and the links `ℓ` with `Distinct len x ℓ`; the
    event is empty otherwise. The commitments are then the chain values
    `chainVal x ℓ e (len e)`, whatever `g` is, so the tree of the adversary is
    drawn independently of `g`. Swap the two draws and fix a tree `a` with at
    most `Q` queries.

    `replay` runs `a` as a program that reads `g`: a query at a programmed point
    is answered by its chain value, any other query reads `g`, and a request is
    answered by the chain value of its selection. With distinct chain values it
    follows the real run, so every point that the adversary queries without its
    being programmed is read by the program with the value `g y`
    (`mem_replay_of_mem_queries`). This is the setting of
    `prEvent_tableQueryLog_bad_le`: each read is charged the probability that a
    fresh uniform answer is a bad value.
    * `advHit_le`: a value is bad if it is a link value (`isLink_le`), and the
      program makes at most `Q` reads.
    * `verHit_le`: after the tree, the program hashes the decisive opening
      forward through the same answer rule, at most `L` further reads
      (`verify`, `mem_replay_of_run`). A cell is bad if the run does not query
      it, it is not programmed, and it holds one of the at most `L` later
      values of the chain of the decisive selection. The run reads the table
      only at the points that it queries, so redrawing a cell that it does not
      query leaves the run, the decisive selection and the target values
      unchanged (`outcome_update_eq`, `badV_le`).

    The decisive component is the first one whose opening does not follow from
    the replies. For a selection deeper than its chain, `Follows` reads the
    oracle at the commitment and beyond, which are not programmed points, and
    the program could not compute that without extra reads. A verification hit
    has a decisive component of depth below its chain, and the components
    before it follow. `decP` is the first component of valid depth that does
    not follow, with the chain value in place of the iterates of the table. It
    reads no cell, and it agrees with `decisive` whenever `decisive` returns a
    component of valid depth (`decP_eq`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fresh

section congr
variable {X V K P N S : Type} {t : ℕ}

/-- Two runs that agree on the points that the second one queries, and whose signing agrees,
    are the same run. -/
theorem run_queries_congr (sch : Scheme X V K P N S t) (H H' : X → V) (k k' : K)
    (hsign : ∀ i n, sch.sign H k i n = sch.sign H' k' i n) (a : Tree X V N S t)
    (τ : Requests N S t) (h : ∀ y ∈ queries sch H' k' a τ, H y = H' y) :
    run sch H k a τ = run sch H' k' a τ ∧ queries sch H k a τ = queries sch H' k' a τ := by
  induction a generalizing τ with
  | done n s => simp [run, queries]
  | query y next ih =>
    have hy : H y = H' y := h y List.mem_cons_self
    have hih := ih (H' y) τ fun z hz => h z (List.mem_cons_of_mem _ hz)
    show run sch H k (next (H y)) τ = run sch H' k' (next (H' y)) τ ∧
      y :: queries sch H k (next (H y)) τ = y :: queries sch H' k' (next (H' y)) τ
    rw [hy]
    exact ⟨hih.1, congrArg _ hih.2⟩
  | request i n next ih =>
    by_cases hc : ((τ i).isNone && sch.allowed τ.asked i n) = true
    · have hih := ih (sch.sign H' k' i n) (Function.update τ i (some (n, sch.sign H' k' i n)))
        fun z hz => h z (by simp only [queries, hc, ↓reduceIte]; exact hz)
      simp only [run, queries, hc, ↓reduceIte, hsign]
      exact hih
    · simp [run, queries, hc]

end congr

section replay
variable {X : Type} {E t L : ℕ} [DecidableEq X] (len : Fin E → ℕ) (x : Fin E → X)
  (ℓ : Fin E → Fin L → X)

theorem lookup_eq_none_iff {y : X} : (pairs len x ℓ).lookup y = none ↔ ¬ Programmed len x ℓ y := by
  simp only [List.lookup_eq_none_iff, pairs, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_range, Programmed]
  constructor
  · rintro h ⟨e, k, hk, rfl⟩
    have := h _ ⟨e, ⟨k, hk, rfl⟩⟩
    simp at this
  · rintro h p ⟨e, ⟨k, hk, rfl⟩⟩
    simp only [bne_iff_ne, ne_eq]
    exact fun heq => h ⟨e, k, hk, heq.symm⟩

theorem table_of_lookup_none {g : X → X} {y : X} (h : (pairs len x ℓ).lookup y = none) :
    table len x ℓ g y = g y := by
  simp [table, h]

theorem table_of_lookup_some {g : X → X} {y v : X} (h : (pairs len x ℓ).lookup y = some v) :
    table len x ℓ g y = v := by
  simp [table, h]

/-- Answer a read of the table at `y`: a programmed point is answered by its chain value, any
    other point by an oracle query. -/
def step {α : Type} (y : X) (k : X → OracleComp (CommitReveal.Spec X X) α) :
    OracleComp (CommitReveal.Spec X X) α :=
  match (pairs len x ℓ).lookup y with
  | some v => k v
  | none => do
    let v ← (CommitReveal.Spec X X).query y
    k v

/-- Hash `y` forward `m` times through `step`. -/
def verify : ℕ → X → OracleComp (CommitReveal.Spec X X) Unit
  | 0, _ => pure ()
  | m + 1, y => step len x ℓ y (verify m)

theorem isTotalQueryBound_step {α : Type} (y : X) (k : X → OracleComp (CommitReveal.Spec X X) α)
    (n : ℕ) (hk : ∀ v, IsTotalQueryBound (k v) n) :
    IsTotalQueryBound (step len x ℓ y k) (n + 1) := by
  unfold step
  split
  · exact (hk _).mono (Nat.le_succ n)
  · simp only [isTotalQueryBound_query_bind_iff]
    exact ⟨Nat.succ_pos n, fun v => by simpa using hk v⟩

theorem isTotalQueryBound_verify : ∀ (m : ℕ) (y : X), IsTotalQueryBound (verify len x ℓ m y) m
  | 0, _ => trivial
  | m + 1, y => isTotalQueryBound_step len x ℓ y _ m (isTotalQueryBound_verify m)

variable (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (fin : (Fin t → Sel E) → (Fin t → X) → Requests (Sel E) X t →
    OracleComp (CommitReveal.Spec X X) Unit)

/-- The adversary's tree as a program that reads the table: a query at a programmed point is
    answered by `pure`, any other query by an oracle query, and a request by the chain value;
    at the leaf the program continues with `fin`. -/
def replay : Tree X X (Sel E) X t → Requests (Sel E) X t → OracleComp (CommitReveal.Spec X X) Unit
  | .done n s, τ => fin n s τ
  | .query y next, τ => step len x ℓ y fun v => replay (next v) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      replay (next (chainVal x ℓ n.1 (min n.2 (len n.1))))
        (Function.update τ i (some (n, chainVal x ℓ n.1 (min n.2 (len n.1)))))
    else pure ()

theorem replay_budget {B : ℕ} (hfin : ∀ n s τ, IsTotalQueryBound (fin n s τ) B)
    (a : Tree X X (Sel E) X t) (τ : Requests (Sel E) X t) (q : ℕ) (hq : a.Within q) :
    IsTotalQueryBound (replay len x ℓ allowed fin a τ) (q + B) := by
  induction a generalizing τ q with
  | done n s => rw [replay]; exact (hfin n s τ).mono (Nat.le_add_left _ _)
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      rw [replay]
      exact (isTotalQueryBound_step len x ℓ y _ (q + B) fun v => ih v τ q (hq v)).mono (by omega)
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [replay]
      split
      · exact ih _ _ _ (hq _)
      · trivial

variable (secrets : ProbComp (Fin E → X)) (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- With distinct chain values the signature component is a chain value, whatever the table. -/
theorem sign_eq (hD : Distinct len x ℓ) (g : X → X) {k : (Fin E → X) × (Fin E → X)}
    (hk : k.1 = x) (i : Fin t) (n : Sel E) :
    (scheme len secrets allowed adm ht).sign (table len x ℓ g) k i n =
      chainVal x ℓ n.1 (min n.2 (len n.1)) := by
  show (table len x ℓ g)^[min n.2 (len n.1)] (k.1 n.1) = _
  rw [hk]
  exact iterate_table len hD g (min_le_right _ _)

/-- A query of the run at a point that is not programmed is a query of the replay. -/
theorem mem_replay_of_mem_queries (hD : Distinct len x ℓ) (g : X → X)
    {k : (Fin E → X) × (Fin E → X)} (hk : k.1 = x) (a : Tree X X (Sel E) X t)
    (τ : Requests (Sel E) X t) {y : X}
    (hy : y ∈ queries (scheme len secrets allowed adm ht) (table len x ℓ g) k a τ)
    (hl : (pairs len x ℓ).lookup y = none) :
    ⟨y, g y⟩ ∈ tableQueryLog (replay len x ℓ allowed fin a τ) g := by
  induction a generalizing τ with
  | done n s => simp [queries] at hy
  | query y' next ih =>
    simp only [queries, List.mem_cons] at hy
    rcases h' : (pairs len x ℓ).lookup y' with _ | v
    · have hT := table_of_lookup_none len x ℓ (g := g) h'
      simp only [replay, step, h', tableQueryLog_query_bind]
      rcases hy with rfl | hy
      · exact List.mem_cons_self
      · rw [hT] at hy
        exact List.mem_cons_of_mem _ (ih (g y') τ hy)
    · have hT := table_of_lookup_some len x ℓ (g := g) h'
      simp only [replay, step, h']
      rcases hy with rfl | hy
      · rw [h'] at hl; cases hl
      · rw [hT] at hy
        exact ih v τ hy
  | request i n next ih =>
    simp only [queries, replay] at hy ⊢
    by_cases hc : ((τ i).isNone && (scheme len secrets allowed adm ht).allowed τ.asked i n) = true
    · have hc' : ((τ i).isNone && allowed τ.asked i n) = true := hc
      simp only [hc, hc', ↓reduceIte] at hy ⊢
      rw [sign_eq len x ℓ allowed secrets adm ht hD g hk] at hy
      exact ih _ _ hy
    · simp only [hc] at hy
      simp at hy

/-- What the replay does after the tree is logged by the replay. -/
theorem mem_replay_of_run (hD : Distinct len x ℓ) (g : X → X) {k : (Fin E → X) × (Fin E → X)}
    (hk : k.1 = x) (a : Tree X X (Sel E) X t) (τ : Requests (Sel E) X t)
    {n : Fin t → Sel E} {s : Fin t → X} {τ' : Requests (Sel E) X t}
    (hrun : run (scheme len secrets allowed adm ht) (table len x ℓ g) k a τ = some (n, s, τ'))
    {q} (hq : q ∈ tableQueryLog (fin n s τ') g) :
    q ∈ tableQueryLog (replay len x ℓ allowed fin a τ) g := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    simpa [replay] using hq
  | query y next ih =>
    rcases h' : (pairs len x ℓ).lookup y with _ | v
    · have hT := table_of_lookup_none len x ℓ (g := g) h'
      simp only [run, hT] at hrun
      simp only [replay, step, h', tableQueryLog_query_bind]
      exact List.mem_cons_of_mem _ (ih (g y) τ hrun)
    · have hT := table_of_lookup_some len x ℓ (g := g) h'
      simp only [run, hT] at hrun
      simp only [replay, step, h']
      exact ih v τ hrun
  | request i n' next ih =>
    simp only [run, replay] at hrun ⊢
    by_cases hc : ((τ i).isNone && (scheme len secrets allowed adm ht).allowed τ.asked i n') = true
    · have hc' : ((τ i).isNone && allowed τ.asked i n') = true := hc
      simp only [hc, hc', ↓reduceIte] at hrun ⊢
      rw [sign_eq len x ℓ allowed secrets adm ht hD g hk] at hrun
      exact ih _ _ hrun
    · simp only [hc] at hrun
      cases hrun

/-- Every reply in `τ` is the chain value of its selection. -/
def GoodReplies (τ : Requests (Sel E) X t) : Prop :=
  ∀ i nn r, τ i = some (nn, r) → r = chainVal x ℓ nn.1 (min nn.2 (len nn.1))

omit [DecidableEq X] in
theorem goodReplies_empty : GoodReplies len x ℓ (Requests.empty : Requests (Sel E) X t) := by
  intro i nn r h
  simp [Requests.empty] at h

/-- The replies of a run are chain values. -/
theorem goodReplies_of_run (hD : Distinct len x ℓ) (g : X → X) {k : (Fin E → X) × (Fin E → X)}
    (hk : k.1 = x) (a : Tree X X (Sel E) X t) (τ : Requests (Sel E) X t)
    (hτ : GoodReplies len x ℓ τ) {n : Fin t → Sel E} {s : Fin t → X} {τ' : Requests (Sel E) X t}
    (hrun : run (scheme len secrets allowed adm ht) (table len x ℓ g) k a τ = some (n, s, τ')) :
    GoodReplies len x ℓ τ' := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨_, _, rfl⟩ := hrun
    exact hτ
  | query y next ih => exact ih _ _ hτ hrun
  | request i n' next ih =>
    simp only [run] at hrun
    by_cases hc : ((τ i).isNone && (scheme len secrets allowed adm ht).allowed τ.asked i n') = true
    · simp only [hc, ↓reduceIte] at hrun
      rw [sign_eq len x ℓ allowed secrets adm ht hD g hk] at hrun
      refine ih _ _ ?_ hrun
      intro j nn r hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rfl
      · rw [Function.update_of_ne hji] at hj
        exact hτ j nn r hj
    · simp only [hc] at hrun
      cases hrun

/-- The opening of `n` follows from the replies in `τ`, with the chain value of `n` in place of
    the iterate of the table. -/
def FollowsC (τ : Requests (Sel E) X t) (n : Sel E) (y : X) : Prop :=
  ∃ i d' r, τ i = some ((n.1, d'), r) ∧ d' ≤ n.2 ∧ chainVal x ℓ n.1 n.2 = y

/-- Below the commitment the table does not matter in `Follows`: it is the chain value. -/
theorem follows_iff (hD : Distinct len x ℓ) (g : X → X) {τ : Requests (Sel E) X t}
    (hτ : GoodReplies len x ℓ τ) {n : Sel E} (hn : n.2 < len n.1) {y : X} :
    Follows (table len x ℓ g) τ n y ↔ FollowsC x ℓ τ n y := by
  unfold Follows FollowsC
  refine exists_congr fun i => exists_congr fun d' => exists_congr fun r =>
    and_congr_right fun hi => and_congr_right fun hd => ?_
  have hr : r = chainVal x ℓ n.1 (min d' (len n.1)) := hτ i _ r hi
  rw [Nat.min_eq_left (by omega)] at hr
  have key : (table len x ℓ g)^[n.2 - d'] r = chainVal x ℓ n.1 n.2 := by
    rw [hr, ← iterate_table len hD g (by omega : d' ≤ len n.1), ← Function.iterate_add_apply,
      Nat.sub_add_cancel hd, iterate_table len hD g hn.le]
  rw [key]

open Classical in
/-- The first component of valid depth whose opening does not follow from the replies. -/
noncomputable def decP (n : Fin t → Sel E) (s : Fin t → X) (τ : Requests (Sel E) X t) :
    Option (Fin t) :=
  (List.finRange t).find? fun i =>
    decide ((n i).2 < len (n i).1) && !decide (FollowsC x ℓ τ (n i) (s i))

/-- If the decisive component of the run has valid depth, `decP` finds it. -/
theorem decP_eq (hD : Distinct len x ℓ) (g : X → X) {τ : Requests (Sel E) X t}
    (hτ : GoodReplies len x ℓ τ) {n : Fin t → Sel E} {s : Fin t → X} {i : Fin t}
    (hi : decisive (table len x ℓ g) n s τ = some i) (hd : (n i).2 < len (n i).1) :
    decP len x ℓ n s τ = some i := by
  classical
  unfold decisive at hi
  unfold decP
  rw [List.find?_eq_some_iff_append] at hi ⊢
  obtain ⟨hpi, as, bs, hl, has⟩ := hi
  refine ⟨?_, as, bs, hl, fun a ha => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpi
    exact ⟨hd, fun hF => hpi ((follows_iff len x ℓ hD g hτ hd).mpr hF)⟩
  · have hF := has a ha
    simp only [Bool.not_not, decide_eq_true_eq] at hF
    by_cases hv : (n a).2 < len (n a).1
    · have := (follows_iff len x ℓ hD g hτ hv).mp hF
      simp [hv, this]
    · simp [hv]

/-- Redrawing a cell that the run does not query does not change the run. -/
theorem outcome_update_eq (hD : Distinct len x ℓ) (g : X → X) (t' u : X)
    (a : Tree X X (Sel E) X t)
    (h : t' ∉ advQueries len secrets allowed adm ht x ℓ (Function.update g t' u) a) :
    outcome len secrets allowed adm ht x ℓ (Function.update g t' u) a =
      outcome len secrets allowed adm ht x ℓ g a := by
  have hall : ∀ y ∈ advQueries len secrets allowed adm ht x ℓ (Function.update g t' u) a,
      table len x ℓ g y = table len x ℓ (Function.update g t' u) y := by
    intro y hy
    have hne : y ≠ t' := fun h' => h (h' ▸ hy)
    simp [table, Function.update_of_ne hne]
  exact (run_queries_congr (scheme len secrets allowed adm ht) (table len x ℓ g)
    (table len x ℓ (Function.update g t' u)) (x, pkOf len (table len x ℓ g) x)
    (x, pkOf len (table len x ℓ (Function.update g t' u)) x)
    (fun i n => by
      rw [sign_eq len x ℓ allowed secrets adm ht hD g rfl,
        sign_eq len x ℓ allowed secrets adm ht hD _ rfl])
    a Requests.empty hall).1.symm

/-- The selection and the opening of the first component of valid depth of the output that
    does not follow from the replies. -/
noncomputable def decRob (g : X → X) (a : Tree X X (Sel E) X t) : Option (Sel E × X) :=
  match outcome len secrets allowed adm ht x ℓ g a with
  | some (n, s, τ) => (decP len x ℓ n s τ).map fun i => (n i, s i)
  | none => none

/-- The robust decisive component is the decisive one when that has valid depth. -/
theorem decRob_of_decSel (hD : Distinct len x ℓ) (g : X → X) (a : Tree X X (Sel E) X t)
    {e : Fin E} {d : ℕ} {s : X}
    (hdec : decSel len secrets allowed adm ht x ℓ g a = some ((e, d), s)) (hd : d < len e) :
    decRob len x ℓ allowed secrets adm ht g a = some ((e, d), s) := by
  unfold decSel at hdec
  unfold decRob
  rcases ho : outcome len secrets allowed adm ht x ℓ g a with _ | ⟨n, sA, τ'⟩
  · simp [ho] at hdec
  · simp only [ho, Option.map_eq_some_iff] at hdec ⊢
    obtain ⟨i, hi, hi'⟩ := hdec
    have hτ' : GoodReplies len x ℓ τ' :=
      goodReplies_of_run len x ℓ allowed secrets adm ht hD g rfl a Requests.empty
        (goodReplies_empty len x ℓ) ho
    have hn : n i = (e, d) := (Prod.mk.inj hi').1
    have hdd : (n i).2 < len (n i).1 := by rw [hn]; exact hd
    exact ⟨i, decP_eq len x ℓ hD g hτ' hi hdd, hi'⟩

/-- The program that follows the replay by verifying the decisive opening. -/
noncomputable def finV (n : Fin t → Sel E) (s : Fin t → X) (τ : Requests (Sel E) X t) :
    OracleComp (CommitReveal.Spec X X) Unit :=
  match decP len x ℓ n s τ with
  | some i => verify len x ℓ (len (n i).1 - (n i).2) (s i)
  | none => pure ()

theorem finV_budget (hL : ∀ e, len e ≤ L) (n : Fin t → Sel E) (s : Fin t → X)
    (τ : Requests (Sel E) X t) : IsTotalQueryBound (finV len x ℓ n s τ) L := by
  unfold finV
  split
  · exact (isTotalQueryBound_verify len x ℓ _ _).mono ((Nat.sub_le _ _).trans (hL _))
  · trivial

/-- The iterate `j` of `y` is queried by `verify m y` if it is not programmed. -/
theorem mem_verify (g : X → X) : ∀ (m : ℕ) (y : X) (j : ℕ), j < m →
    (pairs len x ℓ).lookup ((table len x ℓ g)^[j] y) = none →
    ⟨(table len x ℓ g)^[j] y, g ((table len x ℓ g)^[j] y)⟩ ∈
      tableQueryLog (verify len x ℓ m y) g
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, y, j, hj, hl => by
    rcases h' : (pairs len x ℓ).lookup y with _ | v
    · have hT := table_of_lookup_none len x ℓ (g := g) h'
      simp only [verify, step, h', tableQueryLog_query_bind]
      cases j with
      | zero => simp
      | succ j =>
        refine List.mem_cons_of_mem _ ?_
        rw [Function.iterate_succ_apply, hT] at hl ⊢
        exact mem_verify g m (g y) j (by omega) hl
    · have hT := table_of_lookup_some len x ℓ (g := g) h'
      simp only [verify, step, h']
      cases j with
      | zero => simp only [Function.iterate_zero, id_eq] at hl; rw [h'] at hl; cases hl
      | succ j =>
        rw [Function.iterate_succ_apply, hT] at hl ⊢
        exact mem_verify g m v j (by omega) hl

/-- The cell `y` is bad: it is not queried by the run, not programmed, and holds a later value of
    the chain of the decisive component. -/
abbrev badV (a : Tree X X (Sel E) X t) (y : X) (g : X → X) : Prop :=
  y ∉ advQueries len secrets allowed adm ht x ℓ g a ∧ ¬ Programmed len x ℓ y ∧
    ∃ e d s k, decRob len x ℓ allowed secrets adm ht g a = some ((e, d), s) ∧ d < k ∧
      k ≤ len e ∧ g y = chainVal x ℓ e k

/-- A verification hit is a bad cell in the log of the replay followed by the verification. -/
theorem verHit_mem_log (hD : Distinct len x ℓ) (g : X → X) (a : Tree X X (Sel E) X t)
    (hV : VerHit len secrets allowed adm ht x ℓ g a) :
    ∃ q ∈ tableQueryLog (replay len x ℓ allowed (finV len x ℓ) a Requests.empty) g,
      badV len x ℓ allowed secrets adm ht a q.1 g := by
  obtain ⟨e, d, s, j, hdec, hj, hnq, hnp, hval⟩ := hV
  have hd : d < len e := by omega
  have hrob := decRob_of_decSel len x ℓ allowed secrets adm ht hD g a hdec hd
  unfold decSel at hdec
  rcases ho : outcome len secrets allowed adm ht x ℓ g a with _ | ⟨n, sA, τ'⟩
  · simp [ho] at hdec
  · simp only [ho, Option.map_eq_some_iff] at hdec
    obtain ⟨i, hi, hi'⟩ := hdec
    have hτ' : GoodReplies len x ℓ τ' :=
      goodReplies_of_run len x ℓ allowed secrets adm ht hD g rfl a Requests.empty
        (goodReplies_empty len x ℓ) ho
    have hn : n i = (e, d) := (Prod.mk.inj hi').1
    have hs : sA i = s := (Prod.mk.inj hi').2
    have hdd : (n i).2 < len (n i).1 := by rw [hn]; exact hd
    have hdecP := decP_eq len x ℓ hD g hτ' hi hdd
    refine ⟨⟨(table len x ℓ g)^[j] s, g ((table len x ℓ g)^[j] s)⟩, ?_, hnq, hnp, e, d, s,
      d + j + 1, hrob, by omega, by omega, hval⟩
    refine mem_replay_of_run len x ℓ allowed (finV len x ℓ) secrets adm ht hD g rfl a
      Requests.empty ho ?_
    simp only [finV, hdecP, hn, hs]
    exact mem_verify len x ℓ g _ s j hj ((lookup_eq_none_iff len x ℓ).mpr hnp)

/-- An adversary hit is a bad cell in the log of the replay. -/
theorem advHit_mem_log (hD : Distinct len x ℓ) (g : X → X) (a : Tree X X (Sel E) X t)
    (hA : AdvHit len secrets allowed adm ht x ℓ g a) :
    ∃ q ∈ tableQueryLog (replay len x ℓ allowed (fun _ _ _ => pure ()) a Requests.empty) g,
      ¬ Programmed len x ℓ q.1 ∧ IsLink len x ℓ (g q.1) := by
  obtain ⟨y, hy, hnp, hlink⟩ := hA
  exact ⟨⟨y, g y⟩, mem_replay_of_mem_queries len x ℓ allowed _ secrets adm ht hD g rfl a _ hy
    ((lookup_eq_none_iff len x ℓ).mpr hnp), hnp, hlink⟩

theorem pkOf_eq (hD : Distinct len x ℓ) (g : X → X) :
    pkOf len (table len x ℓ g) x = fun e => chainVal x ℓ e (len e) :=
  funext fun _ => iterate_table len hD g le_rfl

section prob
variable [Fintype X] [SampleableType X]

omit [DecidableEq X] in
/-- A uniform value is a link value with probability at most `E'/|X|`. -/
theorem isLink_le :
    Pr{let u ← $ᵗ X}[IsLink len x ℓ u] ≤ ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X := by
  let f : (Σ e : Fin E, Fin (len e)) → X := fun p => chainVal x ℓ p.1 (p.2 + 1)
  refine le_trans (prEvent_mono _ _ (fun u => ∃ p, f p = u) ?_) ?_
  · rintro u ⟨e, k, hk1, hk, rfl⟩
    refine ⟨⟨e, ⟨k - 1, by omega⟩⟩, ?_⟩
    simp only [f]
    congr 1
    omega
  · refine (prEvent_exists_le_card_mul _ _
      fun p => (SampleableType.prEvent_uniformSample_eq_singleton' (f p)).le).trans (le_of_eq ?_)
    simp [Fintype.card_sigma, div_eq_mul_inv]

/-- Redrawing one cell: the cell is bad with probability at most `L/|X|`. The run does not read
    the cell unless it queries it, and then the decisive component, hence the target values,
    do not depend on the redrawn answer. -/
theorem badV_le (hD : Distinct len x ℓ) (hL : ∀ e, len e ≤ L) (a : Tree X X (Sel E) X t)
    (t' : X) (g : X → X) :
    Pr{let u ← $ᵗ X}[badV len x ℓ allowed secrets adm ht a t' (Function.update g t' u)] ≤
      (L : ℝ≥0∞) / Fintype.card X := by
  by_cases h : ∃ e d s, decRob len x ℓ allowed secrets adm ht g a = some ((e, d), s)
  · obtain ⟨e, d, s, hdec⟩ := h
    refine le_trans
      (prEvent_mono _ _ (fun u => ∃ i : Fin L, chainVal x ℓ e (d + 1 + i.val) = u) ?_)
      (SampleableType.prEvent_uniformSample_exists_eq_le _)
    rintro u ⟨hnq, -, e', d', s', k, hdec', hdk, hkl, hval⟩
    have hrob : decRob len x ℓ allowed secrets adm ht (Function.update g t' u) a =
        decRob len x ℓ allowed secrets adm ht g a := by
      unfold decRob
      rw [outcome_update_eq len x ℓ allowed secrets adm ht hD g t' u a hnq]
    rw [hrob, hdec] at hdec'
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdec'
    simp only [Function.update_self] at hval
    refine ⟨⟨k - d - 1, by have := hL e; omega⟩, ?_⟩
    simp only
    rw [show d + 1 + (k - d - 1) = k by omega]
    exact hval.symm
  · refine le_trans (prEvent_eq_zero_of_forall_not _ _ fun u hu => ?_).le zero_le
    obtain ⟨hnq, -, e', d', s', k, hdec', -⟩ := hu
    have hrob : decRob len x ℓ allowed secrets adm ht (Function.update g t' u) a =
        decRob len x ℓ allowed secrets adm ht g a := by
      unfold decRob
      rw [outcome_update_eq len x ℓ allowed secrets adm ht hD g t' u a hnq]
    exact h ⟨e', d', s', by rw [← hrob]; exact hdec'⟩

end prob

end replay

end Fresh

variable {X : Type} {E t L : ℕ} (len : Fin E → ℕ)
variable [Fintype X] [DecidableEq X] [SampleableType X] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- At most `Q` queries of the adversary, each answered with one of the `E'` link values: the
    probability that some query at a point that is not programmed is answered with a link value
    is at most `Q·E'/|X|`. -/
theorem advHit_le (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
      AdvHit len secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X := by
  unfold idealGame
  simp only [prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  by_cases hD : Distinct len x ℓ
  · simp only [Fresh.pkOf_eq len x ℓ hD]
    rw [prEvent_bind_map_swap]
    refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
    have hbound := prEvent_tableQueryLog_bad_le (R := fun _ : X => X)
      (Fresh.replay len x ℓ allowed (fun _ _ _ => pure ()) a Requests.empty) Q
      (Fresh.replay_budget len x ℓ allowed (fun _ _ _ => pure ()) (B := 0) (fun _ _ _ => trivial) a
        Requests.empty Q (hQ _ a ha))
      (fun y g => ¬ Programmed len x ℓ y ∧ IsLink len x ℓ (g y))
      (((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X)
      (fun t' g => le_trans
        (prEvent_mono _ _ (fun u => IsLink len x ℓ u) fun u hu => by simpa using hu.2)
        (Fresh.isLink_le len x ℓ))
    refine le_trans (prEvent_mono _ _ _ ?_) (hbound.trans (le_of_eq (mul_div_assoc _ _ _).symm))
    rintro g ⟨-, hA⟩
    exact Fresh.advHit_mem_log len x ℓ allowed secrets adm ht hD g a hA
  · refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
    exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

/-- A step of the verification of the decisive opening, at a point that the adversary did not
    query and that is not programmed, lands on the next value of the decisive chain with
    probability at most `(Q+L)·L/|X|`. -/
theorem verHit_le (hL : ∀ e, len e ≤ L) (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
      VerHit len secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + L : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) / Fintype.card X := by
  unfold idealGame
  simp only [prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  by_cases hD : Distinct len x ℓ
  · simp only [Fresh.pkOf_eq len x ℓ hD]
    rw [prEvent_bind_map_swap]
    refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
    have hbound := prEvent_tableQueryLog_bad_le (R := fun _ : X => X)
      (Fresh.replay len x ℓ allowed (Fresh.finV len x ℓ) a Requests.empty) (Q + L)
      (Fresh.replay_budget len x ℓ allowed _ (Fresh.finV_budget len x ℓ hL) a Requests.empty Q
        (hQ _ a ha))
      (Fresh.badV len x ℓ allowed secrets adm ht a) ((L : ℝ≥0∞) / Fintype.card X)
      (fun t' g => Fresh.badV_le len x ℓ allowed secrets adm ht hD hL a t' g)
    refine le_trans (prEvent_mono _ _ _ ?_) (hbound.trans (le_of_eq (mul_div_assoc _ _ _).symm))
    rintro g ⟨-, hV⟩
    exact Fresh.verHit_mem_log len x ℓ allowed secrets adm ht hD g a hV
  · refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
    exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

end Introspection.Malleable.Chain
