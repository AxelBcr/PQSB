import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains: fresh oracle answers that land on a chain.

    In the ideal game with distinct chain values, the adversary's queries at
    points that are not programmed are answered by the uniform table `g`.
    * `advHit_le`: one of its at most `Q` queries is answered with a value that
      some link reads as the next chain value (`Lands`): probability at most
      `Q·W/|Y|`, `W = ∑ e, (len e - 1 + F·min (len e) 1)`. The answers that the
      link `(e, k)` reads as the next chain value are the fibre of `dec e k`
      over it: one answer for an inner link (`hinj`), at most `F` for a last
      link (`hfib`).
    * `verHit_le`: verification of the decisive opening walks it forward at
      most `L` links; a step at a point the adversary did not query lands on
      the next value of the decisive chain: probability at most
      `(Q+L)·(L·F)/|Y|`.

    Proof. Fix the secrets `x` and the links `ℓ` with `Distinct len dec x ℓ`;
    the event is empty otherwise. The commitments are then the chain values
    `chainVal dec x ℓ e (len e)`, whatever `g` is (`pkOf_table`), so the tree
    of the adversary is drawn independently of `g`. Swap the two draws and fix
    a tree `a` with at most `Q` queries.

    `replay` runs `a` as a program that reads `g`: a query at a programmed
    point is answered by its link, any other query reads `g`, and a request is
    answered by the chain value of its selection. With distinct chain values it
    follows the real run, so every point that the adversary queries without its
    being programmed is read by the program with the value `g y`
    (`mem_replay_of_mem_queries`). This is the setting of
    `prEvent_tableQueryLog_bad_le`: each read is charged the probability that a
    fresh uniform answer is a bad value.
    * `advHit_le`: a value is bad if some link reads it as the next chain value
      (`lands_le`, a union bound over the links `(e, k)`, `k < len e`, with the
      fibre sizes above), and the program makes at most `Q` reads.
    * `verHit_le`: after the tree, the program walks the decisive opening
      forward through the same answer rule, at most `L` further reads (`finV`,
      `verify`, `mem_replay_of_run`). A cell is bad if the run does not query
      it, it is not programmed, and some link of the decisive chain, from the
      depth of the decisive selection on, reads it as the next chain value.
      The run reads the table only at the points that it queries, so redrawing
      a cell that it does not query leaves the run, the decisive selection and
      the target values unchanged (`outcome_update_eq`, `badV_le`); each of the
      at most `L` links reads a uniform cell as its target with probability at
      most `F/|Y|` (`hfib`).

    The decisive component is the first one whose opening does not follow from
    the replies. For a selection deeper than its chain, `Follows` reads the
    oracle at the commitment and beyond, which are not programmed points, and
    the program could not compute that without extra reads. A verification hit
    has a decisive component of depth below its chain, and the components
    before it follow. `decP` is the first component of valid depth that does
    not follow, with the chain value in place of the walk of the table. It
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

section prob
variable {B Y : Type} [Fintype Y] [SampleableType Y] [DecidableEq B]

/-- A uniform answer lands in one of finitely many fibres with probability at most the total
    size of the fibres over `|Y|`. -/
theorem prEvent_fibres_le {ι : Type} (s : Finset ι) (c : ι → B) (f : ι → Y → B) (w : ι → ℕ)
    (W : ℕ) (hw : ∀ i ∈ s, (Finset.univ.filter fun u => f i u = c i).card ≤ w i)
    (hW : ∑ i ∈ s, w i ≤ W) :
    Pr{let u ← $ᵗ Y}[∃ i ∈ s, f i u = c i] ≤ (W : ℝ≥0∞) / Fintype.card Y := by
  classical
  refine (SampleableType.prEvent_uniformSample_le_div_iff _).mpr ?_
  calc (Finset.univ.filter fun u => ∃ i ∈ s, f i u = c i).card
      ≤ (s.biUnion fun i => Finset.univ.filter fun u => f i u = c i).card :=
        Finset.card_le_card fun u hu => by simpa using hu
    _ ≤ ∑ i ∈ s, (Finset.univ.filter fun u => f i u = c i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum hw
    _ ≤ W := hW

end prob

/-- The weights of the links of a chain of length `n`: `1` for each inner link, `F` for the
    last one. -/
theorem sum_weights (F n : ℕ) :
    ∑ k ∈ Finset.range n, (if k + 1 < n then 1 else F) = n - 1 + F * min n 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have h : ∀ k ∈ Finset.range m, (if k + 1 < m + 1 then 1 else F) = 1 := fun k hk => by
      simp [Finset.mem_range.mp hk]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl h]
    simp

section replay
variable {B D Y : Type} {E t L : ℕ} [DecidableEq D] (len : Fin E → ℕ)
  (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (x : Fin E → B)
  (ℓ : Fin E → Fin L → Y)

theorem lookup_eq_none_iff {y : D} :
    (pairs len enc dec x ℓ).lookup y = none ↔ ¬ Programmed len enc dec x ℓ y := by
  rw [List.lookup_eq_none_iff]
  constructor
  · rintro h ⟨e, k, hk, hl, rfl⟩
    have := h _ ((mem_pairs len enc dec).mpr ⟨e, k, hl, hk, rfl⟩)
    simp at this
  · intro h p hp
    obtain ⟨e, k, hl, hk, rfl⟩ := (mem_pairs len enc dec).mp hp
    simp only [bne_iff_ne, ne_eq]
    exact fun heq => h ⟨e, k, hk, hl, heq.symm⟩

theorem table_of_lookup_none {g : D → Y} {y : D}
    (h : (pairs len enc dec x ℓ).lookup y = none) : table len enc dec x ℓ g y = g y := by
  simp [table, h]

theorem table_of_lookup_some {g : D → Y} {y : D} {v : Y}
    (h : (pairs len enc dec x ℓ).lookup y = some v) : table len enc dec x ℓ g y = v := by
  simp [table, h]

/-- Answer a read of the table at `y`: a programmed point is answered by its link, any other
    point by an oracle query. -/
def step {α : Type} (y : D) (k : Y → OracleComp (CommitReveal.Spec D Y) α) :
    OracleComp (CommitReveal.Spec D Y) α :=
  match (pairs len enc dec x ℓ).lookup y with
  | some v => k v
  | none => do
    let v ← (CommitReveal.Spec D Y).query y
    k v

/-- Walk `m` links of entry `e` from depth `d` and from the value `b`, through `step`. -/
def verify (e : Fin E) : ℕ → ℕ → B → OracleComp (CommitReveal.Spec D Y) Unit
  | 0, _, _ => pure ()
  | m + 1, d, b => step len enc dec x ℓ (enc e d b) fun v => verify e m (d + 1) (dec e d v)

theorem isTotalQueryBound_step {α : Type} (y : D)
    (k : Y → OracleComp (CommitReveal.Spec D Y) α) (n : ℕ)
    (hk : ∀ v, IsTotalQueryBound (k v) n) :
    IsTotalQueryBound (step len enc dec x ℓ y k) (n + 1) := by
  unfold step
  split
  · exact (hk _).mono (Nat.le_succ n)
  · simp only [isTotalQueryBound_query_bind_iff]
    exact ⟨Nat.succ_pos n, fun v => by simpa using hk v⟩

theorem isTotalQueryBound_verify (e : Fin E) :
    ∀ (m d : ℕ) (b : B), IsTotalQueryBound (verify len enc dec x ℓ e m d b) m
  | 0, _, _ => trivial
  | m + 1, d, _ =>
    isTotalQueryBound_step len enc dec x ℓ _ _ m fun _ => isTotalQueryBound_verify e m (d + 1) _

/-- The point of the link `j` of the walk of `verify m d b` is queried by it if it is not
    programmed. -/
theorem mem_verify (g : D → Y) (e : Fin E) : ∀ (m d : ℕ) (b : B) (j : ℕ), j < m →
    (pairs len enc dec x ℓ).lookup
      (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j b)) = none →
    (⟨enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j b),
      g (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j b))⟩ : (_ : D) × Y) ∈
      tableQueryLog (verify len enc dec x ℓ e m d b) g
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, d, b, j, hj, hl => by
    rcases h' : (pairs len enc dec x ℓ).lookup (enc e d b) with _ | v
    · have hT := table_of_lookup_none len enc dec x ℓ (g := g) h'
      simp only [verify, step, h', tableQueryLog_query_bind]
      cases j with
      | zero => simp
      | succ j =>
        refine List.mem_cons_of_mem _ ?_
        rw [walk_succ', hT, show d + (j + 1) = d + 1 + j by omega] at hl ⊢
        exact mem_verify g e m (d + 1) _ j (by omega) hl
    · have hT := table_of_lookup_some len enc dec x ℓ (g := g) h'
      simp only [verify, step, h']
      cases j with
      | zero => simp only [Nat.add_zero, walk_zero] at hl; rw [h'] at hl; cases hl
      | succ j =>
        rw [walk_succ', hT, show d + (j + 1) = d + 1 + j by omega] at hl ⊢
        exact mem_verify g e m (d + 1) _ j (by omega) hl

variable (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (fin : (Fin t → Sel E) → (Fin t → B) → Requests (Sel E) B t →
    OracleComp (CommitReveal.Spec D Y) Unit)

/-- The adversary's tree as a program that reads the table: a query at a programmed point is
    answered by its link, any other query by an oracle query, and a request by the chain
    value; at the leaf the program continues with `fin`. -/
def replay : Tree D Y (Sel E) B t → Requests (Sel E) B t →
    OracleComp (CommitReveal.Spec D Y) Unit
  | .done n s, τ => fin n s τ
  | .query y next, τ => step len enc dec x ℓ y fun v => replay (next v) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      replay (next (chainVal dec x ℓ n.1 (min n.2 (len n.1))))
        (Function.update τ i (some (n, chainVal dec x ℓ n.1 (min n.2 (len n.1)))))
    else pure ()

theorem replay_budget {c : ℕ} (hfin : ∀ n s τ, IsTotalQueryBound (fin n s τ) c)
    (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) (q : ℕ) (hq : a.Within q) :
    IsTotalQueryBound (replay len enc dec x ℓ allowed fin a τ) (q + c) := by
  induction a generalizing τ q with
  | done n s => rw [replay]; exact (hfin n s τ).mono (Nat.le_add_left _ _)
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      rw [replay]
      exact (isTotalQueryBound_step len enc dec x ℓ y _ (q + c)
        fun v => ih v τ q (hq v)).mono (by omega)
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [replay]
      split
      · exact ih _ _ _ (hq _)
      · trivial

/-- Every reply in `τ` is the chain value of its selection. -/
def GoodReplies (τ : Requests (Sel E) B t) : Prop :=
  ∀ i nn r, τ i = some (nn, r) → r = chainVal dec x ℓ nn.1 (min nn.2 (len nn.1))

theorem goodReplies_empty : GoodReplies len dec x ℓ (Requests.empty : Requests (Sel E) B t) := by
  intro i nn r h
  simp [Requests.empty] at h

/-- The opening of `n` follows from the replies in `τ`, with the chain value of `n` in place of
    the walk of the table. -/
def FollowsC (τ : Requests (Sel E) B t) (n : Sel E) (y : B) : Prop :=
  ∃ i d' r, τ i = some ((n.1, d'), r) ∧ d' ≤ n.2 ∧ chainVal dec x ℓ n.1 n.2 = y

open Classical in
/-- The first component of valid depth whose opening does not follow from the replies. -/
noncomputable def decP (n : Fin t → Sel E) (s : Fin t → B) (τ : Requests (Sel E) B t) :
    Option (Fin t) :=
  (List.finRange t).find? fun i =>
    decide ((n i).2 < len (n i).1) && !decide (FollowsC dec x ℓ τ (n i) (s i))

/-- The program that follows the replay by verifying the decisive opening. -/
noncomputable def finV (n : Fin t → Sel E) (s : Fin t → B) (τ : Requests (Sel E) B t) :
    OracleComp (CommitReveal.Spec D Y) Unit :=
  match decP len dec x ℓ n s τ with
  | some i => verify len enc dec x ℓ (n i).1 (len (n i).1 - (n i).2) (n i).2 (s i)
  | none => pure ()

theorem finV_budget (hL : ∀ e, len e ≤ L) (n : Fin t → Sel E) (s : Fin t → B)
    (τ : Requests (Sel E) B t) : IsTotalQueryBound (finV len enc dec x ℓ n s τ) L := by
  unfold finV
  split
  · exact (isTotalQueryBound_verify len enc dec x ℓ _ _ _ _).mono
      ((Nat.sub_le _ _).trans (hL _))
  · trivial

variable [DecidableEq B] (secrets : ProbComp (Fin E → B)) (adm : (Fin t → Sel E) → Bool)
  (ht : 0 < t)

/-- The robust decisive selection and opening: those of the first component of valid depth
    of the output that does not follow from the replies. -/
noncomputable def decRob (g : D → Y) (a : Tree D Y (Sel E) B t) : Option (Sel E × B) :=
  match outcome len enc dec secrets allowed adm ht x ℓ g a with
  | some (n, s, τ) => (decP len dec x ℓ n s τ).map fun i => (n i, s i)
  | none => none

/-- The cell `y` is bad: it is not queried by the run, not programmed, and its answer is read
    through a later link of the decisive chain as the next chain value. -/
abbrev badV (a : Tree D Y (Sel E) B t) (y : D) (g : D → Y) : Prop :=
  y ∉ advQueries len enc dec secrets allowed adm ht x ℓ g a ∧ ¬ Programmed len enc dec x ℓ y ∧
    ∃ e d s k, decRob len enc dec x ℓ allowed secrets adm ht g a = some ((e, d), s) ∧
      d ≤ k ∧ k < len e ∧ dec e k (g y) = chainVal dec x ℓ e (k + 1)

section hyp
variable (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
  (hD : Distinct len dec x ℓ) (hL : ∀ e, len e ≤ L)
include henc hD hL

/-- With distinct chain values the signature component is a chain value, whatever the table. -/
theorem sign_eq (g : D → Y) {k : (Fin E → B) × (Fin E → B)} (hk : k.1 = x) (i : Fin t)
    (n : Sel E) :
    (scheme len enc dec secrets allowed adm ht).sign (table len enc dec x ℓ g) k i n =
      chainVal dec x ℓ n.1 (min n.2 (len n.1)) := by
  show walk enc dec (table len enc dec x ℓ g) n.1 0 (min n.2 (len n.1)) (k.1 n.1) = _
  rw [hk]
  have h := walk_table len dec henc hD.low hL g (e := n.1) (d := 0) (j := min n.2 (len n.1))
    (by rw [Nat.zero_add]; exact min_le_right _ _)
  rw [Nat.zero_add] at h
  exact h

/-- A query of the run at a point that is not programmed is a query of the replay. -/
theorem mem_replay_of_mem_queries (g : D → Y) {k : (Fin E → B) × (Fin E → B)} (hk : k.1 = x)
    (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) {y : D}
    (hy : y ∈ queries (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g) k a τ)
    (hl : (pairs len enc dec x ℓ).lookup y = none) :
    ⟨y, g y⟩ ∈ tableQueryLog (replay len enc dec x ℓ allowed fin a τ) g := by
  induction a generalizing τ with
  | done n s => simp [queries] at hy
  | query y' next ih =>
    simp only [queries, List.mem_cons] at hy
    rcases h' : (pairs len enc dec x ℓ).lookup y' with _ | v
    · have hT := table_of_lookup_none len enc dec x ℓ (g := g) h'
      simp only [replay, step, h', tableQueryLog_query_bind]
      rcases hy with rfl | hy
      · exact List.mem_cons_self
      · rw [hT] at hy
        exact List.mem_cons_of_mem _ (ih (g y') τ hy)
    · have hT := table_of_lookup_some len enc dec x ℓ (g := g) h'
      simp only [replay, step, h']
      rcases hy with rfl | hy
      · rw [h'] at hl; cases hl
      · rw [hT] at hy
        exact ih v τ hy
  | request i n next ih =>
    simp only [queries, replay] at hy ⊢
    by_cases hc : ((τ i).isNone && (scheme len enc dec secrets allowed adm ht).allowed τ.asked i n)
        = true
    · have hc' : ((τ i).isNone && allowed τ.asked i n) = true := hc
      simp only [hc, hc', ↓reduceIte] at hy ⊢
      rw [sign_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g hk] at hy
      exact ih _ _ hy
    · simp only [hc] at hy
      simp at hy

/-- What the replay does after the tree is logged by the replay. -/
theorem mem_replay_of_run (g : D → Y) {k : (Fin E → B) × (Fin E → B)} (hk : k.1 = x)
    (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t)
    {n : Fin t → Sel E} {s : Fin t → B} {τ' : Requests (Sel E) B t}
    (hrun : run (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g) k a τ =
      some (n, s, τ'))
    {q} (hq : q ∈ tableQueryLog (fin n s τ') g) :
    q ∈ tableQueryLog (replay len enc dec x ℓ allowed fin a τ) g := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    simpa [replay] using hq
  | query y next ih =>
    rcases h' : (pairs len enc dec x ℓ).lookup y with _ | v
    · have hT := table_of_lookup_none len enc dec x ℓ (g := g) h'
      simp only [run, hT] at hrun
      simp only [replay, step, h', tableQueryLog_query_bind]
      exact List.mem_cons_of_mem _ (ih (g y) τ hrun)
    · have hT := table_of_lookup_some len enc dec x ℓ (g := g) h'
      simp only [run, hT] at hrun
      simp only [replay, step, h']
      exact ih v τ hrun
  | request i n' next ih =>
    simp only [run, replay] at hrun ⊢
    by_cases hc : ((τ i).isNone && (scheme len enc dec secrets allowed adm ht).allowed τ.asked i n')
        = true
    · have hc' : ((τ i).isNone && allowed τ.asked i n') = true := hc
      simp only [hc, hc', ↓reduceIte] at hrun ⊢
      rw [sign_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g hk] at hrun
      exact ih _ _ hrun
    · simp only [hc] at hrun
      cases hrun

/-- The replies of a run are chain values. -/
theorem goodReplies_of_run (g : D → Y) {k : (Fin E → B) × (Fin E → B)} (hk : k.1 = x)
    (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t)
    (hτ : GoodReplies len dec x ℓ τ) {n : Fin t → Sel E} {s : Fin t → B}
    {τ' : Requests (Sel E) B t}
    (hrun : run (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g) k a τ =
      some (n, s, τ')) :
    GoodReplies len dec x ℓ τ' := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨_, _, rfl⟩ := hrun
    exact hτ
  | query y next ih => exact ih _ _ hτ hrun
  | request i n' next ih =>
    simp only [run] at hrun
    by_cases hc : ((τ i).isNone && (scheme len enc dec secrets allowed adm ht).allowed τ.asked i n')
        = true
    · simp only [hc, ↓reduceIte] at hrun
      rw [sign_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g hk] at hrun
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

omit [DecidableEq B] in
/-- Below the commitment the table does not matter in `Follows`: it is the chain value. -/
theorem follows_iff (g : D → Y) {τ : Requests (Sel E) B t} (hτ : GoodReplies len dec x ℓ τ)
    {n : Sel E} (hn : n.2 < len n.1) {y : B} :
    Follows enc dec (table len enc dec x ℓ g) τ n y ↔ FollowsC dec x ℓ τ n y := by
  unfold Follows FollowsC
  refine exists_congr fun i => exists_congr fun d' => exists_congr fun r =>
    and_congr_right fun hi => and_congr_right fun hd => ?_
  have hr : r = chainVal dec x ℓ n.1 (min d' (len n.1)) := hτ i _ r hi
  rw [Nat.min_eq_left (by omega)] at hr
  have key : walk enc dec (table len enc dec x ℓ g) n.1 d' (n.2 - d') r =
      chainVal dec x ℓ n.1 n.2 := by
    rw [hr, walk_table len dec henc hD.low hL g (by omega : d' + (n.2 - d') ≤ len n.1),
      Nat.add_sub_of_le hd]
  rw [key]

omit [DecidableEq B] in
/-- If the decisive component of the run has valid depth, `decP` finds it. -/
theorem decP_eq (g : D → Y) {τ : Requests (Sel E) B t} (hτ : GoodReplies len dec x ℓ τ)
    {n : Fin t → Sel E} {s : Fin t → B} {i : Fin t}
    (hi : decisive enc dec (table len enc dec x ℓ g) n s τ = some i) (hd : (n i).2 < len (n i).1) :
    decP len dec x ℓ n s τ = some i := by
  classical
  unfold decisive at hi
  unfold decP
  rw [List.find?_eq_some_iff_append] at hi ⊢
  obtain ⟨hpi, as, bs, hl, has⟩ := hi
  refine ⟨?_, as, bs, hl, fun a ha => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpi
    exact ⟨hd, fun hF => hpi ((follows_iff len enc dec x ℓ henc hD hL g hτ hd).mpr hF)⟩
  · have hF := has a ha
    simp only [Bool.not_not, decide_eq_true_eq] at hF
    by_cases hv : (n a).2 < len (n a).1
    · have := (follows_iff len enc dec x ℓ henc hD hL g hτ hv).mp hF
      simp [hv, this]
    · simp [hv]

/-- Redrawing a cell that the run does not query does not change the run. -/
theorem outcome_update_eq (g : D → Y) (t' : D) (u : Y) (a : Tree D Y (Sel E) B t)
    (h : t' ∉ advQueries len enc dec secrets allowed adm ht x ℓ (Function.update g t' u) a) :
    outcome len enc dec secrets allowed adm ht x ℓ (Function.update g t' u) a =
      outcome len enc dec secrets allowed adm ht x ℓ g a := by
  have hall : ∀ y ∈ advQueries len enc dec secrets allowed adm ht x ℓ (Function.update g t' u) a,
      table len enc dec x ℓ g y = table len enc dec x ℓ (Function.update g t' u) y := by
    intro y hy
    have hne : y ≠ t' := fun h' => h (h' ▸ hy)
    simp [table, Function.update_of_ne hne]
  exact (run_queries_congr (scheme len enc dec secrets allowed adm ht)
    (table len enc dec x ℓ g) (table len enc dec x ℓ (Function.update g t' u))
    (x, pkOf len enc dec (table len enc dec x ℓ g) x)
    (x, pkOf len enc dec (table len enc dec x ℓ (Function.update g t' u)) x)
    (fun i n => by
      rw [sign_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g rfl,
        sign_eq len enc dec x ℓ allowed secrets adm ht henc hD hL _ rfl])
    a Requests.empty hall).1.symm

/-- The robust decisive component is the decisive one when that has valid depth. -/
theorem decRob_of_decSel (g : D → Y) (a : Tree D Y (Sel E) B t) {e : Fin E} {d : ℕ} {s : B}
    (hdec : decSel len enc dec secrets allowed adm ht x ℓ g a = some ((e, d), s))
    (hd : d < len e) :
    decRob len enc dec x ℓ allowed secrets adm ht g a = some ((e, d), s) := by
  unfold decSel at hdec
  unfold decRob
  rcases ho : outcome len enc dec secrets allowed adm ht x ℓ g a with _ | ⟨n, sA, τ'⟩
  · simp [ho] at hdec
  · simp only [ho, Option.map_eq_some_iff] at hdec ⊢
    obtain ⟨i, hi, hi'⟩ := hdec
    have hτ' : GoodReplies len dec x ℓ τ' :=
      goodReplies_of_run len enc dec x ℓ allowed secrets adm ht henc hD hL g rfl a
        Requests.empty (goodReplies_empty len dec x ℓ) ho
    have hn : n i = (e, d) := (Prod.mk.inj hi').1
    have hdd : (n i).2 < len (n i).1 := by rw [hn]; exact hd
    exact ⟨i, decP_eq len enc dec x ℓ henc hD hL g hτ' hi hdd, hi'⟩

/-- A verification hit is a bad cell in the log of the replay followed by the verification. -/
theorem verHit_mem_log (g : D → Y) (a : Tree D Y (Sel E) B t)
    (hV : VerHit len enc dec secrets allowed adm ht x ℓ g a) :
    ∃ q ∈ tableQueryLog (replay len enc dec x ℓ allowed (finV len enc dec x ℓ) a Requests.empty) g,
      badV len enc dec x ℓ allowed secrets adm ht a q.1 g := by
  obtain ⟨e, d, s, j, hdec, hj, hnq, hnp, hval⟩ := hV
  have hd : d < len e := by omega
  have hrob := decRob_of_decSel len enc dec x ℓ allowed secrets adm ht henc hD hL g a hdec hd
  unfold decSel at hdec
  rcases ho : outcome len enc dec secrets allowed adm ht x ℓ g a with _ | ⟨n, sA, τ'⟩
  · simp [ho] at hdec
  · simp only [ho, Option.map_eq_some_iff] at hdec
    obtain ⟨i, hi, hi'⟩ := hdec
    have hτ' : GoodReplies len dec x ℓ τ' :=
      goodReplies_of_run len enc dec x ℓ allowed secrets adm ht henc hD hL g rfl a
        Requests.empty (goodReplies_empty len dec x ℓ) ho
    have hn : n i = (e, d) := (Prod.mk.inj hi').1
    have hs : sA i = s := (Prod.mk.inj hi').2
    have hdd : (n i).2 < len (n i).1 := by rw [hn]; exact hd
    have hdecP := decP_eq len enc dec x ℓ henc hD hL g hτ' hi hdd
    refine ⟨⟨enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j s),
      g (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j s))⟩, ?_, hnq, hnp,
      e, d, s, d + j, hrob, by omega, by omega, hval⟩
    refine mem_replay_of_run len enc dec x ℓ allowed (finV len enc dec x ℓ) secrets adm ht
      henc hD hL g rfl a Requests.empty ho ?_
    simp only [finV, hdecP, hn, hs]
    exact mem_verify len enc dec x ℓ g e _ d s j hj ((lookup_eq_none_iff len enc dec x ℓ).mpr hnp)

/-- An adversary hit is a bad cell in the log of the replay. -/
theorem advHit_mem_log (g : D → Y) (a : Tree D Y (Sel E) B t)
    (hA : AdvHit len enc dec secrets allowed adm ht x ℓ g a) :
    ∃ q ∈ tableQueryLog (replay len enc dec x ℓ allowed (fun _ _ _ => pure ()) a
      Requests.empty) g, ¬ Programmed len enc dec x ℓ q.1 ∧ Lands len dec x ℓ (g q.1) := by
  obtain ⟨y, hy, hnp, hlink⟩ := hA
  exact ⟨⟨y, g y⟩, mem_replay_of_mem_queries len enc dec x ℓ allowed _ secrets adm ht henc hD hL g
    rfl a _ hy ((lookup_eq_none_iff len enc dec x ℓ).mpr hnp), hnp, hlink⟩

/-- Redrawing one cell: the cell is bad with probability at most `L·F/|Y|`. The run does not
    read the cell unless it queries it, and then the decisive component, hence the target
    values, do not depend on the redrawn answer; each of the at most `L` later links of the
    decisive chain reads the cell as its next value with probability at most `F/|Y|`. -/
theorem badV_le [Fintype Y] [SampleableType Y] (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (a : Tree D Y (Sel E) B t) (t' : D) (g : D → Y) :
    Pr{let u ← $ᵗ Y}[badV len enc dec x ℓ allowed secrets adm ht a t'
      (Function.update g t' u)] ≤ ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  by_cases h : ∃ e d s, decRob len enc dec x ℓ allowed secrets adm ht g a = some ((e, d), s)
  · obtain ⟨e, d, s, hdec⟩ := h
    refine le_trans
      (prEvent_mono _ _
        (fun u => ∃ k ∈ Finset.range (len e), dec e k u = chainVal dec x ℓ e (k + 1)) ?_)
      (prEvent_fibres_le (Finset.range (len e)) (fun k => chainVal dec x ℓ e (k + 1))
        (fun k => dec e k) (fun _ => F) (L * F) ?_ ?_)
    · rintro u ⟨hnq, -, e', d', s', k, hdec', hdk, hkl, hval⟩
      have hrob : decRob len enc dec x ℓ allowed secrets adm ht (Function.update g t' u) a =
          decRob len enc dec x ℓ allowed secrets adm ht g a := by
        unfold decRob
        rw [outcome_update_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g t' u a hnq]
      rw [hrob, hdec] at hdec'
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdec'
      simp only [Function.update_self] at hval
      exact ⟨k, Finset.mem_range.mpr hkl, hval⟩
    · intro k hk
      exact hfib e k _ (Finset.mem_range.mp hk)
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right F (hL e)
  · refine le_trans (prEvent_eq_zero_of_forall_not _ _ fun u hu => ?_).le zero_le
    obtain ⟨hnq, -, e', d', s', k, hdec', -⟩ := hu
    have hrob : decRob len enc dec x ℓ allowed secrets adm ht (Function.update g t' u) a =
        decRob len enc dec x ℓ allowed secrets adm ht g a := by
      unfold decRob
      rw [outcome_update_eq len enc dec x ℓ allowed secrets adm ht henc hD hL g t' u a hnq]
    exact h ⟨e', d', s', by rw [← hrob]; exact hdec'⟩

end hyp

/-- A uniform answer is read by some link as the next chain value with probability at most
    `W/|Y|`, `W = ∑ e, (len e - 1 + F·min (len e) 1)`: the answers that link `(e, k)` reads
    as the next chain value are the fibre of `dec e k` over it, of size at most `1` for an
    inner link (`hinj`) and at most `F` for the last one (`hfib`). -/
theorem lands_le [Fintype Y] [SampleableType Y] (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F) :
    Pr{let u ← $ᵗ Y}[Lands len dec x ℓ u] ≤
      ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  refine le_trans
    (prEvent_mono _ _ (fun u => ∃ i ∈ (Finset.univ : Finset (Fin E)).sigma
      (fun e => Finset.range (len e)), dec i.1 i.2 u = chainVal dec x ℓ i.1 (i.2 + 1)) ?_)
    (prEvent_fibres_le _ (fun i : Σ _ : Fin E, ℕ => chainVal dec x ℓ i.1 (i.2 + 1))
      (fun i : Σ _ : Fin E, ℕ => dec i.1 i.2)
      (fun i : Σ _ : Fin E, ℕ => if i.2 + 1 < len i.1 then 1 else F)
      (∑ e, (len e - 1 + F * min (len e) 1)) ?_ ?_)
  · rintro u ⟨e, k, hk, h⟩
    exact ⟨⟨e, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hk⟩, h⟩
  · rintro ⟨e, k⟩ hi
    have hk : k < len e := Finset.mem_range.mp (Finset.mem_sigma.mp hi).2
    show (Finset.univ.filter fun u => dec e k u = chainVal dec x ℓ e (k + 1)).card ≤
      if k + 1 < len e then 1 else F
    split_ifs with h1
    · exact Finset.card_le_one.mpr fun a ha b hb => hinj e k h1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    · exact hfib e k _ hk
  · rw [Finset.sum_sigma]
    exact (Finset.sum_congr rfl fun e _ => sum_weights F (len e)).le

end replay

end Fresh

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

variable [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- At most `Q` queries of the adversary; a fresh answer is read as the next value of
    some chain with probability at most `W/|Y|`, `W = ∑ e, (len e - 1 + F·min (len e) 1)`
    (`1` for each inner link, `F` for each last link). -/
theorem advHit_le (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      AdvHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  unfold idealGame
  simp only [prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  by_cases hD : Distinct len dec x ℓ
  · simp only [pkOf_table len dec henc hD.low hL]
    rw [prEvent_bind_map_swap]
    refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
    have hbound := prEvent_tableQueryLog_bad_le (R := fun _ : D => Y)
      (Fresh.replay len enc dec x ℓ allowed (fun _ _ _ => pure ()) a Requests.empty) Q
      (Fresh.replay_budget len enc dec x ℓ allowed (fun _ _ _ => pure ()) (c := 0)
        (fun _ _ _ => trivial) a Requests.empty Q (hQ _ a ha))
      (fun y g => ¬ Programmed len enc dec x ℓ y ∧ Lands len dec x ℓ (g y))
      (((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y)
      (fun t' g => le_trans
        (prEvent_mono _ _ (fun u => Lands len dec x ℓ u) fun u hu => by simpa using hu.2)
        (Fresh.lands_le len dec x ℓ F hinj hfib))
    refine le_trans (prEvent_mono _ _ _ ?_) (hbound.trans (le_of_eq (mul_div_assoc _ _ _).symm))
    rintro g ⟨-, hA⟩
    exact Fresh.advHit_mem_log len enc dec x ℓ allowed secrets adm ht henc hD hL g a hA
  · refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
    exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

/-- A step of the verification of the decisive opening, at a point that the adversary
    did not query and that is not programmed, is read as the next value of the decisive
    chain with probability at most `(Q+L)·L·F/|Y|`. -/
theorem verHit_le (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      VerHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  unfold idealGame
  simp only [prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  by_cases hD : Distinct len dec x ℓ
  · simp only [pkOf_table len dec henc hD.low hL]
    rw [prEvent_bind_map_swap]
    refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
    have hbound := prEvent_tableQueryLog_bad_le (R := fun _ : D => Y)
      (Fresh.replay len enc dec x ℓ allowed (Fresh.finV len enc dec x ℓ) a Requests.empty) (Q + L)
      (Fresh.replay_budget len enc dec x ℓ allowed _ (Fresh.finV_budget len enc dec x ℓ hL) a
        Requests.empty Q (hQ _ a ha))
      (Fresh.badV len enc dec x ℓ allowed secrets adm ht a)
      (((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y)
      (fun t' g => Fresh.badV_le len enc dec x ℓ allowed secrets adm ht henc hD hL F hfib a t' g)
    refine le_trans (prEvent_mono _ _ _ ?_) (hbound.trans (le_of_eq (mul_div_assoc _ _ _).symm))
    rintro g ⟨-, hV⟩
    exact Fresh.verHit_mem_log len enc dec x ℓ allowed secrets adm ht henc hD hL g a hV
  · refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
    exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

end Introspection.Malleable.Chain
