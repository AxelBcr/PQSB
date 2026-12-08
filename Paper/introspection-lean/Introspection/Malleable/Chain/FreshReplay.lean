import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains, fresh answers, step 1: the replay of the adversary's tree
    as a program that reads the table, the replies that are chain values and the robust decisive
    selection (`replay`, `GoodReplies`, `decRob`, `badV`). Used by `Fresh.lean`. -/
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

end replay
end Fresh
end Introspection.Malleable.Chain
