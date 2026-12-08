import Introspection.Malleable.Chain.FreshReplay

/-! Proposition 1 for hash chains, fresh answers, step 2: a cell is bad with small
    probability (`badV_le`) and a fresh answer lands on a chain with small probability
    (`lands_le`). Used by `Fresh.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fresh

section replay
variable {B D Y : Type} {E t L : ℕ} [DecidableEq D] (len : Fin E → ℕ)
  (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (x : Fin E → B)
  (ℓ : Fin E → Fin L → Y)

variable (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (fin : (Fin t → Sel E) → (Fin t → B) → Requests (Sel E) B t →
    OracleComp (CommitReveal.Spec D Y) Unit)

variable [DecidableEq B] (secrets : ProbComp (Fin E → B)) (adm : (Fin t → Sel E) → Bool)
  (ht : 0 < t)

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
end Introspection.Malleable.Chain
