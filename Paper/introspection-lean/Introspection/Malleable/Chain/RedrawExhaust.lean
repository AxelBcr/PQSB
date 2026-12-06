import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: an entry with all its candidates refused.

    * `exhausted_le`: in the ideal game of all candidates, whatever the
      adversary's input, some entry has all its `T + 1` candidates refused, for the
      commitments `topsB`, with probability at most `∑ i, ρ_i ^ (T + 1)`,
      `ρ_i = (|Dset| + i)·F/M`.

    Proof. The event reads only the links: bound it by its probability over `ℓ`
    alone (the candidates `x` are not read, by `hlen`, and the table and the tree
    are drawn after). Union bound over the entries `i`. With `hlen` and `hL`,
    `topsB_eq` makes `topsB len dec x ℓ i j` the value `dec i (len i - 1)` of the
    last cell of the row `ℓ (idx i j)`. `sel Dset com i'` reads only the rows of the entries
    `≤ i'` (strong induction on `i'` through the equation lemma of `sel`), so the set
    `S_i = Dset ∪ {com i' (sel Dset com i') | i' < i}`, of at most `|Dset| + i`
    values, reads only the rows of the entries `< i`. Entry `i` is exhausted when
    each of its `T + 1` commitments lies in `S_i`. Redraw the rows
    `ℓ (idx i j)`, `j : Fin (T + 1)`, one at a time as fresh uniform values
    (`Program.resample_fin`, `idx` is injective): each lands in `S_i` with
    probability at most `|S_i|·F/M ≤ ρ_i` (`Fresh.prEvent_fibres_le`, `hfib` at the
    last link), independently, so the entry is exhausted with probability at most
    `ρ_i ^ (T + 1)`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)

/-- A bound by a constant multiple of another continuation survives a common draw. -/
private theorem prEvent_bind_le_mul {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (C : ℝ≥0∞) (h : ∀ a, prEvent (f a) ≤ C * prEvent (g a)) :
    prEvent (mx >>= f) ≤ C * prEvent (mx >>= g) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← MeasureTheory.lintegral_const_mul C Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono h

/-- The rows `k ∈ K` of a uniform table `w` each land in a set `A k w` read from the rows
    outside `K`, with probability at most `c k` each; the continuation `f` reads only the rows
    outside `K`. All the rows of `K` land in their sets and `f` holds with probability at most
    `∏ k ∈ K, c k` times that of `f`: redraw the rows of `K` one at a time. -/
private theorem prEvent_rows_le {V : Type} [SampleableType V] {n : ℕ} (c : Fin n → ℝ≥0∞)
    (A : Fin n → (Fin n → V) → V → Prop) (K : Finset (Fin n))
    (hc : ∀ k ∈ K, ∀ w, Pr{let u ← $ᵗ V}[A k w u] ≤ c k)
    (hA : ∀ k ∈ K, ∀ w w', (∀ k' ∉ K, w k' = w' k') → ∀ u, (A k w u ↔ A k w' u))
    (f : (Fin n → V) → ProbComp Prop)
    (hf : ∀ w w', (∀ k' ∉ K, w k' = w' k') → f w = f w') :
    prEvent ($ᵗ (Fin n → V) >>= fun w => (fun p => (∀ k ∈ K, A k w (w k)) ∧ p) <$> f w) ≤
      (∏ k ∈ K, c k) * prEvent ($ᵗ (Fin n → V) >>= f) := by
  classical
  induction K using Finset.induction_on generalizing f with
  | empty => simp
  | insert k K hk ih =>
    have hoff : ∀ (w : Fin n → V) (u : V), ∀ k' ∉ insert k K, Function.update w k u k' = w k' :=
      fun w u k' hk' =>
        Function.update_of_ne (fun h => hk' (by rw [h]; exact Finset.mem_insert_self k K)) u w
    have hsub : ∀ w w' : Fin n → V, (∀ k' ∉ K, w k' = w' k') → ∀ k' ∉ insert k K, w k' = w' k' :=
      fun w w' h k' hk' => h k' fun h' => hk' (Finset.mem_insert_of_mem h')
    have hstep : ∀ u w, (fun p => (∀ k' ∈ insert k K, A k' (Function.update w k u)
        (Function.update w k u k')) ∧ p) <$> f (Function.update w k u) =
        f w >>= fun p => pure (A k w u ∧ ((∀ k' ∈ K, A k' w (w k')) ∧ p)) := by
      intro u w
      have h2 : (∀ k' ∈ K, A k' (Function.update w k u) (Function.update w k u k')) ↔
          ∀ k' ∈ K, A k' w (w k') := forall₂_congr fun k' hk' => by
        rw [Function.update_of_ne (by rintro rfl; exact hk hk')]
        exact hA k' (Finset.mem_insert_of_mem hk') _ _ (hoff w u) _
      rw [hf _ _ (hoff w u), map_eq_bind_pure_comp]
      congr 1
      funext p
      simp only [Function.comp_apply]
      rw [Finset.forall_mem_insert, Function.update_self, h2,
        hA k (Finset.mem_insert_self k K) _ _ (hoff w u), and_assoc]
    rw [Program.resample_fin k]
    simp only [hstep]
    rw [prEvent_bind_bind_swap]
    calc _ ≤ c k * prEvent ($ᵗ (Fin n → V) >>= fun w =>
          (fun p => (∀ k' ∈ K, A k' w (w k')) ∧ p) <$> f w) := by
          refine prEvent_bind_le_mul _ _ _ _ fun w => ?_
          rw [prEvent_bind_bind_swap, map_eq_bind_pure_comp]
          refine prEvent_bind_le_mul _ _ _ _ fun p => ?_
          by_cases h : (∀ k' ∈ K, A k' w (w k')) ∧ p
          · simp only [Function.comp_apply]
            rw [eq_true h]
            simpa [Function.comp_def] using hc k (Finset.mem_insert_self k K) w
          · simp [h]
      _ ≤ c k * ((∏ k ∈ K, c k) * prEvent ($ᵗ (Fin n → V) >>= f)) := by
          gcongr
          exact ih (fun k' hk' => hc k' (Finset.mem_insert_of_mem hk'))
            (fun k' hk' w w' h => hA k' (Finset.mem_insert_of_mem hk') w w' (hsub w w' h)) f
            fun w w' h => hf w w' (hsub w w' h)
      _ = _ := by rw [Finset.prod_insert hk, mul_assoc]

/-- A row read at its last link `len e - 1` lands in a set of at most `N` values with
    probability at most `N·F/M`. -/
private theorem prEvent_last_le (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (e : Fin E) (hm : len e - 1 < L) (S : Finset B) (N : ℕ) (hS : S.card ≤ N) :
    Pr{let v ← $ᵗ (Fin L → Y)}[dec e (len e - 1) (v ⟨len e - 1, hm⟩) ∈ S] ≤
      (N : ℝ≥0∞) * F / Fintype.card Y := by
  have h1 : Pr{let v ← $ᵗ (Fin L → Y)}[dec e (len e - 1) (v ⟨len e - 1, hm⟩) ∈ S] =
      Pr{let u ← $ᵗ Y}[∃ b ∈ S, dec e (len e - 1) u = b] := by
    rw [map_eq_bind_pure_comp, Program.resample_fin ⟨len e - 1, hm⟩]
    simp only [Function.comp_apply, Function.update_self, exists_eq_right']
    rw [← bind_pure_comp]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun u => OracleComp.prEvent_bind_const _ _
  rw [h1]
  refine (Fresh.prEvent_fibres_le S id (fun _ => dec e (len e - 1)) (fun _ => F) (S.card * F)
    (fun b _ => hfib e _ b (by have := hlen e; omega)) (by simp)).trans ?_
  push_cast
  gcongr

/-- The selection for entry `i` reads only the commitments of the entries `≤ i`. -/
private theorem sel_congr {com com' : Fin E → Fin (T + 1) → B} (i : Fin E)
    (h : ∀ i' ≤ i, com i' = com' i') : sel Dset com i = sel Dset com' i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hp : ((List.finRange E).filterMap fun i' =>
        if _h : i' < i then some (com i' (sel Dset com i')) else none) =
        (List.finRange E).filterMap fun i' =>
          if _h : i' < i then some (com' i' (sel Dset com' i')) else none := by
      congr 1
      funext i'
      split_ifs with hi
      · rw [ih i' hi fun i'' hi'' => h i'' (hi''.trans hi.le), h i' hi.le]
      · rfl
    rw [sel, sel]
    simp only [hp, h i le_rfl]

/-- Some entry has all its `T + 1` candidates refused with probability at most
    `∑ i, ρ_i ^ (T + 1)`. -/
theorem exhausted_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Fin E → B) :
    Pr{let w ← bigGame aux f adv inp}[Exhausted Dset (topsB len dec w.1 w.2.1)] ≤
      ∑ i : Fin E, rho Y Dset F i ^ (T + 1) := by
  classical
  have hm : ∀ e, len e - 1 < L := fun e => by have := hL e; have := hlen e; omega
  have htop : ∀ (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) i j,
      topsB len dec x ℓ i j = dec i (len i - 1) (ℓ (idx i j) ⟨len i - 1, hm i⟩) :=
    fun x ℓ i j => topsB_eq len dec (by have := hlen i; omega) (hm i)
  refine (prEvent_exists_le _ fun i (w : (Fin (E * (T + 1)) → B) ×
    (Fin (E * (T + 1)) → Fin L → Y) × (D → Y) × Tree D Y (Sel E) B t) =>
      ∀ j, Rej Dset (topsB len dec w.1 w.2.1) (sel Dset (topsB len dec w.1 w.2.1)) i j).trans
    (Finset.sum_le_sum fun i _ => ?_)
  simp only [bigGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  have hg : ∀ (Q : Prop) (ℓ : Fin (E * (T + 1)) → Fin L → Y),
      prEvent ($ᵗ (D → Y) >>= fun g => (fun _ => Q) <$> adv (inp x ℓ g)) =
        prEvent (pure Q : ProbComp Prop) := by
    intro Q ℓ
    rw [← OracleComp.prEvent_bind_const ($ᵗ (D → Y)) (pure Q)]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun g => ?_
    rw [map_eq_bind_pure_comp]
    exact OracleComp.prEvent_bind_const _ _
  let K : Finset (Fin (E * (T + 1))) := Finset.univ.map ⟨idx i, fun j j' h => (idx_inj.mp h).2⟩
  have hK : ∀ i' j, idx i' j ∈ K → i' = i := fun i' j hk => by
    obtain ⟨j', -, h⟩ := Finset.mem_map.mp hk
    exact ((idx_inj.mp h).1).symm
  let S : (Fin (E * (T + 1)) → Fin L → Y) → Finset B := fun w =>
    Dset ∪ (Finset.Iio i).image fun i' => topsB len dec x w i' (sel Dset (topsB len dec x w) i')
  have hcard : ∀ w, (S w).card ≤ Dset.card + i := fun w =>
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Fin.card_Iio i).le) _)
  have hS : ∀ w w' : Fin (E * (T + 1)) → Fin L → Y, (∀ k' ∉ K, w k' = w' k') → S w = S w' := by
    intro w w' h
    have ht : ∀ i' ≠ i, topsB len dec x w i' = topsB len dec x w' i' := fun i' hi' =>
      funext fun j => by rw [htop, htop, h _ fun hk => hi' (hK i' j hk)]
    refine congrArg (Dset ∪ ·) (Finset.image_congr fun i' hi' => ?_)
    have hi' : i' < i := Finset.mem_Iio.mp (Finset.mem_coe.mp hi')
    have hrow : ∀ i'' ≤ i', topsB len dec x w i'' = topsB len dec x w' i'' := fun i'' hi'' =>
      ht i'' (ne_of_lt (lt_of_le_of_lt hi'' hi'))
    simp only [sel_congr Dset i' hrow, hrow i' le_rfl]
  have hev : ∀ ℓ, (∀ j, Rej Dset (topsB len dec x ℓ) (sel Dset (topsB len dec x ℓ)) i j) ↔
      ∀ k ∈ K, dec i (len i - 1) (ℓ k ⟨len i - 1, hm i⟩) ∈ S ℓ := by
    intro ℓ
    simp only [K, S, Finset.forall_mem_map, Finset.mem_univ, forall_const, Finset.mem_union,
      Finset.mem_image, Finset.mem_Iio, Rej, htop]
    exact forall_congr' fun j =>
      or_congr_right (exists_congr fun i' => and_congr_right fun _ => eq_comm)
  have key := prEvent_rows_le (fun _ => rho Y Dset F i)
    (fun _ w v => dec i (len i - 1) (v ⟨len i - 1, hm i⟩) ∈ S w) K
    (fun _ _ w => prEvent_last_le len dec hlen F hfib i (hm i) (S w) _ (hcard w))
    (fun _ _ w w' h _ => by rw [hS w w' h]) (fun _ => pure True) (fun _ _ _ => rfl)
  calc _ = prEvent ($ᵗ (Fin (E * (T + 1)) → Fin L → Y) >>= fun ℓ =>
        pure (∀ j, Rej Dset (topsB len dec x ℓ) (sel Dset (topsB len dec x ℓ)) i j)) :=
        CommitReveal.prEvent_bind_congr' _ _ _ fun ℓ => hg _ ℓ
    _ = prEvent ($ᵗ (Fin (E * (T + 1)) → Fin L → Y) >>= fun w =>
        (fun p => (∀ k ∈ K, dec i (len i - 1) (w k ⟨len i - 1, hm i⟩) ∈ S w) ∧ p) <$>
          (pure True : ProbComp Prop)) := by
        simp only [map_pure, and_true, hev]
    _ ≤ _ := key
    _ ≤ _ := by simp [K]

end Redraw

end Introspection.Malleable.Chain
