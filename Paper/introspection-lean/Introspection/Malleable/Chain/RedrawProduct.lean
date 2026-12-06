import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: the refused candidates are independent of the selected ones.

    * `rejAll_le`: fix a selection `jv`. In the ideal game of all candidates in
      which the adversary sees the commitments of the candidates `jv` under
      `tableJ jv` (`inpSel jv`), the candidates before those of `jv` are all refused
      and an event `P` of the selected candidates, their links, the table and the
      tree holds with probability at most `∏ i, ρ_i ^ jv i` times the probability
      of `P`.

    Proof. With `hlen` and `hL`, `topsB len dec x ℓ i j` is the last link of the row
    `ℓ (idx i j)` read through `dec i (len i - 1)` (`topsB_eq`). The refusal of candidate `j < jv i`
    of entry `i` is that this value lies in
    `S_i = Dset ∪ {topsB ... i' (jv i') | i' < i}`, at most `|Dset| + i` values, which
    read only the selected rows. `P`, the input `inpSel jv` and the commitments of
    `S_i` read `pick x jv`, `pick ℓ jv` and `g` only, never the rows `ℓ (idx i j)`,
    `j ≠ jv i`. Fix the candidates `x`; induction over the set of the refused candidates
    `(i, j)`, `j < jv i` (`prEvent_rows_le`): redraw the row `ℓ (idx i j)` as a fresh
    uniform value `u` (`Program.resample_fin`, swapped after the table and the tree with
    `prEvent_bind_bind_swap`); the event is `dec i (len i - 1) (u (len i - 1)) ∈ S_i` and an
    event that does not read `u`, so its probability is at most `|S_i|·F/M ≤ ρ_i`
    (`Fresh.prEvent_fibres_le`, `hfib`) times that of the rest. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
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

/-- The refused candidates before a selection `jv` cost a factor `∏ i, ρ_i ^ jv i`. -/
theorem rejAll_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (jv : Fin E → Fin (T + 1))
    (P : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← bigGame aux f adv (inpSel len enc dec jv)}[
      RejAll Dset (topsB len dec w.1 w.2.1) jv ∧
        P (pick w.1 jv) (pick w.2.1 jv) w.2.2.1 w.2.2.2] ≤
      (∏ i, rho Y Dset F i ^ (jv i : ℕ)) *
        Pr{let w ← bigGame aux f adv (inpSel len enc dec jv)}[
          P (pick w.1 jv) (pick w.2.1 jv) w.2.2.1 w.2.2.2] := by
  classical
  have hm : ∀ e, len e - 1 < L := fun e => by have := hL e; have := hlen e; omega
  have htop : ∀ (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) i j,
      topsB len dec x ℓ i j = dec i (len i - 1) (ℓ (idx i j) ⟨len i - 1, hm i⟩) :=
    fun x ℓ i j => topsB_eq len dec (by have := hlen i; omega) (hm i)
  have hinj : Function.Injective fun p : (_ : Fin E) × Fin (T + 1) => idx p.1 p.2 :=
    fun p q h => Sigma.ext (idx_inj.mp h).1 (heq_of_eq (idx_inj.mp h).2)
  let K : Finset (Fin (E * (T + 1))) :=
    (Finset.univ.sigma fun i => Finset.Iio (jv i)).map ⟨_, hinj⟩
  have hsel : ∀ i, idx i (jv i) ∉ K := fun i hk => by
    obtain ⟨p, hp, h⟩ := Finset.mem_map.mp hk
    obtain ⟨h1, h2⟩ := idx_inj.mp h
    have := Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2
    rw [h2, h1] at this
    exact lt_irrefl _ this
  let S : (Fin (E * (T + 1)) → Fin L → Y) → Fin E → Finset B := fun w i =>
    Dset ∪ (Finset.Iio i).image fun i' =>
      dec i' (len i' - 1) (w (idx i' (jv i')) ⟨len i' - 1, hm i'⟩)
  have hcard : ∀ w i, (S w i).card ≤ Dset.card + i := fun w i =>
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Fin.card_Iio i).le) _)
  have hS : ∀ w w' : Fin (E * (T + 1)) → Fin L → Y, (∀ k ∉ K, w k = w' k) → S w = S w' := by
    intro w w' h
    funext i
    refine congrArg (Dset ∪ ·) (Finset.image_congr fun i' _ => ?_)
    simp only [h _ (hsel i')]
  have hpick : ∀ w w' : Fin (E * (T + 1)) → Fin L → Y, (∀ k ∉ K, w k = w' k) →
      pick w jv = pick w' jv := fun w w' h => funext fun i => h _ (hsel i)
  have hprod : ∏ k ∈ K, rho Y Dset F (ent k) = ∏ i, rho Y Dset F i ^ (jv i : ℕ) := by
    rw [Finset.prod_map, Finset.prod_sigma]
    simp [Fin.card_Iio]
  simp only [bigGame, prEvent_norm]
  refine prEvent_bind_le_mul _ _ _ _ fun x => ?_
  have hev : ∀ ℓ, RejAll Dset (topsB len dec x ℓ) jv ↔ ∀ k ∈ K,
      dec (ent k) (len (ent k) - 1) (ℓ k ⟨len (ent k) - 1, hm (ent k)⟩) ∈ S ℓ (ent k) := by
    intro ℓ
    simp only [K, S, RejAll, Rej, Finset.forall_mem_map, Finset.mem_sigma, Finset.mem_univ,
      true_and, Finset.mem_Iio, Sigma.forall, Function.Embedding.coeFn_mk, ent_idx,
      Finset.mem_union, Finset.mem_image, htop]
    exact forall₂_congr fun i j => imp_congr_right fun _ =>
      or_congr_right (exists_congr fun i' => and_congr_right fun _ => eq_comm)
  have key := prEvent_rows_le (fun k => rho Y Dset F (ent k))
    (fun k w v => dec (ent k) (len (ent k) - 1) (v ⟨len (ent k) - 1, hm (ent k)⟩) ∈ S w (ent k))
    K (fun k _ w => prEvent_last_le len dec hlen F hfib (ent k) (hm (ent k)) _ _ (hcard w (ent k)))
    (fun _ _ w w' h _ => by rw [hS w w' h])
    (fun ℓ => $ᵗ (D → Y) >>= fun g =>
      (fun a => P (pick x jv) (pick ℓ jv) g a) <$> adv (inpSel len enc dec jv x ℓ g))
    (fun w w' h => by simp only [inpSel, tableJ, hpick w w' h])
  rw [← hprod]
  simpa only [map_bind, Functor.map_map, Function.comp_def, hev] using key

end Redraw

end Introspection.Malleable.Chain
