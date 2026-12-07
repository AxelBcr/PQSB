import Introspection.Malleable.Chain.Basic
import Introspection.Malleable.Chain.Program
import Introspection.Malleable.Chain.Fresh
import Introspection.Malleable.Uniform
import Introspection.Script.Prob

/-! Shared helper lemmas of the hash-chain development (Proposition 1 and its variants).

    This file holds the helpers that several files of `Malleable/Chain/` and `PQSB/` used to
    copy privately. Rule: new shared helpers go here (or in the lowest file whose definitions
    they mention), never as private copies in the file that needs them.

    * `prEvent_rows_le`: rows of a uniform table that each land in a set read from the other
      rows (was private in `RedrawExhaust.lean` and in the file merged into it).
    * `prEvent_last_le`: a row read at its last link lands in a small set (same two files).
    * `prEvent_bind_le_add`: a sum bound survives a common draw (was private in
      `CommitRevealChainRedrawCap.lean` and `CommitRevealChainRedrawAlias.lean`).
    * `queries_length`: a run queries at most as many points as its tree allows (was private
      in `KdfHit`, `FavHit`, `RedrawHidden`, `RerunMulHidden`; public in `FavKeyHit`).
    * `late_hit`: a guess at a value drawn after a short list of points (was private in
      `RedrawHidden`, `RerunMulHidden`, `AliasHidden`).
    * `map_update_of_not_mem`, `prEvent_overlay_items`: a uniform table is a uniform table with
      independent uniform values written at the points `p j` of the items `j` of a list (was
      private in `FavSwap`; public in `FavKeySwap`; `KdfBasic` has the case `p = kdfPt s`).
    * `prEvent_pt_le`, `prEvent_pt_mem_le`: a point (a list of points) meets the points of a
      seed with probability at most `κ` (`length * κ`) (was private in `FavHit`, public in
      `FavKeyHit`; `KdfHit` has the case `pt = kdfPt`).

    The bodies are the former private ones, except that `prEvent_rows_le` uses
    `Script.prEvent_bind_le_const_mul` (of the authors' `Script/Prob.lean`) in place of the
    private `prEvent_bind_le_mul`. -/
namespace Introspection.Malleable.Chain.Lemmas
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Rows of a uniform table (from `RedrawExhaust.lean:44-97`) -/

/-- The rows `k ∈ K` of a uniform table `w` each land in a set `A k w` read from the rows
    outside `K`, with probability at most `c k` each; the continuation `f` reads only the rows
    outside `K`. All the rows of `K` land in their sets and `f` holds with probability at most
    `∏ k ∈ K, c k` times that of `f`: redraw the rows of `K` one at a time. -/
theorem prEvent_rows_le {V : Type} [SampleableType V] {n : ℕ} (c : Fin n → ℝ≥0∞)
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
          refine Script.prEvent_bind_le_const_mul _ _ _ _ fun w _ => ?_
          rw [prEvent_bind_bind_swap, map_eq_bind_pure_comp]
          refine Script.prEvent_bind_le_const_mul _ _ _ _ fun p _ => ?_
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

section last
variable {B Y : Type} {E L : ℕ} [Fintype Y] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (dec : Fin E → ℕ → Y → B)

/-- A row read at its last link `len e - 1` lands in a set of at most `N` values with
    probability at most `N·F/M`. (From `RedrawExhaust.lean:99-116`.) -/
theorem prEvent_last_le (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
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

end last

/-! ## Runs and guesses (from `FavKeyHit.lean:26-43`, `RedrawHidden.lean:33-84`) -/

/-- A run queries at most as many points as the tree allows. -/
theorem queries_length {X V K P N S : Type} {t : ℕ} (sch : Scheme X V K P N S t)
    (H : X → V) (k : K) (a : Tree X V N S t) (τ : Requests N S t) (q : ℕ) (hq : a.Within q) :
    (queries sch H k a τ).length ≤ q := by
  induction a generalizing τ q with
  | done n s => simp [queries]
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [queries, List.length_cons]
      exact Nat.succ_le_succ (ih _ τ q (hq _))
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [queries]
      split
      · exact ih _ _ _ (hq _)
      · simp

/-- A guess `φ u` at a value drawn after a list of at most `m` points: if the event `P`
    forces a condition `G` under which the draw of the list does not read `u`, and forces
    `φ u` into the list, its probability is at most `m` times the bound `c` on each point. -/
theorem late_hit {D U β : Type} (mu : ProbComp U) (A : U → ProbComp β) (A0 : ProbComp β)
    (P : U → β → Prop) (G : Prop) (φ : U → D) (S : β → List D) (c : ℝ≥0∞) (m : ℕ)
    (hc : ∀ y, Pr{let u ← mu}[φ u = y] ≤ c) (hA : G → ∀ u, A u = A0)
    (hS : ∀ a ∈ support A0, (S a).length ≤ m) (hP : ∀ u a, P u a → G ∧ φ u ∈ S a) :
    Pr{let u ← mu; let a ← A u}[P u a] ≤ m * c := by
  by_cases hG : G
  · simp only [hA hG]
    refine (CommitReveal.prEvent_bind_mono _ _ _ fun u _ =>
      prEvent_mono _ _ (fun a => φ u ∈ S a) fun a h => (hP u a h).2).trans ?_
    refine le_of_eq_of_le (prEvent_bind_map_swap mu A0 fun u a => φ u ∈ S a) ?_
    refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
    calc Pr{let u ← mu}[φ u ∈ S a]
        ≤ Pr{let u ← mu}[∃ n : Fin (S a).length, φ u = (S a).get n] :=
          prEvent_mono _ _ _ fun u h => (List.mem_iff_get.mp h).imp fun _ hn => hn.symm
      _ ≤ Fintype.card (Fin (S a).length) * c := prEvent_exists_le_card_mul _ _ fun _ => hc _
      _ ≤ m * c := by
          rw [Fintype.card_fin]
          gcongr
          exact_mod_cast hS a ha
  · exact (CommitReveal.prEvent_bind_le _ _ fun u _ =>
      (prEvent_eq_zero_of_forall_not _ _ fun a h => hG (hP u a h).1).le).trans zero_le

/-! ## Points of a seed (from `FavKeyHit.lean:45-68`) -/

section seed
variable {S J D : Type} (seed : ProbComp S) (pt : S → J → D)

/-- A point is a point of at most one seed. -/
theorem prEvent_pt_le (hpt : Function.Injective (Function.uncurry pt))
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (y : D) :
    Pr{let s ← seed}[∃ j, pt s j = y] ≤ κ := by
  by_cases h : ∃ s₀ j₀, pt s₀ j₀ = y
  · obtain ⟨s₀, j₀, rfl⟩ := h
    refine (prEvent_mono _ _ (fun s => s = s₀) fun s ⟨j, hj⟩ => ?_).trans (hκ s₀)
    exact congrArg Prod.fst (hpt (a₁ := (s, j)) (a₂ := (s₀, j₀)) hj)
  · exact (prEvent_eq_zero_of_forall_not _ _ fun s ⟨j, hj⟩ => h ⟨s, j, hj⟩).le.trans zero_le

/-- A list of points meets the points of the seed with probability at most its length
    times `κ`. -/
theorem prEvent_pt_mem_le (hpt : Function.Injective (Function.uncurry pt))
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (l : List D) :
    Pr{let s ← seed}[∃ j, pt s j ∈ l] ≤ l.length * κ := by
  calc Pr{let s ← seed}[∃ j, pt s j ∈ l]
      ≤ Pr{let s ← seed}[∃ n : Fin l.length, ∃ j, pt s j = l.get n] :=
        prEvent_mono _ _ _ fun s ⟨j, hj⟩ =>
          (List.mem_iff_get.mp hj).imp fun _ hn => ⟨j, hn.symm⟩
    _ ≤ Fintype.card (Fin l.length) * κ :=
        prEvent_exists_le_card_mul _ _ fun n => prEvent_pt_le seed pt hpt κ hκ _
    _ = l.length * κ := by rw [Fintype.card_fin]

end seed

/-! ## Items written into a uniform table (from `FavKeySwap.lean:64-90`) -/

section overlay
variable {J D Y : Type} (p : J → D)

/-- Redrawing `u i` for an item `i ∉ js` does not change the pairs of `js`. -/
theorem map_update_of_not_mem [DecidableEq J] {i : J} {js : List J} (hi : i ∉ js)
    (g : J → Y) (v : Y) :
    js.map (fun j => (p j, Function.update g i v j)) = js.map fun j => (p j, g j) :=
  List.map_congr_left fun j hj => by
    rw [Function.update_of_ne (by rintro rfl; exact hi hj)]

/-- A uniform table is a uniform table with independent uniform values written at the points
    of the items of `js` (no repeats). -/
theorem prEvent_overlay_items [Fintype D] [DecidableEq D] [SampleableType Y] [Fintype J]
    [DecidableEq J] :
    ∀ js : List J, js.Nodup → ∀ f : (D → Y) → ProbComp Prop,
      prEvent ($ᵗ (D → Y) >>= f) =
        prEvent ($ᵗ (J → Y) >>= fun u => $ᵗ (D → Y) >>= fun H =>
          f (Program.overlay (js.map fun j => (p j, u j)) H))
  | [], _, f => by
    simp only [List.map_nil, Program.overlay_nil]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | i :: js, hnd, f => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Program.overlay_cons]
    rw [CommitReveal.prEvent_resample i]
    simp only [Function.update_self, map_update_of_not_mem p hnd.1]
    rw [CommitReveal.prEvent_resample (p i) f]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun v =>
      prEvent_overlay_items js hnd.2 fun G => f (Function.update G (p i) v)

end overlay

/-! ## Sums of two continuations -/

/-- A bound by a sum of two continuations survives a common draw (was private in
    `CommitRevealChainRedrawCap.lean` and `CommitRevealChainRedrawAlias.lean`; the case `Γ = 1`,
    `ε = 0` of `Script.prEvent_bind_le_combo`). -/
theorem prEvent_bind_le_add {α : Type} (mx : ProbComp α) (g h k : α → ProbComp Prop)
    (hle : ∀ a, prEvent (g a) ≤ prEvent (h a) + prEvent (k a)) :
    prEvent (mx >>= g) ≤ prEvent (mx >>= h) + prEvent (mx >>= k) := by
  have := Script.prEvent_bind_le_combo mx g h k 1 0 fun a _ => by
    rw [one_mul, add_zero]
    exact hle a
  rwa [one_mul, add_zero] at this

end Introspection.Malleable.Chain.Lemmas
