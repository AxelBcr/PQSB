import Introspection.Malleable.Chain.RerunMulBasic

/-! A whole key built again: the refused rounds are independent of the kept one.

    * `tops_not_injective_le`: two of the last chain values of a key agree with
      probability at most `rhoRound Y E F` over its links.
    * `refused_le`: fix a round `k`. In the ideal game of all rounds in which the
      adversary sees the commitments of round `k` under `tableJ` (`inpSel` of the
      constant selection `k`), the rounds before `k` are all refused and an event `P`
      of round `k`, its links, the table and the tree holds with probability at most
      `rhoRound ^ k` times the probability of `P`.
    * `allRefused_le`: whatever the adversary's input, all `T + 1` rounds are refused
      with probability at most `rhoRound ^ (T + 1)`.

    Proof of `tops_not_injective_le`: the private `Rerun.prEvent_top_not_injective_le`
    of `Chain/Rerun.lean`, copied here with its helper, `rhoRound` unfolded.

    Proof of `refused_le` and `allRefused_le`. With `hlen` and `hL`,
    `topsB len dec x ℓ i j` is the last link of the row `ℓ (idx i j)` read through
    `dec i (len i - 1)` (`topsB_eq`): round `j` is refused by an event of its block of
    rows `ℓ (idx · j)` alone. `P`, the input `inpSel (fun _ => k)` and the tree read
    `pick x (fun _ => k)`, `pick ℓ (fun _ => k)` and `g` only, never the rows of a
    round `j ≠ k`. Fix the secrets (`prEvent_bind_le_mul`, a private copy here of
    `Script.prEvent_bind_le_const_mul`). Induction over the set of refused rounds
    (`prEvent_blocks_le`), as `Lemmas.prEvent_rows_le` of `Chain/Lemmas.lean` but with
    blocks of rows: draw the block of round `j` again as a fresh uniform
    `u : Fin E → Fin L → Y` (`Redraw.prEvent_spread` with `ι = fun i => idx i j`,
    injective by `idx_inj`; `Redraw.spread_apply` gives the block, and the rows outside
    it are those of the old table, `spread_off`); swap `u` after the table and the tree
    (`prEvent_bind_bind_swap`); the event is `¬ Injective (tops of u)` and an event
    that does not read `u`, so its probability is at most
    `Pr_u[¬ Injective ...] ≤ rhoRound` (`tops_not_injective_le` with
    `Rerun.chainVal_len`) times that of the rest. For `allRefused_le` take every round
    and the event `True`, after `allGame_le_marginal`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul
open Redraw

variable {B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))

/-- The last chain values of two entries agree with probability at most `F/M`
    over the links: they read two different uniform links. -/
private theorem prEvent_top_eq_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (x : Fin E → B) {a b : Fin E} (hab : a ≠ b) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → Y)}[chainVal dec x ℓ a (len a) = chainVal dec x ℓ b (len b)] ≤
      (F : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  simp only [Rerun.chainVal_len len dec hL hlen]
  exact Coincide.prEvent_link_eq_le dec a ⟨len a - 1, by have := hL a; have := hlen a; omega⟩ F
    (fun c => hfib a (len a - 1) c (by have := hlen a; omega))
    (fun ℓ => dec b (len b - 1) (ℓ b ⟨len b - 1, by have := hL b; have := hlen b; omega⟩))
    fun ℓ r u => by simp [Function.update_of_ne hab.symm]

/-- Some two entries have the same last chain value with probability at most
    `rhoRound Y E F` over the links. -/
theorem tops_not_injective_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (x : Fin E → B) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → Y)}[¬ Function.Injective fun e => chainVal dec x ℓ e (len e)] ≤
      rhoRound Y E F := by
  classical
  have hcard : ((Finset.univ : Finset (Fin E)).powersetCard 2).card = E * (E - 1) / 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  refine (prEvent_mono _ _ (fun ℓ => ∃ s ∈ (Finset.univ : Finset (Fin E)).powersetCard 2,
      ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ chainVal dec x ℓ a (len a) = chainVal dec x ℓ b (len b))
      ?_).trans ?_
  · intro ℓ h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, hv, hab⟩ := h
    exact ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩,
      a, by simp, b, by simp, hab, hv⟩
  · refine (prEvent_exists_finset_le_card_mul _ _ _
      (ε := (F : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹) fun s hs => ?_).trans (le_of_eq ?_)
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      refine (prEvent_mono _ _
        (fun ℓ => chainVal dec x ℓ a (len a) = chainVal dec x ℓ b (len b)) fun ℓ h => ?_).trans
        (prEvent_top_eq_le len dec hL hlen F hfib x hab)
      obtain ⟨a', ha', b', hb', hne, hv⟩ := h
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd rfl hne
      · exact hv
      · exact hv.symm
      · exact absurd rfl hne
    · rw [hcard, rhoRound, div_eq_mul_inv, mul_assoc]

/-- A bound by a constant multiple of another continuation survives a common draw. -/
private theorem prEvent_bind_le_mul {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (C : ℝ≥0∞) (h : ∀ a, prEvent (f a) ≤ C * prEvent (g a)) :
    prEvent (mx >>= f) ≤ C * prEvent (mx >>= g) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← MeasureTheory.lintegral_const_mul C Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono h

/-- `spread` keeps the table at the points outside the image of `ι`. -/
private theorem spread_off {V : Type} {n : ℕ} (ι : Fin E → Fin n) (w : Fin E → V)
    (g : Fin n → V) {k : Fin n} (hk : ∀ i, ι i ≠ k) :
    ∀ M : List (Fin E), spread ι w g M k = g k
  | [] => rfl
  | i :: M => by rw [spread, Function.update_of_ne (hk i).symm, spread_off ι w g hk M]

omit [DecidableEq B] in
/-- The rounds `j ∈ K` are each refused, an event `A` of their block of rows `w (idx · j)`
    of probability at most `c`; the continuation `f` reads only the rows outside these
    blocks. All the rounds of `K` are refused and `f` holds with probability at most
    `c ^ |K|` times that of `f`: draw the blocks again one at a time. -/
private theorem prEvent_blocks_le {V : Type} [SampleableType V] (c : ℝ≥0∞)
    (A : (Fin E → V) → Prop) (hc : Pr{let u ← $ᵗ (Fin E → V)}[A u] ≤ c)
    (K : Finset (Fin (T + 1))) (f : (Fin (E * (T + 1)) → V) → ProbComp Prop)
    (hf : ∀ w w', (∀ i, ∀ j ∉ K, w (idx i j) = w' (idx i j)) → f w = f w') :
    prEvent ($ᵗ (Fin (E * (T + 1)) → V) >>= fun w =>
        (fun p => (∀ j ∈ K, A fun i => w (idx i j)) ∧ p) <$> f w) ≤
      c ^ K.card * prEvent ($ᵗ (Fin (E * (T + 1)) → V) >>= f) := by
  classical
  induction K using Finset.induction_on generalizing f with
  | empty => simp
  | insert j K hj ih =>
    have hι : Function.Injective fun i : Fin E => idx i j := fun i i' h => (idx_inj.mp h).1
    have hblk : ∀ (u : Fin E → V) (w : Fin (E * (T + 1)) → V) i,
        spread (fun i => idx i j) u w (List.finRange E) (idx i j) = u i :=
      fun u w i => spread_apply hι u w _ (List.mem_finRange i)
    have hoth : ∀ (u : Fin E → V) (w : Fin (E * (T + 1)) → V) i j', j' ≠ j →
        spread (fun i => idx i j) u w (List.finRange E) (idx i j') = w (idx i j') :=
      fun u w i j' hne => spread_off _ u w (fun i' h => hne (idx_inj.mp h).2.symm) _
    have hstep : ∀ u w, (fun p => (∀ j' ∈ insert j K,
        A fun i => spread (fun i => idx i j) u w (List.finRange E) (idx i j')) ∧ p) <$>
          f (spread (fun i => idx i j) u w (List.finRange E)) =
        f w >>= fun p => pure (A u ∧ ((∀ j' ∈ K, A fun i => w (idx i j')) ∧ p)) := by
      intro u w
      have h2 : (∀ j' ∈ K, A fun i => spread (fun i => idx i j) u w (List.finRange E)
          (idx i j')) ↔ ∀ j' ∈ K, A fun i => w (idx i j') := forall₂_congr fun j' hj' => by
        simp only [hoth u w _ j' (by rintro rfl; exact hj hj')]
      rw [hf _ w fun i j' hj' => hoth u w i j' fun h => hj' (h ▸ Finset.mem_insert_self j K),
        map_eq_bind_pure_comp]
      congr 1
      funext p
      simp only [Function.comp_apply, Finset.forall_mem_insert, hblk, h2, and_assoc]
    rw [prEvent_spread (fun i => idx i j) (List.finRange E) (List.nodup_finRange E)]
    simp only [hstep]
    rw [prEvent_bind_bind_swap]
    calc _ ≤ c * prEvent ($ᵗ (Fin (E * (T + 1)) → V) >>= fun w =>
          (fun p => (∀ j' ∈ K, A fun i => w (idx i j')) ∧ p) <$> f w) := by
          refine prEvent_bind_le_mul _ _ _ _ fun w => ?_
          rw [prEvent_bind_bind_swap, map_eq_bind_pure_comp]
          refine prEvent_bind_le_mul _ _ _ _ fun p => ?_
          by_cases h : (∀ j' ∈ K, A fun i => w (idx i j')) ∧ p
          · simp only [Function.comp_apply]
            rw [eq_true h]
            simpa [Function.comp_def] using hc
          · simp [h]
      _ ≤ c * (c ^ K.card * prEvent ($ᵗ (Fin (E * (T + 1)) → V) >>= f)) := by
          gcongr
          exact ih f fun w w' h => hf w w' fun i j' hj' =>
            h i j' fun h' => hj' (Finset.mem_insert_of_mem h')
      _ = _ := by rw [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc]

/-- A round is refused, read at its last links, with probability at most `rhoRound`. -/
private theorem prEvent_refused_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (x : Fin E → B) :
    Pr{let u ← $ᵗ (Fin E → Fin L → Y)}[¬ Function.Injective fun i =>
      dec i (len i - 1) (u i ⟨len i - 1, by have := hL i; have := hlen i; omega⟩)] ≤
      rhoRound Y E F := by
  simpa only [Rerun.chainVal_len len dec hL hlen] using
    tops_not_injective_le len dec hL hlen F hfib x

omit [DecidableEq B] [Fintype Y] [SampleableType Y] in
/-- Round `j` is refused exactly when its last links, read through the last maps, are
    not pairwise distinct. -/
private theorem refused_iff (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) (j : Fin (T + 1)) :
    (¬ Function.Injective fun i => topsB len dec x ℓ i j) ↔ ¬ Function.Injective fun i =>
      dec i (len i - 1) (ℓ (idx i j) ⟨len i - 1, by have := hL i; have := hlen i; omega⟩) := by
  have h : ∀ i, topsB len dec x ℓ i j =
      dec i (len i - 1) (ℓ (idx i j) ⟨len i - 1, by have := hL i; have := hlen i; omega⟩) :=
    fun i => topsB_eq len dec (by have := hlen i; omega) _
  simp only [h]

/-- The refused rounds before a round `k` cost a factor `rhoRound ^ k`. -/
theorem refused_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (k : Fin (T + 1))
    (P : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← allGame (T := T) (L := L) secrets adv (inpSel len enc dec fun _ => k)}[
      RefusedBefore len dec w.1 w.2.1 k ∧
        P (pick w.1 fun _ => k) (pick w.2.1 fun _ => k) w.2.2.1 w.2.2.2] ≤
      rhoRound Y E F ^ (k : ℕ) *
        Pr{let w ← allGame (T := T) (L := L) secrets adv (inpSel len enc dec fun _ => k)}[
          P (pick w.1 fun _ => k) (pick w.2.1 fun _ => k) w.2.2.1 w.2.2.2] := by
  classical
  have hm : ∀ e, len e - 1 < L := fun e => by have := hL e; have := hlen e; omega
  simp only [allGame, prEvent_norm]
  refine prEvent_bind_le_mul _ _ _ _ fun x => ?_
  have key := prEvent_blocks_le (rhoRound Y E F) (fun u : Fin E → Fin L → Y =>
      ¬ Function.Injective fun i => dec i (len i - 1) (u i ⟨len i - 1, hm i⟩))
    (prEvent_refused_le len dec hL hlen F hfib (pick x fun _ => k)) (Finset.Iio k)
    (fun ℓ => $ᵗ (D → Y) >>= fun g =>
      (fun a => P (pick x fun _ => k) (pick ℓ fun _ => k) g a) <$>
        adv (inpSel len enc dec (fun _ => k) x ℓ g))
    fun w w' h => by
      have hp : pick w (fun _ => k) = pick w' (fun _ => k) :=
        funext fun i => h i k (by simp)
      simp only [inpSel, tableJ, hp]
  rw [Fin.card_Iio] at key
  simpa only [map_bind, Functor.map_map, Function.comp_def, RefusedBefore,
    refused_iff len dec hL hlen, Finset.mem_Iio] using key

omit [DecidableEq D] in
/-- All `T + 1` rounds are refused with probability at most `rhoRound ^ (T + 1)`. -/
theorem allRefused_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Fin E → B) :
    Pr{let w ← allGame (T := T) (L := L) secrets adv inp}[AllRefused len dec w.1 w.2.1] ≤
      rhoRound Y E F ^ (T + 1) := by
  classical
  have hm : ∀ e, len e - 1 < L := fun e => by have := hL e; have := hlen e; omega
  refine (allGame_le_marginal secrets adv inp (AllRefused len dec)).trans ?_
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  have key := prEvent_blocks_le (T := T) (rhoRound Y E F) (fun u : Fin E → Fin L → Y =>
      ¬ Function.Injective fun i => dec i (len i - 1) (u i ⟨len i - 1, hm i⟩))
    (prEvent_refused_le len dec hL hlen F hfib (pick x fun _ => 0)) Finset.univ
    (fun _ => pure True) fun _ _ _ => rfl
  simp only [Finset.mem_univ, true_implies, map_pure, and_true, Finset.card_univ,
    Fintype.card_fin, bind_pure_comp] at key
  exact (prEvent_mono _ _ _ fun ℓ h j => (refused_iff len dec hL hlen x ℓ j).mp (h j)).trans
    (key.trans (mul_le_of_le_one_right zero_le (prEvent_le_one _)))

end RerunMul

end Introspection.Malleable.Chain
