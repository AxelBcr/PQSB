import Introspection.Malleable.Chain.RedrawBasic
import Introspection.Malleable.Chain.Lemmas

/-! Secrets drawn again: the refused candidates.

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
    `ρ_i ^ (T + 1)`.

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
    `(i, j)`, `j < jv i` (`Lemmas.prEvent_rows_le`): redraw the row `ℓ (idx i j)` as a fresh
    uniform value `u` (`Program.resample_fin`, swapped after the table and the tree with
    `prEvent_bind_bind_swap`); the event is `dec i (len i - 1) (u (len i - 1)) ∈ S_i` and an
    event that does not read `u`, so its probability is at most `|S_i|·F/M ≤ ρ_i`
    (`Fresh.prEvent_fibres_le`, `hfib`) times that of the rest. The helpers `prEvent_rows_le`
    and `prEvent_last_le` are in `Chain/Lemmas.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)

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

omit [DecidableEq D] in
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
  have key := Lemmas.prEvent_rows_le (fun _ => rho Y Dset F i)
    (fun _ w v => dec i (len i - 1) (v ⟨len i - 1, hm i⟩) ∈ S w) K
    (fun _ _ w => Lemmas.prEvent_last_le len dec hlen F hfib i (hm i) (S w) _ (hcard w))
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
  refine Script.prEvent_bind_le_const_mul _ _ _ _ fun x _ => ?_
  have hev : ∀ ℓ, RejAll Dset (topsB len dec x ℓ) jv ↔ ∀ k ∈ K,
      dec (ent k) (len (ent k) - 1) (ℓ k ⟨len (ent k) - 1, hm (ent k)⟩) ∈ S ℓ (ent k) := by
    intro ℓ
    simp only [K, S, RejAll, Rej, Finset.forall_mem_map, Finset.mem_sigma, Finset.mem_univ,
      true_and, Finset.mem_Iio, Sigma.forall, Function.Embedding.coeFn_mk, ent_idx,
      Finset.mem_union, Finset.mem_image, htop]
    exact forall₂_congr fun i j => imp_congr_right fun _ =>
      or_congr_right (exists_congr fun i' => and_congr_right fun _ => eq_comm)
  have key := Lemmas.prEvent_rows_le (fun k => rho Y Dset F (ent k))
    (fun k w v => dec (ent k) (len (ent k) - 1) (v ⟨len (ent k) - 1, hm (ent k)⟩) ∈ S w (ent k))
    K (fun k _ w =>
      Lemmas.prEvent_last_le len dec hlen F hfib (ent k) (hm (ent k)) _ _ (hcard w (ent k)))
    (fun _ _ w w' h _ => by rw [hS w w' h])
    (fun ℓ => $ᵗ (D → Y) >>= fun g =>
      (fun a => P (pick x jv) (pick ℓ jv) g a) <$> adv (inpSel len enc dec jv x ℓ g))
    (fun w w' h => by simp only [inpSel, tableJ, hpick w w' h])
  rw [← hprod]
  simpa only [map_bind, Functor.map_map, Function.comp_def, hev] using key

end Redraw

end Introspection.Malleable.Chain
