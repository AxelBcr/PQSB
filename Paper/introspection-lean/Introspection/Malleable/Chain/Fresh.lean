import Introspection.Malleable.Chain.FreshBad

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
    component of valid depth (`decP_eq`).

    The steps are in `FreshReplay.lean`, `FreshBad.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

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
