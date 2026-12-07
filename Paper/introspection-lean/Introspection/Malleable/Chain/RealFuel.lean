import Introspection.Malleable.Chain.RealLoop

/-! The real PQSB-legacy builder with one fuel per loop.

    `redrawFuel` gives the same fuel `N` to the loops of all the entries. The least fixed
    point of the builder gives each loop its own fuel: its law is the supremum, over the
    vectors `n : Fin E → ℕ`, of the law of the program whose loop for entry `i` stops with no
    key after `n i + 1` refused draws (`redrawFuelV`). The two suprema of the win
    probability are equal (`advantageReal_redrawFuel_eq_iSup`), so the bounds on
    `advantageReal` with `redrawFuel` hold for the per-loop semantics as well.

    * `drawUpToV`, `redrawFuelV`: `drawUpTo`, `redrawFuel` with the fuel `n i` for entry `i`;
      with a constant vector they are `drawUpTo`, `redrawFuel` (`drawUpToV_const`,
      `redrawFuelV_const`).
    * `untilOk_le`, `drawUpToV_mono`, `redrawFuelV_mono`: more fuel in each loop, more wins.
    * `advantageReal_redrawFuel_eq_iSup`: the supremum over the constant vectors
      (`advantageReal` with `redrawFuel`) is the supremum over all vectors of fuels.

    Proofs. Monotonicity: induction on the entries, with `untilOk_mono` for the last one,
    as for `drawUpTo_mono`. The suprema: a constant vector is a vector, and every vector `n`
    is below the constant vector `max_i n i`, whose win probability is at least that of `n`.

    The list loop (a remark). `legacy_four.py` draws the `K` list secrets in one loop
    `while len(xs) < K`, whose natural fuel is a total budget `M` of draws for all of them,
    while the model has one loop per list secret. Both read the same stream of draws, in
    the same order, and keep the same secrets when they stop with a key. With the fuel `N`
    for each list secret, a run that keeps all `K` secrets makes at most `K·(N + 1)` draws,
    so the loop with the budget `M = K·(N + 1)` keeps the same secrets on the same draws; a
    run of the loop with the budget `M` that keeps `K` secrets makes at most `M` draws for
    each of them, so the per-secret loops with the fuel `M` keep the same secrets. Every win
    with one fuel is a win with the other, and the suprema over the two fuels are equal.
    Lean does not define the budget loop. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Unbounded

/-- `untilOk_mono` for any two fuels `n ≤ m`. -/
theorem untilOk_le {α : Type} (draw : ProbComp α) (ok : α → Bool) (G : α → ProbComp Prop)
    {n m : ℕ} (h : n ≤ m) :
    prEvent (untilOk draw ok n >>= fun o => o.elim (pure False) G) ≤
      prEvent (untilOk draw ok m >>= fun o => o.elim (pure False) G) :=
  monotone_nat_of_le_succ (fun n => untilOk_mono draw ok G n) h

section redraw
variable {A R B D Y : Type} {E : ℕ} [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)

/-- `drawUpTo` with one fuel per loop: the secret of entry `i` is drawn at most `n i + 1`
    times. -/
noncomputable def drawUpToV (H : D → Y) (a : A) (n : Fin E → ℕ) :
    (k : ℕ) → k ≤ E → ProbComp (Option (Fin k → B))
  | 0, _ => return some Fin.elim0
  | k + 1, hk => do
    let o ← drawUpToV H a n k (Nat.le_of_succ_le hk)
    match o with
    | none => return none
    | some xs => do
      let ox ← untilOk (f a ⟨k, hk⟩ <$> ($ᵗ R))
        (fun x => fresh Dset (seenOf len enc dec H (Nat.le_of_succ_le hk) xs)
          (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) x)) (n ⟨k, hk⟩)
      return ox.map (Fin.snoc (α := fun _ => B) xs)

/-- PQSB-legacy's builder with the fuel `n i` for the loop of entry `i`: `redrawFuel` with
    `drawUpToV` for `drawUpTo`. -/
noncomputable def redrawFuelV (n : Fin E → ℕ) (H : D → Y) :
    ProbComp (Option ((Fin E → B) × (Fin E → B))) := do
  let a ← aux
  let o ← drawUpToV len enc dec Dset f H a n E le_rfl
  return o.map fun x => (x, pkOf len enc dec H x)

theorem drawUpToV_const (H : D → Y) (a : A) (N : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ E),
      drawUpToV len enc dec Dset f H a (fun _ => N) k hk = drawUpTo len enc dec Dset f H a N k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [drawUpToV, drawUpTo, drawUpToV_const H a N k]
    congr 1

theorem redrawFuelV_const (N : ℕ) :
    redrawFuelV len enc dec Dset aux f (fun _ => N) = redrawFuel len enc dec Dset aux f N := by
  funext H
  simp only [redrawFuelV, redrawFuel, drawUpToV_const]

/-- More fuel in each loop, more wins. -/
theorem drawUpToV_mono (H : D → Y) (a : A) {n m : Fin E → ℕ} (hnm : ∀ i, n i ≤ m i) :
    ∀ (k : ℕ) (hk : k ≤ E) (G : (Fin k → B) → ProbComp Prop),
      prEvent (drawUpToV len enc dec Dset f H a n k hk >>= fun o => o.elim (pure False) G) ≤
        prEvent (drawUpToV len enc dec Dset f H a m k hk >>= fun o =>
          o.elim (pure False) G) := by
  intro k
  induction k with
  | zero => intro _ _; exact le_rfl
  | succ k ih =>
    intro hk G
    have hk' : k ≤ E := Nat.le_of_succ_le hk
    -- The event after the builder for `k` entries: entry `k`, then `G`.
    have hstep : ∀ v : Fin E → ℕ,
        prEvent (drawUpToV len enc dec Dset f H a v (k + 1) hk >>= fun o =>
          o.elim (pure False) G) =
        prEvent (drawUpToV len enc dec Dset f H a v k hk' >>= fun o => o.elim (pure False)
          fun xs => untilOk (f a ⟨k, hk⟩ <$> ($ᵗ R))
            (fun x => fresh Dset (seenOf len enc dec H hk' xs)
              (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) x)) (v ⟨k, hk⟩) >>= fun ox =>
            ox.elim (pure False) fun x => G (Fin.snoc (α := fun _ => B) xs x)) := by
      intro v
      simp only [drawUpToV, bind_assoc]
      refine CommitReveal.prEvent_bind_congr' _ _ _ fun o => ?_
      cases o with
      | none => simp
      | some xs =>
        simp only [bind_assoc, pure_bind, Option.elim_some]
        exact CommitReveal.prEvent_bind_congr' _ _ _ fun ox => by cases ox <;> rfl
    rw [hstep n, hstep m]
    refine le_trans (CommitReveal.prEvent_bind_mono _ _ _ fun o _ => ?_) (ih hk' _)
    cases o with
    | none => exact le_rfl
    | some xs => exact untilOk_le _ _ _ (hnm _)

/-- More fuel in each loop, more wins. -/
theorem redrawFuelV_mono {n m : Fin E → ℕ} (hnm : ∀ i, n i ≤ m i) (H : D → Y)
    (G : (Fin E → B) × (Fin E → B) → ProbComp Prop) :
    prEvent (redrawFuelV len enc dec Dset aux f n H >>= fun o => o.elim (pure False) G) ≤
      prEvent (redrawFuelV len enc dec Dset aux f m H >>= fun o => o.elim (pure False) G) := by
  have h : ∀ o : Option (Fin E → B),
      (o.map fun x => (x, pkOf len enc dec H x)).elim (pure False) G =
        o.elim (pure False) fun x => G (x, pkOf len enc dec H x) := fun o => by cases o <;> rfl
  simp only [redrawFuelV, bind_assoc]
  simp only [pure_bind, h]
  exact CommitReveal.prEvent_bind_mono _ _ _ fun a _ =>
    drawUpToV_mono len enc dec Dset f H a hnm E le_rfl _

/-- The real PQSB-legacy advantage with one fuel per loop: the supremum over all vectors of
    fuels `n : Fin E → ℕ` of the win probability is the supremum over the common fuel `N`,
    `advantageReal` with `redrawFuel`. `sch` is any scheme (`Chain.scheme`, `Chain.schemeA`);
    its key generation is not used. -/
theorem advantageReal_redrawFuel_eq_iSup [Fintype D] [DecidableEq D] [SampleableType Y]
    {P Nm S : Type} {t : ℕ} (sch : Scheme D Y ((Fin E → B) × (Fin E → B)) P Nm S t)
    (adv : Adversary D Y P Nm S t) :
    advantageReal sch (redrawFuel len enc dec Dset aux f) adv =
      ⨆ n : Fin E → ℕ, advantageOpt sch (redrawFuelV len enc dec Dset aux f n) adv := by
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun n => ?_)
  · rw [← redrawFuelV_const]
    exact le_iSup (fun n => advantageOpt sch (redrawFuelV len enc dec Dset aux f n) adv)
      fun _ => N
  · refine le_iSup_of_le (Finset.univ.sup n) ?_
    rw [← redrawFuelV_const]
    exact CommitReveal.prEvent_bind_mono _ _ _ fun H _ =>
      redrawFuelV_mono len enc dec Dset aux f (fun i => Finset.le_sup (Finset.mem_univ i)) H _

end redraw

end Unbounded

end Introspection.Malleable.Chain
