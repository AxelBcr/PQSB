import Introspection.Malleable.Chain.RealLoop

/-! The real PQSB-legacy builder: secrets drawn lazily or up front.

    * `scanUpTo_congr`: the scan of the entries before `k` reads only their candidates.
    * `prEvent_drawUpTo`: drawing the secrets in order, each until it is accepted, at most
      `N + 1` times, is reading them from a uniform table of `E·(N+1)` seeds drawn up front:
      the `j`-th draw of entry `i` is the seed `r (Redraw.idx i j)`.
    * `drawUpTo_mono`: more fuel, more wins.

    Proof of `prEvent_drawUpTo`. Induction on `k`. The builder for `k + 1` entries runs the
    builder for `k` entries, which is the scan of the table by induction, then `untilOk` for
    entry `k`, which is the first accepted entry of a uniform row (`untilOk_uniform`). The
    scan for `k + 1` entries is the scan of a table whose row `k` is an independent uniform
    row (`Redraw.prEvent_spread` along `Redraw.idx k`); the scan of the entries before `k`
    does not read that row (`scanUpTo_congr`), and the two draws commute
    (`prEvent_bind_bind_swap`).

    Proof of `drawUpTo_mono`. Induction on `k`, with `untilOk_mono` for the last entry. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Unbounded

variable {A R B D Y : Type} {E : ℕ} [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (f : A → Fin E → R → B)

omit [SampleableType R] in
/-- The scan of the entries before `k` reads only the candidates of these entries. -/
theorem scanUpTo_congr (H : D → Y) {N : ℕ} {x x' : Fin (E * (N + 1)) → B} :
    ∀ (k : ℕ) (hk : k ≤ E),
      (∀ i : Fin E, (i : ℕ) < k → ∀ j, x (Redraw.idx i j) = x' (Redraw.idx i j)) →
        scanUpTo len enc dec Dset H x k hk = scanUpTo len enc dec Dset H x' k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk h
    have hrow : (fun j => x (Redraw.idx (⟨k, hk⟩ : Fin E) j)) =
        fun j => x' (Redraw.idx (⟨k, hk⟩ : Fin E) j) :=
      funext fun j => h ⟨k, hk⟩ (Nat.lt_succ_self k) j
    simp only [scanUpTo]
    rw [ih (Nat.le_of_succ_le hk) fun i hi j => h i (Nat.lt_succ_of_lt hi) j, hrow]

omit [SampleableType R] [DecidableEq B] in
/-- A table with a row `w` spread over `g` at the points `ι j`, `j ∈ L`, is `g` elsewhere. -/
theorem spread_of_not_mem {V : Type} {m n : ℕ} (ι : Fin m → Fin n) (w : Fin m → V)
    (g : Fin n → V) {c : Fin n} :
    ∀ L : List (Fin m), (∀ j ∈ L, ι j ≠ c) → Redraw.spread ι w g L c = g c
  | [], _ => rfl
  | j :: L, h => by
    simp only [Redraw.spread]
    rw [Function.update_of_ne (Ne.symm (h j List.mem_cons_self))]
    exact spread_of_not_mem ι w g L fun j' hj' => h j' (List.mem_cons_of_mem _ hj')

/-- One step of `scanUpTo`: entry `k` read from the row `w` of seeds, after the scan `s` of
    the earlier entries. -/
def scanStep (H : D → Y) (a : A) {N k : ℕ} (hk : k + 1 ≤ E) (s : Option (Fin k → B))
    (w : Fin (N + 1) → R) : Option (Fin (k + 1) → B) :=
  s.bind fun xs =>
    (firstOk (fun y => fresh Dset (seenOf len enc dec H (Nat.le_of_succ_le hk) xs)
        (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) y))
      fun j => f a ⟨k, hk⟩ (w j)).map (Fin.snoc (α := fun _ => B) xs)

/-- Drawing the secrets in order, each until it is accepted, at most `N + 1` times, is
    reading them from a uniform table of candidates drawn up front. -/
theorem prEvent_drawUpTo (H : D → Y) (a : A) (N : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ E) (K : Option (Fin k → B) → ProbComp Prop),
      prEvent (drawUpTo len enc dec Dset f H a N k hk >>= K) =
        prEvent ($ᵗ (Fin (E * (N + 1)) → R) >>= fun r =>
          K (scanUpTo len enc dec Dset H (fun c => f a (Redraw.ent c) (r c)) k hk)) := by
  intro k
  induction k with
  | zero =>
    intro hk K
    simp only [drawUpTo, scanUpTo, pure_bind]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | succ k ih =>
    intro hk K
    have hk' : k ≤ E := Nat.le_of_succ_le hk
    -- The builder: the first `k` entries (a scan by induction), then entry `k`.
    have hL : prEvent (drawUpTo len enc dec Dset f H a N (k + 1) hk >>= K) =
        prEvent ($ᵗ (Fin (E * (N + 1)) → R) >>= fun r => $ᵗ (Fin (N + 1) → R) >>= fun w =>
          K (scanStep len enc dec Dset f H a hk
            (scanUpTo len enc dec Dset H (fun c => f a (Redraw.ent c) (r c)) k hk') w)) := by
      simp only [drawUpTo, bind_assoc]
      rw [ih hk']
      refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
      cases scanUpTo len enc dec Dset H (fun c => f a (Redraw.ent c) (r c)) k hk' with
      | none =>
        simp only [scanStep, Option.bind_none, pure_bind]
        exact (OracleComp.prEvent_bind_const _ _).symm
      | some xs =>
        simp only [scanStep, Option.bind_some, bind_assoc, pure_bind]
        exact untilOk_uniform _ _ N _
    -- The scan: row `k` of the table is an independent uniform row.
    have hι : Function.Injective fun j : Fin (N + 1) => Redraw.idx (⟨k, hk⟩ : Fin E) j :=
      fun j j' h => (Redraw.idx_inj.mp h).2
    have hscan : ∀ (w : Fin (N + 1) → R) (g : Fin (E * (N + 1)) → R),
        scanUpTo len enc dec Dset H (fun c => f a (Redraw.ent c)
            (Redraw.spread (fun j => Redraw.idx ⟨k, hk⟩ j) w g (List.finRange (N + 1)) c))
            (k + 1) hk =
          scanStep len enc dec Dset f H a hk
            (scanUpTo len enc dec Dset H (fun c => f a (Redraw.ent c) (g c)) k hk') w := by
      intro w g
      have hrow : ∀ j, Redraw.spread (fun j => Redraw.idx ⟨k, hk⟩ j) w g
          (List.finRange (N + 1)) (Redraw.idx ⟨k, hk⟩ j) = w j :=
        fun j => Redraw.spread_apply hι w g _ (List.mem_finRange j)
      simp only [scanUpTo]
      rw [scanUpTo_congr len enc dec Dset H (x' := fun c => f a (Redraw.ent c) (g c)) k hk'
        fun i hi j => by
          rw [Redraw.ent_idx, spread_of_not_mem _ w g _ fun j' _ he =>
            absurd (congrArg Fin.val (Redraw.idx_inj.mp he).1) (by simp; omega)]]
      simp only [scanStep, hrow, Redraw.ent_idx]
    have hR : prEvent ($ᵗ (Fin (E * (N + 1)) → R) >>= fun r =>
          K (scanUpTo len enc dec Dset H (fun c => f a (Redraw.ent c) (r c)) (k + 1) hk)) =
        prEvent ($ᵗ (Fin (N + 1) → R) >>= fun w => $ᵗ (Fin (E * (N + 1)) → R) >>= fun r =>
          K (scanStep len enc dec Dset f H a hk
            (scanUpTo len enc dec Dset H (fun c => f a (Redraw.ent c) (r c)) k hk') w)) := by
      rw [Redraw.prEvent_spread (fun j => Redraw.idx ⟨k, hk⟩ j) (List.finRange (N + 1))
        (List.nodup_finRange _)]
      simp only [hscan]
    rw [hL, hR, prEvent_bind_bind_swap]

/-- More fuel, more wins. -/
theorem drawUpTo_mono (H : D → Y) (a : A) (N : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ E) (G : (Fin k → B) → ProbComp Prop),
      prEvent (drawUpTo len enc dec Dset f H a N k hk >>= fun o => o.elim (pure False) G) ≤
        prEvent (drawUpTo len enc dec Dset f H a (N + 1) k hk >>= fun o =>
          o.elim (pure False) G) := by
  intro k
  induction k with
  | zero => intro _ _; exact le_rfl
  | succ k ih =>
    intro hk G
    have hk' : k ≤ E := Nat.le_of_succ_le hk
    -- The event after the builder for `k` entries: entry `k`, then `G`.
    have hstep : ∀ M, prEvent (drawUpTo len enc dec Dset f H a M (k + 1) hk >>= fun o =>
          o.elim (pure False) G) =
        prEvent (drawUpTo len enc dec Dset f H a M k hk' >>= fun o => o.elim (pure False)
          fun xs => untilOk (f a ⟨k, hk⟩ <$> ($ᵗ R))
            (fun x => fresh Dset (seenOf len enc dec H hk' xs)
              (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) x)) M >>= fun ox =>
            ox.elim (pure False) fun x => G (Fin.snoc (α := fun _ => B) xs x)) := by
      intro M
      simp only [drawUpTo, bind_assoc]
      refine CommitReveal.prEvent_bind_congr' _ _ _ fun o => ?_
      cases o with
      | none => simp
      | some xs =>
        simp only [bind_assoc, pure_bind, Option.elim_some]
        exact CommitReveal.prEvent_bind_congr' _ _ _ fun ox => by cases ox <;> rfl
    rw [hstep N, hstep (N + 1)]
    refine le_trans (CommitReveal.prEvent_bind_mono _ _ _ fun o _ => ?_) (ih hk' _)
    cases o with
    | none => exact le_rfl
    | some xs => exact untilOk_mono _ _ _ N

end Unbounded

end Introspection.Malleable.Chain
