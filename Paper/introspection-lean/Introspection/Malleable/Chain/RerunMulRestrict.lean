import Introspection.Malleable.Chain.RerunMulBasic

/-! A whole key built again: from all rounds to the kept one.

    Deterministic facts, for fixed secrets `x`, links `ℓ`, table `g` and tree `a`,
    when the chain values of all rounds below the commitments are distinct (`DLB`).
    Write `k = selRound (topsB len dec x ℓ)`.

    * `inpRun_eq`: the commitments of the key that the builder returns under
      `tableB` are those of round `k` under `tableJ`.
    * `accRun_of_not_allRefused`: if some round has distinct last chain values, the
      key that the builder returns has distinct commitments.
    * `winRound_of_winRun`: a win against the key that the builder returns is a win
      against round `k` under `tableJ`, unless the run against `tableJ` or the
      verification of its output reads a chain point of another round (`BadRun`).
    * `injSel_of_tops`: a round with distinct last chain values has distinct
      commitments under `tableJ`.

    Proofs. `Redraw.comOf_tableB` makes the commitments of all rounds under `tableB`
    the values `topsB`, so the builder keeps round `k`; `Redraw.pkOf_tableB` and
    `Redraw.inpSel_eq` make the commitments of round `k` under `tableB` and under
    `tableJ` the values `topsB len dec x ℓ i k`. `accRun_of_not_allRefused` is then
    `selRound_spec`. `winRound_of_winRun` is the proof of `Redraw.winSel_of_winFull`
    (`Chain/RedrawRestrict.lean`) from its line `generalize ... = J` on, with the
    constant selection `fun _ => k`, `secrets` in place of `oneShot aux f`, and
    without `run_deployed` (the scheme is already `Chain.scheme`): `Redraw.tableB_eq`
    off the hidden points, `Fresh.run_queries_congr`, `Redraw.replies_of_run`,
    `Redraw.walk_congr`, `Redraw.walk_tableB`, `Redraw.walk_tableJ`. `injSel_of_tops`
    is `Redraw.inpSel_eq`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul
open Redraw

variable {B D Y : Type} {E T t L : ℕ} [DecidableEq D] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
  {x : Fin (E * (T + 1)) → B} {ℓ : Fin (E * (T + 1)) → Fin L → Y} {g : D → Y}

/-- With distinct chain values, the key that the builder returns under `tableB` is the
    kept round and its commitments under `tableJ`. -/
theorem rerunKey_tableB (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ) :
    rerunKey len enc dec (tableB len enc dec x ℓ g) x =
      (pick x fun _ => selRound (topsB len dec x ℓ),
        inpSel len enc dec (fun _ => selRound (topsB len dec x ℓ)) x ℓ g) := by
  unfold rerunKey
  rw [comOf_tableB len enc dec hL henc hD, pkOf_tableB len enc dec hL henc hD,
    inpSel_eq len enc dec hL henc hD]

/-- With distinct chain values, the commitments of the key that the builder returns
    under `tableB` are those of the kept round under `tableJ`. -/
theorem inpRun_eq (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ) :
    inpRun len enc dec x ℓ g = inpRound len enc dec x ℓ g :=
  congrArg Prod.snd (rerunKey_tableB len enc dec hL henc hD)

/-- With distinct chain values, if some round has distinct last chain values, the key
    that the builder returns has distinct commitments. -/
theorem accRun_of_not_allRefused (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    (hX : ¬ AllRefused len dec x ℓ) : AccRun len enc dec x ℓ g := by
  unfold AccRun
  rw [inpRun_eq len enc dec hL henc hD]
  unfold inpRound
  rw [inpSel_eq len enc dec hL henc hD]
  exact (selRound_spec _ (not_forall_not.mp hX)).1

/-- With distinct chain values, and no read of a chain point of a round that `J` does
    not select, a win under `tableB` against round `J` is a win under `tableJ J`. -/
theorem winRound_of_wins (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    (J : Fin E → Fin (T + 1)) {a : Tree D Y (Sel E) B t}
    (hB : ¬ BadRound len enc dec secrets allowed adm ht J x ℓ g a)
    (hw : wins (scheme len enc dec secrets allowed adm ht) (tableB len enc dec x ℓ g)
      (pick x J, inpSel len enc dec J x ℓ g) a) :
    WinRound len enc dec secrets allowed adm ht J x ℓ g a := by
  unfold BadRound at hB
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := hw
  have hsB : ∀ (i : Fin t) (nn : Sel E), (scheme len enc dec secrets allowed adm ht).sign
      (tableB len enc dec x ℓ g) (pick x J, inpSel len enc dec J x ℓ g) i nn =
      chainVal (decB dec) x ℓ (idx nn.1 (J nn.1)) (min nn.2 (len nn.1)) := fun _ nn => by
    have h := walk_tableB len enc dec hL henc hD (g := g) nn.1 (J nn.1) (d := 0)
      (m := min nn.2 (len nn.1)) (by omega)
    rw [Nat.zero_add] at h
    exact h
  have hsJ : ∀ (i : Fin t) (nn : Sel E), (scheme len enc dec secrets allowed adm ht).sign
      (tableJ len enc dec J x ℓ g) (pick x J, inpSel len enc dec J x ℓ g) i nn =
      chainVal (decB dec) x ℓ (idx nn.1 (J nn.1)) (min nn.2 (len nn.1)) := fun _ nn => by
    have h := walk_tableJ len enc dec hL henc hD (g := g) J nn.1 (d := 0)
      (m := min nn.2 (len nn.1)) (by omega)
    rw [Nat.zero_add] at h
    exact h
  have hq := Fresh.run_queries_congr (scheme len enc dec secrets allowed adm ht)
    (tableB len enc dec x ℓ g) (tableJ len enc dec J x ℓ g)
    (pick x J, inpSel len enc dec J x ℓ g) (pick x J, inpSel len enc dec J x ℓ g)
    (fun i nn => (hsB i nn).trans (hsJ i nn).symm) a Requests.empty
    fun y hy => tableB_eq len enc dec henc hD J fun hH => hB (Or.inl ⟨y, hy, hH⟩)
  rw [hq.1] at hrun
  have hgood := replies_of_run _ _ _ _ hsJ a Requests.empty
    (fun _ _ _ h => by simp [Requests.empty] at h) hrun
  have hwalk : ∀ c, walk enc dec (tableB len enc dec x ℓ g) (n c).1 (n c).2
      (len (n c).1 - (n c).2) (s c) =
      walk enc dec (tableJ len enc dec J x ℓ g) (n c).1 (n c).2 (len (n c).1 - (n c).2) (s c) :=
    fun c => walk_congr enc dec _ fun j hj => tableB_eq len enc dec henc hD J fun hH =>
      hB (Or.inr ⟨n, s, τ, hrun, _, ⟨c, j, hj, rfl⟩, hH⟩)
  have hval : Valid len enc dec (tableB len enc dec x ℓ g) (inpSel len enc dec J x ℓ g) n s ↔
      Valid len enc dec (tableJ len enc dec J x ℓ g) (inpSel len enc dec J x ℓ g) n s :=
    forall_congr' fun c => and_congr_right' (by rw [hwalk c])
  change (adm n && decide (Valid len enc dec (tableB len enc dec x ℓ g)
    (inpSel len enc dec J x ℓ g) n s)) = true at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  refine ⟨n, s, τ, hrun, ?_, fun hm => hmall ?_⟩
  · change (adm n && decide (Valid len enc dec (tableJ len enc dec J x ℓ g)
      (inpSel len enc dec J x ℓ g) n s)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hver.1, hval.mp hver.2⟩
  · change (adm n && decide (Valid len enc dec (tableJ len enc dec J x ℓ g)
      (inpSel len enc dec J x ℓ g) n s)) = true ∧
        ∀ c, Follows enc dec (tableJ len enc dec J x ℓ g) τ (n c) (s c) at hm
    change (adm n && decide (Valid len enc dec (tableB len enc dec x ℓ g)
      (inpSel len enc dec J x ℓ g) n s)) = true ∧
        ∀ c, Follows enc dec (tableB len enc dec x ℓ g) τ (n c) (s c)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
    refine ⟨⟨hm.1.1, hval.mpr hm.1.2⟩, fun c => ?_⟩
    obtain ⟨i, d', r, hi, hd, hr⟩ := hm.2 c
    have hlt := (hm.1.2 c).1
    have hr' : r = chainVal (decB dec) x ℓ (idx (n c).1 (J (n c).1)) (min d' (len (n c).1)) :=
      hgood i _ r hi
    rw [Nat.min_eq_left (by omega)] at hr'
    subst hr'
    refine ⟨i, d', _, hi, hd, ?_⟩
    rw [← hr, walk_tableB len enc dec hL henc hD (n c).1 (J (n c).1) (d := d')
      (m := (n c).2 - d') (by omega), walk_tableJ len enc dec hL henc hD J (n c).1 (d := d')
      (m := (n c).2 - d') (by omega)]

/-- With distinct chain values, and no read of a chain point of a round that is not
    kept, a win against the key that the builder returns is a win against the kept
    round. -/
theorem winRound_of_winRun (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    {a : Tree D Y (Sel E) B t} (hB : ¬ BadRun len enc dec secrets allowed adm ht x ℓ g a)
    (hw : WinRun len enc dec secrets allowed adm ht x ℓ g a) :
    WinRound len enc dec secrets allowed adm ht (fun _ => selRound (topsB len dec x ℓ)) x ℓ g
      a := by
  unfold WinRun at hw
  rw [rerunKey_tableB len enc dec hL henc hD] at hw
  exact winRound_of_wins len enc dec secrets allowed adm ht hL henc hD _ hB hw

omit [DecidableEq B] in
/-- With distinct chain values, a round with distinct last chain values has distinct
    commitments under `tableJ`. -/
theorem injSel_of_tops (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    {k : Fin (T + 1)} (h : Function.Injective fun i => topsB len dec x ℓ i k) :
    InjSel len enc dec (fun _ => k) x ℓ g := by
  unfold InjSel
  rw [inpSel_eq len enc dec hL henc hD]
  exact h

end RerunMul

end Introspection.Malleable.Chain
