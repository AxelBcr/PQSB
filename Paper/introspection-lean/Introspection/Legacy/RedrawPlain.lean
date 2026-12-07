import Introspection.Malleable.CommitRevealChainRedrawCap

/-! The steps of the first proof of the redraw theorems without alias openings.

    `Redraw.advantage_redraw_le`, `Redraw.advantage_redraw_le_paper` and
    `Redraw.advantage_redraw_cap_le_paper` (`Malleable/CommitRevealChainRedraw.lean`,
    `Malleable/CommitRevealChainRedrawCap.lean`) had their own proofs, which the theorems with
    alias openings copied. They are now the case `Alias.none` of the theorems with alias
    openings, and the steps below, which only those proofs used, are used by nothing. They
    keep their names and statements.

    * `WinFull`, `WinSel`, `WinOne`: the events of the proof (with alias openings: `WinFullA`,
      `WinSelA`, `WinOneA`, `Chain/RedrawBasic.lean`).
    * `winSel_of_winFull`: from all candidates to the selected ones (with alias openings:
      `winSelA_of_winFullA`, `Chain/AliasRestrict.lean`).
    * `advantage_deployed_eq`: the game of the deployed builder is the ideal game of all
      candidates (with alias openings: `advantage_deployedA_eq`, `Chain/RedrawBasic.lean`).
    * `advantage_cap_le`: from the cap `N` to the cap `T` (with alias openings:
      `advantage_capA_le`, `Malleable/CommitRevealChainRedrawCap.lean`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

/-! ## The events (from `Chain/RedrawBasic.lean`) -/

section events
variable {A R B D Y : Type} {E T t L : ℕ} [SampleableType R]
  [DecidableEq D] (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (Dset : Finset B) [DecidableEq B] (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The adversary wins against the deployed key in the ideal game. -/
noncomputable def WinFull (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  wins (deployed (T := T) len enc dec Dset aux f allowed adm ht) (tableB len enc dec x ℓ g)
    (deployedKey len enc dec Dset (tableB len enc dec x ℓ g) x) a

/-- The adversary wins against the candidates selected by `J`, under `tableJ J`:
    the event of the ideal game of the key drawn once, at `pick x J`, `pick ℓ J`. -/
def WinSel (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  wins (scheme len enc dec (oneShot aux f) allowed adm ht) (tableJ len enc dec J x ℓ g)
    (pick x J, inpSel len enc dec J x ℓ g) a

end events

/-! ## The event of a key drawn once (from `Malleable/CommitRevealChainRedraw.lean`) -/

section one
variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The event of the ideal game of a key drawn once: a win with distinct commitments. -/
def WinOne (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) :
    Prop :=
  wins (scheme len enc dec (oneShot aux f) allowed adm ht) (table len enc dec x ℓ g)
      (x, pkOf len enc dec (table len enc dec x ℓ g) x) a ∧
    Function.Injective (pkOf len enc dec (table len enc dec x ℓ g) x)

end one

/-! ## From all candidates to the selected ones (from `Chain/RedrawRestrict.lean`) -/

section restrict
variable {A R B D Y : Type} {E T t L : ℕ}
  [DecidableEq D] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
  {x : Fin (E * (T + 1)) → B} {ℓ : Fin (E * (T + 1)) → Fin L → Y} {g : D → Y}

/-- With distinct chain values, and no read of a chain point of a candidate that is not
    selected, a win against the deployed key is a win against the selected candidates. -/
theorem winSel_of_winFull (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    {a : Tree D Y (Sel E) B t} (hB : ¬ BadT len enc dec Dset aux f allowed adm ht x ℓ g a)
    (hw : WinFull len enc dec Dset aux f allowed adm ht x ℓ g a) :
    WinSel len enc dec aux f allowed adm ht (sel Dset (topsB len dec x ℓ)) x ℓ g a := by
  unfold WinFull at hw
  rw [deployedKey_eq len enc dec Dset hL henc hD] at hw
  unfold BadT BadJ at hB
  generalize sel Dset (topsB len dec x ℓ) = J at hw hB ⊢
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := hw
  rw [run_deployed] at hrun
  have hsB : ∀ (i : Fin t) (nn : Sel E), (scheme len enc dec (oneShot aux f) allowed adm ht).sign
      (tableB len enc dec x ℓ g) (pick x J, inpSel len enc dec J x ℓ g) i nn =
      chainVal (decB dec) x ℓ (idx nn.1 (J nn.1)) (min nn.2 (len nn.1)) := fun _ nn => by
    have h := walk_tableB len enc dec hL henc hD (g := g) nn.1 (J nn.1) (d := 0)
      (m := min nn.2 (len nn.1)) (by omega)
    rw [Nat.zero_add] at h
    exact h
  have hsJ : ∀ (i : Fin t) (nn : Sel E), (scheme len enc dec (oneShot aux f) allowed adm ht).sign
      (tableJ len enc dec J x ℓ g) (pick x J, inpSel len enc dec J x ℓ g) i nn =
      chainVal (decB dec) x ℓ (idx nn.1 (J nn.1)) (min nn.2 (len nn.1)) := fun _ nn => by
    have h := walk_tableJ len enc dec hL henc hD (g := g) J nn.1 (d := 0)
      (m := min nn.2 (len nn.1)) (by omega)
    rw [Nat.zero_add] at h
    exact h
  have hq := Fresh.run_queries_congr (scheme len enc dec (oneShot aux f) allowed adm ht)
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

end restrict

/-! ## The ideal game of all candidates (formerly `Chain/RedrawIdeal`) -/

section ideal
variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The game of Definition 4 against the deployed builder is the ideal game of all
    candidates. -/
theorem advantage_deployed_eq (hL : ∀ e, len e ≤ L)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployed (T := T) len enc dec Dset aux f allowed adm ht) adv =
      Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
        WinFull len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have hk : ∀ H : D → Y, (deployed (T := T) len enc dec Dset aux f allowed adm ht).keygen H =
      (do let x ← bigSecrets (T := T) aux f; return deployedKey len enc dec Dset H x) :=
    fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (deployed (T := T) len enc dec Dset aux f allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [advantage, experiment, bigGame, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
  exact Program.key (lenB len) (encB enc) (decB dec) (fun k => hL (ent k)) x
    (List.finRange _) (List.nodup_finRange _) (fun H =>
      (fun a => wins (deployed (T := T) len enc dec Dset aux f allowed adm ht) H
        (deployedKey len enc dec Dset H x) a) <$> adv (deployedKey len enc dec Dset H x).2)

end ideal

/-! ## Every cap on the draws (from `Malleable/CommitRevealChainRedrawCap.lean`) -/

section cap
variable {A R B D Y : Type} {E T N t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

omit [Fintype Y] in
/-- The advantage against the builder with `N + 1` draws per secret is at most the
    advantage against the builder with `T + 1` draws, plus the probability that the
    first `T + 1` candidates of some entry are all refused under a uniform oracle. -/
theorem advantage_cap_le (hTN : T ≤ N) (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployed (T := N) len enc dec Dset aux f allowed adm ht) adv ≤
      advantage (deployed (T := T) len enc dec Dset aux f allowed adm ht) adv +
        Pr{let H ← $ᵗ (D → Y); let x ← bigSecrets (T := T) aux f}[
          Exhausted Dset (comOf len enc dec H x)] := by
  rw [advantage_deployed_form len enc dec Dset aux f allowed adm ht (T := N),
    advantage_deployed_form len enc dec Dset aux f allowed adm ht (T := T)]
  refine Lemmas.prEvent_bind_le_add _ _ _ _ fun H => ?_
  exact prEvent_key_cap_le len enc dec Dset aux f hTN H fun k =>
    (fun a => wins (scheme len enc dec (oneShot aux f) allowed adm ht) H k a) <$> adv k.2

end cap

end Redraw

end Introspection.Malleable.Chain
