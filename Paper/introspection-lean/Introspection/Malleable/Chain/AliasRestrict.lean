import Introspection.Malleable.Chain.RedrawRestrict

/-! Secrets drawn again, with alias openings: from all candidates to the selected ones.

    `winSelA_of_winFullA` is `winSel_of_winFull` (`Legacy/RedrawPlain.lean`) for
    `schemeA`: with distinct chain values of the candidates below the commitments, a win
    against the deployed key under `tableB` is a win against the selected candidates under
    `tableJ J`, unless the run against `tableJ J` or the verification of its output reads a
    chain point of a candidate that is not selected (`BadT`), or an alias point of its
    output is such a chain point (`AliasHidT`).

    Proof. As for `winSel_of_winFull`: the oracles `tableB` and `tableJ J` agree at every
    point that is not `Hidden J` (`tableB_eq`); the two keys, the signing and the runs are
    equal, and the walks of the regular openings are equal. The new case is validity of an
    alias opening: the point `al.enc e (s c)` is not `Hidden` (`hH`, with `mem_aliasPts`),
    so both oracles answer it alike, and `AliasOpen` holds under one oracle exactly when
    it holds under the other. The variants (`Follows`) only use depths up to the chain
    length, the commitment included, where `walk_tableB` and `walk_tableJ` still apply. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [DecidableEq D] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (al : Alias E B D Y) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
  {x : Fin (E * (T + 1)) → B} {ℓ : Fin (E * (T + 1)) → Fin L → Y} {g : D → Y}

/-- With distinct chain values, and no read of a chain point of a candidate that is not
    selected, a win against the deployed key is a win against the selected candidates,
    alias openings allowed. -/
theorem winSelA_of_winFullA (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    {a : Tree D Y (Sel E) B t}
    (hB : ¬ BadT len enc dec Dset aux f allowed adm ht x ℓ g a)
    (hH : ¬ AliasHidT len enc dec al Dset aux f allowed adm ht x ℓ g a)
    (hw : WinFullA len enc dec al Dset aux f allowed adm ht x ℓ g a) :
    WinSelA len enc dec al aux f allowed adm ht (sel Dset (topsB len dec x ℓ)) x ℓ g a := by
  unfold WinFullA at hw
  rw [deployedKey_eq len enc dec Dset hL henc hD] at hw
  unfold BadT BadJ at hB
  unfold AliasHidT AliasHidJ at hH
  generalize sel Dset (topsB len dec x ℓ) = J at hw hB hH ⊢
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := hw
  rw [run_deployedA] at hrun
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
    fun y hy => tableB_eq len enc dec henc hD J fun hHid => hB (Or.inl ⟨y, hy, hHid⟩)
  rw [hq.1] at hrun
  have hgood := replies_of_run _ _ _ _ hsJ a Requests.empty
    (fun _ _ _ h => by simp [Requests.empty] at h) hrun
  have hwalk : ∀ c, walk enc dec (tableB len enc dec x ℓ g) (n c).1 (n c).2
      (len (n c).1 - (n c).2) (s c) =
      walk enc dec (tableJ len enc dec J x ℓ g) (n c).1 (n c).2 (len (n c).1 - (n c).2) (s c) :=
    fun c => walk_congr enc dec _ fun j hj => tableB_eq len enc dec henc hD J fun hHid =>
      hB (Or.inr ⟨n, s, τ, hrun, _, ⟨c, j, hj, rfl⟩, hHid⟩)
  have halias : ∀ c, (n c).2 = len (n c).1 → al.has (n c).1 = true →
      tableB len enc dec x ℓ g (al.enc (n c).1 (s c)) =
        tableJ len enc dec J x ℓ g (al.enc (n c).1 (s c)) :=
    fun c h1 h2 => tableB_eq len enc dec henc hD J fun hHid =>
      hH ⟨n, s, τ, hrun, _, (mem_aliasPts len al).mpr ⟨c, h1, h2, rfl⟩, hHid⟩
  have hval : ValidA len enc dec al (tableB len enc dec x ℓ g) (inpSel len enc dec J x ℓ g) n s ↔
      ValidA len enc dec al (tableJ len enc dec J x ℓ g) (inpSel len enc dec J x ℓ g) n s :=
    forall_congr' fun c => or_congr (and_congr_right' (by rw [hwalk c]))
      (and_congr_right fun h1 => and_congr_right fun h2 => by rw [halias c h1 h2])
  change (adm n && decide (ValidA len enc dec al (tableB len enc dec x ℓ g)
    (inpSel len enc dec J x ℓ g) n s)) = true at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  refine ⟨n, s, τ, (run_schemeA len enc dec al (oneShot aux f) allowed adm ht _ _ a _).trans hrun,
    ?_, fun hm => hmall ?_⟩
  · change (adm n && decide (ValidA len enc dec al (tableJ len enc dec J x ℓ g)
      (inpSel len enc dec J x ℓ g) n s)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hver.1, hval.mp hver.2⟩
  · change (adm n && decide (ValidA len enc dec al (tableJ len enc dec J x ℓ g)
      (inpSel len enc dec J x ℓ g) n s)) = true ∧
        ∀ c, Follows enc dec (tableJ len enc dec J x ℓ g) τ (n c) (s c) at hm
    change (adm n && decide (ValidA len enc dec al (tableB len enc dec x ℓ g)
      (inpSel len enc dec J x ℓ g) n s)) = true ∧
        ∀ c, Follows enc dec (tableB len enc dec x ℓ g) τ (n c) (s c)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
    refine ⟨⟨hm.1.1, hval.mpr hm.1.2⟩, fun c => ?_⟩
    obtain ⟨i, d', r, hi, hd, hr⟩ := hm.2 c
    have hle : (n c).2 ≤ len (n c).1 := by
      rcases hm.1.2 c with h | h
      · exact h.1.le
      · exact h.1.le
    have hr' : r = chainVal (decB dec) x ℓ (idx (n c).1 (J (n c).1)) (min d' (len (n c).1)) :=
      hgood i _ r hi
    rw [Nat.min_eq_left (by omega)] at hr'
    subst hr'
    refine ⟨i, d', _, hi, hd, ?_⟩
    rw [← hr, walk_tableB len enc dec hL henc hD (n c).1 (J (n c).1) (d := d')
      (m := (n c).2 - d') (by omega), walk_tableJ len enc dec hL henc hD J (n c).1 (d := d')
      (m := (n c).2 - d') (by omega)]

end Redraw

end Introspection.Malleable.Chain
