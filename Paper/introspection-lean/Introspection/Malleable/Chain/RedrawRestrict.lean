import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: from all candidates to the selected ones.

    Deterministic facts, for fixed candidates `x`, links `ℓ`, table `g` and tree
    `a`, when the chain values of all candidates below the commitments are distinct
    (`DLB`). Write `J = sel Dset (topsB len dec x ℓ)`.

    * `inpDep_eq`: the deployed public key under `tableB` is the selected
      commitments under `tableJ J`.
    * `winSel_of_winFull`: a win against the deployed key under `tableB` is a win
      against the selected candidates under `tableJ J`, unless the run against
      `tableJ J` or the verification of its output reads a chain point of a
      candidate that is not selected (`BadT`).
    * `injSel_of_accepts`: a selection `J'` that is a run of the builder for the
      commitments `topsB` has pairwise distinct commitments under `tableJ J'`.

    Proofs. A candidate walks the chain of its entry (`walk_big`), and the chain
    values of `pick x J`, `pick ℓ J` are those of the selected candidates
    (`chainVal_pick`). Hence `DLB` gives `DistinctLow` for
    `pick x J`, `pick ℓ J` (`dl_pick`), and `walk_table` (with `henc`, `hL`) makes
    both `comOf (tableB ...) x` and the commitments under `tableJ J` the values
    `topsB` (`comOf_tableB`, `inpSel_eq`).
    * `inpDep_eq`: `deployedKey` selects with `comOf (tableB ...) x = topsB len dec x ℓ`
      (`deployedKey_eq`).
    * `winSel_of_winFull`: `tableB` and `tableJ J` agree at every point that is not
      `Hidden J` (`tableB_eq`): a chain point of a selected candidate answers with
      its link in both (`table_chainVal`, distinct values and `henc`), any other
      point that is not a chain point of a refused candidate with `g`. The two keys
      are equal, and signing walks the selected chains below the commitments, the
      same in both (`walk_tableB`, `walk_tableJ`). Outside `BadT` the run against
      `tableJ J` queries no hidden point, so the two runs are equal
      (`Fresh.run_queries_congr`), and the verification walks of the output read no
      hidden point, so `verify` agrees (`walk_congr`). A variant under `tableJ J` is
      valid, so its depths are below the chain lengths, and its openings follow from
      the replies by walking selected chains below the commitments (the replies are
      chain values, `replies_of_run`), the same under `tableB`: not a variant under
      `tableB` gives not a variant under `tableJ J`.
    * `injSel_of_accepts`: the commitments under `tableJ J'` are
      `topsB len dec x ℓ i (J' i)`; `Accepts` says the kept commitment of entry `i`
      differs from those of every earlier entry. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [DecidableEq D] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
  {x : Fin (E * (T + 1)) → B} {ℓ : Fin (E * (T + 1)) → Fin L → Y} {g : D → Y}

/-! ## Runs -/

/-- When signing answers `c` of the selection, every reply of a run is `c` of its
    selection. -/
theorem replies_of_run {X V K P N S : Type} (sch : Scheme X V K P N S t) (H : X → V) (k : K)
    (c : N → S) (hsign : ∀ i n, sch.sign H k i n = c n) (a : Tree X V N S t)
    (τ : Requests N S t) (hτ : ∀ i nn r, τ i = some (nn, r) → r = c nn)
    {n : Fin t → N} {s : Fin t → S} {τ' : Requests N S t}
    (hrun : run sch H k a τ = some (n, s, τ')) : ∀ i nn r, τ' i = some (nn, r) → r = c nn := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨_, _, rfl⟩ := hrun
    exact hτ
  | query y next ih => exact ih _ _ hτ hrun
  | request i n' next ih =>
    simp only [run] at hrun
    by_cases hc : ((τ i).isNone && sch.allowed τ.asked i n') = true
    · simp only [hc, ↓reduceIte] at hrun
      refine ih _ _ ?_ hrun
      intro j nn r hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact hsign _ _
      · rw [Function.update_of_ne hji] at hj
        exact hτ j nn r hj
    · simp only [hc] at hrun
      cases hrun

omit [DecidableEq D] in
/-- The deployed scheme runs as the chain scheme. -/
theorem run_deployed (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t)
    (τ : Requests (Sel E) B t) :
    run (deployed (T := T) len enc dec Dset aux f allowed adm ht) H k a τ =
      run (scheme len enc dec (oneShot aux f) allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

omit [DecidableEq D] [DecidableEq B] in
/-- Two oracles that agree at the points of a walk give the same walk. -/
theorem walk_congr {H H' : D → Y} {e : Fin E} {d : ℕ} {b : B} : ∀ m : ℕ,
    (∀ j < m, H (enc e (d + j) (walk enc dec H' e d j b)) =
      H' (enc e (d + j) (walk enc dec H' e d j b))) →
    walk enc dec H e d m b = walk enc dec H' e d m b
  | 0, _ => rfl
  | m + 1, h => by
    rw [walk_succ, walk_succ, walk_congr m fun j hj => h j (by omega), h m (by omega)]

/-! ## Candidates -/

/-- Every candidate is `idx i j` for some entry `i` and index `j`. -/
theorem exists_idx (k : Fin (E * (T + 1))) : ∃ i j, idx i j = k :=
  ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, finProdFinEquiv.apply_symm_apply k⟩

omit [DecidableEq D] [DecidableEq B] in
/-- A candidate encodes as its entry. -/
theorem encB_idx (i : Fin E) (j : Fin (T + 1)) : encB enc (idx i j) = enc i := by
  show enc (ent (idx i j)) = enc i
  rw [ent_idx]

omit [DecidableEq D] [DecidableEq B] in
/-- The encodings of the candidates determine their input. -/
theorem encB_inj (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') :
    ∀ (k : Fin (E * (T + 1))) d b (k' : Fin (E * (T + 1))) d' b',
      encB enc k d b = encB enc k' d' b' → b = b' :=
  fun _ _ _ _ _ _ h => henc _ _ _ _ _ _ h

omit [DecidableEq B] in
/-- Distinct chain values of all candidates give distinct chain values of the
    selected ones. -/
theorem dl_pick (hD : DLB len dec x ℓ) (J : Fin E → Fin (T + 1)) :
    DistinctLow len dec (pick x J) (pick ℓ J) := by
  intro e k e' k' hk hk' h
  rw [chainVal_pick, chainVal_pick] at h
  have h' := hD _ _ _ _ (by simpa [lenB] using hk) (by simpa [lenB] using hk') h
  rw [idx_inj] at h'
  exact ⟨h'.1.1, h'.2⟩

omit [DecidableEq B] in
/-- Walking `tableB` from a chain value of a candidate follows its chain. -/
theorem walk_tableB (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    (i : Fin E) (j : Fin (T + 1)) {d m : ℕ} (h : d + m ≤ len i) :
    walk enc dec (tableB len enc dec x ℓ g) i d m (chainVal (decB dec) x ℓ (idx i j) d) =
      chainVal (decB dec) x ℓ (idx i j) (d + m) := by
  have hw := walk_table (lenB len) (decB dec) (encB_inj enc henc) hD (fun _ => hL _) g
    (e := idx i j) (d := d) (j := m) (by simpa [lenB] using h)
  rw [walk_big, ent_idx] at hw
  exact hw

omit [DecidableEq B] in
/-- Walking `tableJ J` from a chain value of a selected candidate follows its chain. -/
theorem walk_tableJ (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    (J : Fin E → Fin (T + 1)) (i : Fin E) {d m : ℕ} (h : d + m ≤ len i) :
    walk enc dec (tableJ len enc dec J x ℓ g) i d m (chainVal (decB dec) x ℓ (idx i (J i)) d) =
      chainVal (decB dec) x ℓ (idx i (J i)) (d + m) := by
  have hw := walk_table len dec henc (dl_pick len dec hD J) hL g (e := i) (d := d) (j := m) h
  simp only [chainVal_pick] at hw
  exact hw

omit [DecidableEq B] in
/-- The commitments of the candidates under `tableB` are their last chain values. -/
theorem comOf_tableB (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ) :
    comOf len enc dec (tableB len enc dec x ℓ g) x = topsB len dec x ℓ := by
  funext i j
  have hw := walk_tableB len enc dec hL henc hD (g := g) i j (d := 0) (m := len i) (by omega)
  rw [Nat.zero_add] at hw
  exact hw

omit [DecidableEq B] in
/-- The commitments of the selected candidates under `tableB`. -/
theorem pkOf_tableB (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    (J : Fin E → Fin (T + 1)) :
    pkOf len enc dec (tableB len enc dec x ℓ g) (pick x J) =
      fun i => topsB len dec x ℓ i (J i) :=
  funext fun i => congrFun (congrFun (comOf_tableB len enc dec hL henc hD) i) (J i)

omit [DecidableEq B] in
/-- The commitments of the selected candidates under `tableJ J`. -/
theorem inpSel_eq (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    (J : Fin E → Fin (T + 1)) :
    inpSel len enc dec J x ℓ g = fun i => topsB len dec x ℓ i (J i) :=
  funext fun i => (congrFun (pkOf_table len dec henc (dl_pick len dec hD J) hL g) i).trans
    (chainVal_pick dec x ℓ J i (len i))

/-- The deployed key under `tableB` is the selected candidates and their commitments
    under `tableJ`. -/
theorem deployedKey_eq (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ) :
    deployedKey len enc dec Dset (tableB len enc dec x ℓ g) x =
      (pick x (sel Dset (topsB len dec x ℓ)),
        inpSel len enc dec (sel Dset (topsB len dec x ℓ)) x ℓ g) := by
  unfold deployedKey
  rw [comOf_tableB len enc dec hL henc hD, pkOf_tableB len enc dec hL henc hD,
    inpSel_eq len enc dec hL henc hD]

omit [DecidableEq B] in
/-- Off the chain points of the candidates that `J` does not select, `tableB` and
    `tableJ J` agree. -/
theorem tableB_eq (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hD : DLB len dec x ℓ) (J : Fin E → Fin (T + 1)) {y : D}
    (hy : ¬ Hidden len enc dec J x ℓ y) :
    tableB len enc dec x ℓ g y = tableJ len enc dec J x ℓ g y := by
  by_cases hp : Programmed (lenB len) (encB enc) (decB dec) x ℓ y
  · obtain ⟨k, d, hd, hdL, rfl⟩ := hp
    obtain ⟨i, j, rfl⟩ := exists_idx k
    have hd' : d < len i := by simpa [lenB] using hd
    by_cases hj : j = J i
    · subst hj
      have hB := table_chainVal (lenB len) (decB dec) (encB_inj enc henc) hD g hd hdL
      have hJ := table_chainVal len dec henc (dl_pick len dec hD J) g hd' hdL
      rw [encB_idx] at hB ⊢
      rw [chainVal_pick] at hJ
      exact hB.trans hJ.symm
    · exact (hy ⟨i, j, d, hj, hd', by rw [encB_idx]⟩).elim
  · have hp' : ¬ Programmed len enc dec (pick x J) (pick ℓ J) y := by
      rintro ⟨i, d, hd, hdL, rfl⟩
      exact hp ⟨idx i (J i), d, by simpa [lenB] using hd, hdL, by rw [encB_idx, chainVal_pick]⟩
    exact (table_of_not_programmed (lenB len) (encB enc) (decB dec) x ℓ g hp).trans
      (table_of_not_programmed len enc dec (pick x J) (pick ℓ J) g hp').symm

/-! ## The slice lemmas -/

/-- With distinct chain values, the deployed public key under `tableB` is the
    selected commitments under `tableJ`. -/
theorem inpDep_eq (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ) :
    inpDep len enc dec Dset x ℓ g = inpJ len enc dec Dset x ℓ g := by
  unfold inpDep inpJ
  rw [deployedKey_eq len enc dec Dset hL henc hD]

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

omit [DecidableEq B] in
/-- With distinct chain values, a run of the builder has distinct commitments. -/
theorem injSel_of_accepts (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (hD : DLB len dec x ℓ)
    {J : Fin E → Fin (T + 1)} (hA : Accepts Dset (topsB len dec x ℓ) J) :
    InjSel len enc dec J x ℓ g := by
  unfold InjSel
  rw [inpSel_eq len enc dec hL henc hD J]
  intro i i' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hA.2 i' (Or.inr ⟨i, hlt, h.symm⟩)
  · exact hA.2 i (Or.inr ⟨i', hlt, h⟩)

end Redraw

end Introspection.Malleable.Chain
