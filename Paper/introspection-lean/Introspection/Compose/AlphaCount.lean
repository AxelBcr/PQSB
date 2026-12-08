import Introspection.Compose.AlphaBasic

/-! The forgery bound of the pinned lock as a probability over the digests (slice C).

    `prob_pinned_le`: for uniform 256-bit digests `w` (`Digests h`), the probability that some
    arrangement `f` of the disclosure `(G, Tg)` passes the relaxed predicate at every position,
    at the digests `zOf w` modulo `q` and with the other hash types' digests of `w`, is at most
    `arrNum A D / q^(h+1) + (h + 1) modBias` with `A` the number of arrangements:
    `pqsb-lean`'s `pinned_secp`, which counts the digest vectors `z : Fin (h + 1) → ZMod q`
    for fixed other digests, and the bias of reducing a 256-bit digest modulo `q`.

    Proof. `splitDig` splits `Digests h` (an `Equiv`) into the column `z` at `v = 1` and the
    other columns `u`. `RelaxedAccepts` reads its `y0, y1` only off `v = 1`
    (`relaxed_congr`; `_root_.PQSB.dig`: `dig y 1 z = z`), so for fixed `u` the event is a
    membership of the residues of `z` in the set `S` of `pinned_secp` (`inner_le`), with
    `|S| ≤ arrNum A D`. `prEvent_mono` splits it into `∃ j, q ≤ z_j` and `z` below `q` with
    residues in `S`. The first has probability at most `(h + 1) (2^256 - q) / 2^256` (the
    union bound `prEvent_exists_finset_le_card_mul` over the coordinates, each a uniform
    `Fin 2^256` by `pr_coord_ge_le`). The second is a count (`count_le`): below `q` the
    reduction is injective (`ZMod.natCast_eq_natCast_iff'`), so at most `|S|` vectors out of
    `2^(256 (h + 1)) ≥ q^(h + 1)`. `prEvent_uniformSample_prod_le_of_forall_snd` then
    averages over `u`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-! ### Splitting the digests into the `SIGHASH_ALL` column and the others -/

/-- The digests with the column `v = 1` equal to `z` and the other columns `u`. -/
private def mergeDig {h : ℕ} (z : Fin (h + 1) → Fin (2 ^ 256))
    (u : Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) : Digests h :=
  fun j v => if hv : v = 1 then z j else u j ⟨v, hv⟩

private theorem mergeDig_one {h : ℕ} (z : Fin (h + 1) → Fin (2 ^ 256))
    (u : Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) (j : Fin (h + 1)) :
    mergeDig z u j 1 = z j := by
  simp [mergeDig]

private theorem mergeDig_ne {h : ℕ} (z : Fin (h + 1) → Fin (2 ^ 256))
    (u : Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) (j : Fin (h + 1))
    {v : Fin 256} (hv : v ≠ 1) : mergeDig z u j v = u j ⟨v, hv⟩ := by
  simp [mergeDig, hv]

private theorem mergeDig_split {h : ℕ} (w : Digests h) :
    mergeDig (fun j => w j 1) (fun j v => w j v.1) = w := by
  funext j v
  by_cases hv : v = 1
  · subst hv
    simp [mergeDig]
  · simp [mergeDig, hv]

/-- A table of digests is its column `v = 1` and its other columns. -/
private def splitDig (h : ℕ) : Digests h ≃ (Fin (h + 1) → Fin (2 ^ 256)) ×
    (Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) where
  toFun w := (fun j => w j 1, fun j v => w j v.1)
  invFun y := mergeDig y.1 y.2
  left_inv w := mergeDig_split w
  right_inv y := by
    obtain ⟨z, u⟩ := y
    refine Prod.ext (funext fun j => mergeDig_one z u j) (funext fun j => funext fun v => ?_)
    exact mergeDig_ne z u j v.2

private theorem zOf_mergeDig {h : ℕ} (z : Fin (h + 1) → Fin (2 ^ 256))
    (u : Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) (j : Fin (h + 1)) :
    zOf (mergeDig z u) j = ((z j : ℕ) : ZMod qS) := by
  simp [zOf, digAt, mergeDig_one]

private theorem digAt_mergeDig_ne {h : ℕ} (z z' : Fin (h + 1) → Fin (2 ^ 256))
    (u : Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) (j : Fin (h + 1))
    {v : Fin 256} (hv : v ≠ 1) : digAt (mergeDig z u) j v = digAt (mergeDig z' u) j v := by
  simp [digAt, mergeDig_ne _ _ _ hv]

/-- `RelaxedAccepts` reads its fixed digests `y0, y1` only off the byte `v = 1`. -/
private theorem relaxed_congr (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (D : ℕ) (s : ZMod qS)
    {y0 y1 y0' y1' : Fin 256 → ZMod qS} (h0 : ∀ v, v ≠ 1 → y0 v = y0' v)
    (h1 : ∀ v, v ≠ 1 → y1 v = y1' v) (z0 z1 : ZMod qS) :
    _root_.PQSB.RelaxedAccepts C D s y0 y1 z0 z1 ↔
      _root_.PQSB.RelaxedAccepts C D s y0' y1' z0 z1 := by
  have e : ∀ y y' : Fin 256 → ZMod qS, (∀ v, v ≠ 1 → y v = y' v) → ∀ v z,
      _root_.PQSB.dig y v z = _root_.PQSB.dig y' v z := fun y y' hy v z => by
    unfold _root_.PQSB.dig
    split_ifs with hv
    · rfl
    · exact hy v hv
  simp only [_root_.PQSB.RelaxedAccepts, e y0 y0' h0, e y1 y1' h1]

/-- The event of `prob_pinned_le` at the digests `w`. -/
private def PinEv (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (N p h : ℕ) (D : Fin h → ℕ) (s : Fin N → ZMod qS)
    (G Tg : Finset (Fin N)) (w : Digests h) : Prop :=
  ∃ f : Fin h → Fin N, _root_.PQSB.IsArrangement N p G Tg f ∧
    ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s (f i)) (digAt w i.succ) (digAt w i.castSucc)
      (zOf w i.succ) (zOf w i.castSucc)

/-! ### Counting -/

/-- A uniform residue class of `Fin n` is at least `q` with probability at most `(n - q) / n`. -/
private theorem pr_ge_le (n q : ℕ) [NeZero n] :
    Pr{let x ← $ᵗ (Fin n)}[q ≤ (x : ℕ)] ≤ ((n - q : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  calc _ ≤ (Finset.Ico q n).card :=
        Finset.card_le_card_of_injOn (fun x : Fin n => (x : ℕ)) (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
          simp [hx, x.2]) Fin.val_injective.injOn
    _ = n - q := Nat.card_Ico q n

/-- One coordinate of a uniform digest vector is at least `q` with probability `modBias`. -/
private theorem pr_coord_ge_le (h : ℕ) (j : Fin (h + 1)) :
    Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[qS ≤ (z j : ℕ)] ≤ modBias := by
  have e1 := SampleableType.prEvent_uniformSample_equiv
    (Equiv.funSplitAt j (Fin (2 ^ 256))) (fun a => qS ≤ (a.1 : ℕ))
  have e2 := SampleableType.prEvent_uniformSample_fst (β := {i // i ≠ j} → Fin (2 ^ 256))
    (fun x : Fin (2 ^ 256) => qS ≤ (x : ℕ))
  refine le_of_eq_of_le e1 ?_
  rw [e2]
  refine (pr_ge_le (2 ^ 256) qS).trans (le_of_eq ?_)
  unfold modBias
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-- The digest vectors below `q` whose residues lie in `S` have probability at most
    `|S| / 2^(256 (h + 1))`. -/
private theorem count_le {h : ℕ} (S : Finset (Fin (h + 1) → ZMod qS)) :
    Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[(∀ j, (z j : ℕ) < qS) ∧
        (fun j => ((z j : ℕ) : ZMod qS)) ∈ S] ≤
      (S.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ^ (h + 1) := by
  classical
  have hcard : ((Fintype.card (Fin (h + 1) → Fin (2 ^ 256)) : ℕ) : ℝ≥0∞) =
      (2 ^ 256 : ℝ≥0∞) ^ (h + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [SampleableType.prEvent_uniformSample, hcard]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun z j => ((z j : ℕ) : ZMod qS)) (fun z hz => ?_) ?_)) _
  · exact (Finset.mem_filter.mp hz).2.2
  · intro z hz z' hz' hzz
    have h1 := (Finset.mem_filter.mp hz).2.1
    have h2 := (Finset.mem_filter.mp hz').2.1
    funext j
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrFun hzz j)
    rw [Nat.mod_eq_of_lt (h1 j), Nat.mod_eq_of_lt (h2 j)] at h3
    exact Fin.ext h3

/-- The bound for fixed values `u` of the digests of the bytes other than `SIGHASH_ALL`. -/
private theorem inner_le (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) {N p h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod qS) (G Tg : Finset (Fin N))
    (u : Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) :
    Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[PinEv hq C N p h D s G Tg (mergeDig z u)] ≤
      (_root_.PQSB.arrNum (_root_.PQSB.arrangementCount N p h G Tg) D : ℝ≥0∞) /
        (qS : ℝ≥0∞) ^ (h + 1) + ((h + 1 : ℕ) : ℝ≥0∞) * modBias := by
  classical
  let ybar : Fin (h + 1) → Fin 256 → ZMod qS := digAt (mergeDig (fun _ => 0) u)
  have hSc := _root_.PQSB.pinned_secp (p := p) C hr hc D hD s (fun i => ybar i.succ)
    (fun i => ybar i.castSucc) G Tg
  obtain ⟨S, hmem, hcard⟩ : ∃ S : Finset (Fin (h + 1) → ZMod qS),
      (∀ zz, zz ∈ S ↔ ∃ f : Fin h → Fin N, _root_.PQSB.IsArrangement N p G Tg f ∧ ∀ i,
        _root_.PQSB.RelaxedAccepts C (D i) (s (f i)) (ybar i.succ) (ybar i.castSucc)
          (zz i.succ) (zz i.castSucc)) ∧
      S.card ≤ _root_.PQSB.arrNum (_root_.PQSB.arrangementCount N p h G Tg) D := by
    refine ⟨_, fun zz => ?_, hSc⟩
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have hev : ∀ z, PinEv hq C N p h D s G Tg (mergeDig z u) ↔
      (fun j => ((z j : ℕ) : ZMod qS)) ∈ S := by
    intro z
    rw [hmem]
    refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun i => ?_
    rw [zOf_mergeDig, zOf_mergeDig]
    exact relaxed_congr hq C (D i) (s (f i)) (fun v hv => digAt_mergeDig_ne z _ u _ hv)
      (fun v hv => digAt_mergeDig_ne z _ u _ hv) _ _
  have hbad : Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[
      ∃ j ∈ (Finset.univ : Finset (Fin (h + 1))), qS ≤ (z j : ℕ)] ≤
      ((h + 1 : ℕ) : ℝ≥0∞) * modBias := by
    refine (prEvent_exists_finset_le_card_mul Finset.univ ($ᵗ (Fin (h + 1) → Fin (2 ^ 256)))
      (fun j z => qS ≤ (z j : ℕ)) (fun j _ => pr_coord_ge_le h j)).trans ?_
    simp
  have hq2 : (qS : ℝ≥0∞) ^ (h + 1) ≤ (2 ^ 256 : ℝ≥0∞) ^ (h + 1) := by
    gcongr
    exact_mod_cast _root_.PQSB.secpQ_range.2.le
  calc Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[PinEv hq C N p h D s G Tg (mergeDig z u)]
      ≤ Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[
          (∃ j ∈ (Finset.univ : Finset (Fin (h + 1))), qS ≤ (z j : ℕ)) ∨
            ((∀ j, (z j : ℕ) < qS) ∧ (fun j => ((z j : ℕ) : ZMod qS)) ∈ S)] := by
        refine prEvent_mono _ _ _ fun z hz => ?_
        by_cases hb : ∀ j, (z j : ℕ) < qS
        · exact Or.inr ⟨hb, (hev z).mp hz⟩
        · obtain ⟨j, hj⟩ := not_forall.mp hb
          exact Or.inl ⟨j, Finset.mem_univ _, not_lt.mp hj⟩
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ ((h + 1 : ℕ) : ℝ≥0∞) * modBias + (S.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ^ (h + 1) :=
        add_le_add hbad (count_le S)
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add_left (ENNReal.div_le_div (by exact_mod_cast hcard) hq2) _

/-- The forgery bound of the pinned lock for uniform digests. -/
theorem prob_pinned_le (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) {N p h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod qS) (G Tg : Finset (Fin N)) :
    Pr{let w ← $ᵗ (Digests h)}[∃ f : Fin h → Fin N, _root_.PQSB.IsArrangement N p G Tg f ∧
        ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s (f i)) (digAt w i.succ) (digAt w i.castSucc)
          (zOf w i.succ) (zOf w i.castSucc)] ≤
      (_root_.PQSB.arrNum (_root_.PQSB.arrangementCount N p h G Tg) D : ℝ≥0∞) /
        (qS : ℝ≥0∞) ^ (h + 1) + ((h + 1 : ℕ) : ℝ≥0∞) * modBias := by
  have key := SampleableType.prEvent_uniformSample_equiv (splitDig h)
    (fun y => PinEv hq C N p h D s G Tg (mergeDig y.1 y.2))
  have hx : Pr{let w ← $ᵗ (Digests h)}[PinEv hq C N p h D s G Tg w] =
      Pr{let y ← $ᵗ ((Fin (h + 1) → Fin (2 ^ 256)) ×
        (Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)))}[
        PinEv hq C N p h D s G Tg (mergeDig y.1 y.2)] := by
    rw [← key]
    refine prEvent_congr _ _ _ fun w => ?_
    show PinEv hq C N p h D s G Tg w ↔
      PinEv hq C N p h D s G Tg (mergeDig (fun j => w j 1) (fun j v => w j v.1))
    rw [mergeDig_split]
  exact hx.le.trans (SampleableType.prEvent_uniformSample_prod_le_of_forall_snd _
    fun u => inner_le hq C hr hc D hD s G Tg u)

end Introspection.PQSB
