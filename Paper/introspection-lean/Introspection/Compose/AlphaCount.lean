import Introspection.Compose.AlphaBasic

/-! The forgery bound of a lock with a pool rule as a probability over the digests (slice C).

    `prob_orders_le`: for uniform 256-bit digests `w` (`Digests h`) and any set `S` of orders
    of the gate entries `G` (injective, image `G`), the probability that some order of `S`
    passes the relaxed predicate at every position, at the digests `zOf w` modulo `q` and with
    the other hash types' digests of `w`, is at most `arrNum |S| D / q^(h+1) + (h + 1) modBias`:
    `pqsb-lean`'s `relaxed_alpha_assign` (`assign_secp`), which counts the digest vectors
    `z : Fin (h + 1) → ZMod q` for fixed other digests, and the bias of reducing a 256-bit
    digest modulo `q`. `prob_pinned_le` is its instance at the arrangements of the disclosure
    `(G, Tg)` of the lock with pins (`IsArrangement`; `|S|` is then `arrangementCount`);
    `pool_forgerBound` uses it for any lock with a pool rule, the lock with tags included, with
    `S` the orders that its rule accepts with further entries among the released ones
    (`orderCount`).

    Proof. `splitDig` splits `Digests h` (an `Equiv`) into the column `z` at `v = 1` and the
    other columns `u`. `RelaxedAccepts` reads its `y0, y1` only off `v = 1`
    (`relaxed_congr`; `_root_.PQSB.dig`: `dig y 1 z = z`), so for fixed `u` the event puts the
    residues of `z` in the set `T` of `assign_secp` (`inner_ord_le`), with
    `|T| ≤ arrNum |S| D`. `prEvent_mono` splits it into `∃ j, q ≤ z_j` and `z` below `q` with
    residues in `T`. The first has probability at most `(h + 1) (2^256 - q) / 2^256` (the
    union bound `prEvent_exists_finset_le_card_mul` over the coordinates, each a uniform
    `Fin 2^256` by `pr_coord_ge_le`). The second is a count (`count_le`): below `q` the
    reduction is injective (`ZMod.natCast_eq_natCast_iff'`), so at most `|T|` vectors out of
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
private theorem relaxed_congr {Pt : Type} [AddCommGroup Pt]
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

/-! ### Any set of orders -/

/-- `pinned_secp` for any set `S` of orders of the gate entries `G` (injective, image `G`): the
    digest vectors accepted under some order of `S` lie in a set of at most `arrNum |S| D`
    (`relaxed_alpha_assign` at `secp256k1`'s parameters; `|G| = h` once `S` is not empty). -/
private theorem assign_secp {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) {N h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod qS) (y0 y1 : Fin h → Fin 256 → ZMod qS) (G : Finset (Fin N))
    (S : Finset (Fin h → Fin N))
    (hS : ∀ f ∈ S, Function.Injective f ∧ Finset.univ.image f = G) :
    ∃ T : Finset (Fin (h + 1) → ZMod qS), T.card ≤ _root_.PQSB.arrNum S.card D ∧
      ∀ z : Fin (h + 1) → ZMod qS, (∃ f ∈ S, ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s (f i))
        (y0 i) (y1 i) (z i.succ) (z i.castSucc)) → z ∈ T := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨∅, by simp, by simp⟩
  have hG : G.card = h := by
    rw [← (hS f₀ hf₀).2, Finset.card_image_of_injective _ (hS f₀ hf₀).1]
    simp
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * _root_.PQSB.Lmax (D i - 7 - _root_.PQSB.derLen C.r.val) < qS := by
    intro i
    rw [hr, _root_.PQSB.derLen_secpR, he]
    exact _root_.PQSB.two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r _root_.PQSB.secpQ_ne_two
    (by rw [hc, hr]; exact _root_.PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by
    rw [hc, _root_.PQSB.neg_r_val C hr]
    exact _root_.PQSB.secpR_ge.2
  have h1 := _root_.PQSB.relaxed_alpha_assign C _root_.PQSB.secpQ_ne_two hfr hneg D hL s y0 y1
    G S fun f hf => ⟨(hS f hf).1, fun i => by
      rw [← (hS f hf).2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  simp only [hr, _root_.PQSB.derLen_secpR, he, _root_.PQSB.excCount_secp C hr hc, hG] at h1
  exact ⟨_, h1, fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩

/-- The event of `prob_orders_le` at the digests `w`. -/
private def OrdEv {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) {N h : ℕ} (D : Fin h → ℕ) (s : Fin N → ZMod qS)
    (S : Finset (Fin h → Fin N)) (w : Digests h) : Prop :=
  ∃ f ∈ S, ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s (f i)) (digAt w i.succ)
    (digAt w i.castSucc) (zOf w i.succ) (zOf w i.castSucc)

/-- The bound for fixed values `u` of the digests of the bytes other than `SIGHASH_ALL`. -/
private theorem inner_ord_le {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) {N h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod qS) (G : Finset (Fin N)) (S : Finset (Fin h → Fin N))
    (hS : ∀ f ∈ S, Function.Injective f ∧ Finset.univ.image f = G)
    (u : Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)) :
    Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[OrdEv C D s S (mergeDig z u)] ≤
      (_root_.PQSB.arrNum S.card D : ℝ≥0∞) / (qS : ℝ≥0∞) ^ (h + 1) +
        ((h + 1 : ℕ) : ℝ≥0∞) * modBias := by
  classical
  let ybar : Fin (h + 1) → Fin 256 → ZMod qS := digAt (mergeDig (fun _ => 0) u)
  obtain ⟨T, hcard, hmem⟩ := assign_secp C hr hc D hD s (fun i => ybar i.succ)
    (fun i => ybar i.castSucc) G S hS
  have hev : ∀ z, OrdEv C D s S (mergeDig z u) →
      (fun j => ((z j : ℕ) : ZMod qS)) ∈ T := by
    intro z hz
    obtain ⟨f, hf, hacc⟩ := hz
    refine hmem _ ⟨f, hf, fun i => ?_⟩
    have hi := hacc i
    rw [zOf_mergeDig, zOf_mergeDig] at hi
    exact (relaxed_congr C (D i) (s (f i)) (fun v hv => digAt_mergeDig_ne z _ u _ hv)
      (fun v hv => digAt_mergeDig_ne z _ u _ hv) _ _).mp hi
  have hbad : Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[
      ∃ j ∈ (Finset.univ : Finset (Fin (h + 1))), qS ≤ (z j : ℕ)] ≤
      ((h + 1 : ℕ) : ℝ≥0∞) * modBias := by
    refine (prEvent_exists_finset_le_card_mul Finset.univ ($ᵗ (Fin (h + 1) → Fin (2 ^ 256)))
      (fun j z => qS ≤ (z j : ℕ)) (fun j _ => pr_coord_ge_le h j)).trans ?_
    simp
  have hq2 : (qS : ℝ≥0∞) ^ (h + 1) ≤ (2 ^ 256 : ℝ≥0∞) ^ (h + 1) := by
    gcongr
    exact_mod_cast _root_.PQSB.secpQ_range.2.le
  calc Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[OrdEv C D s S (mergeDig z u)]
      ≤ Pr{let z ← $ᵗ (Fin (h + 1) → Fin (2 ^ 256))}[
          (∃ j ∈ (Finset.univ : Finset (Fin (h + 1))), qS ≤ (z j : ℕ)) ∨
            ((∀ j, (z j : ℕ) < qS) ∧ (fun j => ((z j : ℕ) : ZMod qS)) ∈ T)] := by
        refine prEvent_mono _ _ _ fun z hz => ?_
        by_cases hb : ∀ j, (z j : ℕ) < qS
        · exact Or.inr ⟨hb, hev z hz⟩
        · obtain ⟨j, hj⟩ := not_forall.mp hb
          exact Or.inl ⟨j, Finset.mem_univ _, not_lt.mp hj⟩
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ ((h + 1 : ℕ) : ℝ≥0∞) * modBias + (T.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) ^ (h + 1) :=
        add_le_add hbad (count_le T)
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add_left (ENNReal.div_le_div (by exact_mod_cast hcard) hq2) _

/-- The forgery bound for any set `S` of orders of the gate entries `G` (injective, image `G`)
    and uniform digests: at most `arrNum |S| D / q^(h+1) + (h + 1) modBias`, by
    `pqsb-lean`'s `relaxed_alpha_assign` (the count over a set of injective orders into `G`, at
    `secp256k1`'s parameters: `assign_secp`). `prob_pinned_le` is its instance at the
    arrangements of the pool rule (`arrangementCount`); the lock with tags uses it with the
    orders that the rule accepts with tags among the released ones (`orderCount`). -/
theorem prob_orders_le {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) {N h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod qS) (G : Finset (Fin N)) (S : Finset (Fin h → Fin N))
    (hS : ∀ f ∈ S, Function.Injective f ∧ Finset.univ.image f = G) :
    Pr{let w ← $ᵗ (Digests h)}[∃ f ∈ S, ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s (f i))
        (digAt w i.succ) (digAt w i.castSucc) (zOf w i.succ) (zOf w i.castSucc)] ≤
      (_root_.PQSB.arrNum S.card D : ℝ≥0∞) / (qS : ℝ≥0∞) ^ (h + 1) +
        ((h + 1 : ℕ) : ℝ≥0∞) * modBias := by
  have key := SampleableType.prEvent_uniformSample_equiv (splitDig h)
    (fun y => OrdEv C D s S (mergeDig y.1 y.2))
  have hx : Pr{let w ← $ᵗ (Digests h)}[OrdEv C D s S w] =
      Pr{let y ← $ᵗ ((Fin (h + 1) → Fin (2 ^ 256)) ×
        (Fin (h + 1) → {v : Fin 256 // v ≠ 1} → Fin (2 ^ 256)))}[
        OrdEv C D s S (mergeDig y.1 y.2)] := by
    rw [← key]
    refine prEvent_congr _ _ _ fun w => ?_
    show OrdEv C D s S w ↔
      OrdEv C D s S (mergeDig (fun j => w j 1) (fun j v => w j v.1))
    rw [mergeDig_split]
  exact hx.le.trans (SampleableType.prEvent_uniformSample_prod_le_of_forall_snd _
    fun u => inner_ord_le C hr hc D hD s G S hS u)

/-- The forgery bound of the pinned lock for uniform digests. -/
theorem prob_pinned_le {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) {N p h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod qS) (G Tg : Finset (Fin N)) :
    Pr{let w ← $ᵗ (Digests h)}[∃ f : Fin h → Fin N, _root_.PQSB.IsArrangement N p G Tg f ∧
        ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s (f i)) (digAt w i.succ) (digAt w i.castSucc)
          (zOf w i.succ) (zOf w i.castSucc)] ≤
      (_root_.PQSB.arrNum (_root_.PQSB.arrangementCount N p h G Tg) D : ℝ≥0∞) /
        (qS : ℝ≥0∞) ^ (h + 1) + ((h + 1 : ℕ) : ℝ≥0∞) * modBias := by
  refine le_trans (prEvent_mono _ _ _ fun w hw => ?_) (prob_orders_le C hr hc D hD s G
    (Finset.univ.filter fun f : Fin h → Fin N => _root_.PQSB.IsArrangement N p G Tg f)
    fun f hf => ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.1⟩)
  obtain ⟨f, hf, hacc⟩ := hw
  exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hacc⟩

end Introspection.PQSB
