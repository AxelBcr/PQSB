import Introspection.Compose.AlphaPool
import Introspection.Compose.Sim

/-! `Γ = 2^(h+1)` for PQSB-segwit, Proposition 3, case 1, with 256-bit digests (slice S1).

    `segwit_simulatable`: the signer `segwitSearch` is `2^(h+1)`-simulatable by a simulator
    that makes no query to `H`. With digests uniform modulo `q` the loss would be `1`
    (`pqsb-lean`'s `SimOne.realProb_eq_simProb`); a digest reduced modulo `q` has one or two
    256-bit preimages, which the simulator draws with one bit each. The loss multiplies only
    `(Qh + 1) 2^-152` in `segwit_lock_in_flight`.

    The simulator receives the commitments `p` and draws, before running (`SDraw`): an order
    `es` uniform in `segwitRel E c h μ`, for each position `ℓ` an index `u ℓ` below
    `a ℓ = 4 (L_{D ℓ - 28} - L_{D ℓ - 29})` (`Fin (a ℓ - 1 + 1)`), a residue `z₀` uniform modulo
    `q`, one lift bit `b j` for each of the `h + 1` digests, and the digests of the other
    hash-type bytes. Its tree (`drawTree`) requests the components of the selection of `es`
    (`selOf`; `SimTree.requestAll`), reads each position's scalar `s_ℓ` from its opening
    (`scalarOf`), takes `d ℓ` the `u ℓ`-th element of `accExact (D ℓ) s_ℓ` (`nth`), inverts
    `diffs` (`zRes`: `z_{ℓ+1} = z_ℓ + d ℓ / 2` modulo `q`), lifts the residue `z_j` to 256 bits
    (`liftN`: `z_j + q` when `b j` is set and it fits), and outputs `segwitFill` at these
    digests (`drawFill`). When `segwitRel` is empty it outputs the padded payload of
    `segwitExtAll_pad`.

    Proof. `requests`: `SimTree.run_requestAll` (every request of `segwitBase` is allowed, the
    components are distinct) and `segwitFill_read` at the constant order `fun _ _ => some es`.
    `dominates` (`dominates_of_fibres`): the left side and the simulator's output are counted
    over finite types, so it suffices that `out : draws → digests` lands in the successful
    digests, covers them, and has at most `2^(h+1)` draws over each digest. A key that never
    succeeds gives `0` on the left. Otherwise the key has `SegwitKeyOk` and every acceptance
    set is nonempty: the order of a draw is the one `segwitOrd` picks, since the acceptance
    sets of a position are disjoint (`drawOut_ord`); a successful digest is an output, with the
    index, the residue and the bit `q ≤ w j 1` read from it (`drawOut_surj`, `liftN_of_lt`);
    and a draw is determined by its digests and its bits, since `diffs` is injective and `nth`
    is injective on indices (`drawOut_inj`). `Within 0`: `SimTree.requestAll_within`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-! ## Counting -/

/-- A simulator whose output `out r` over a uniform draw `r` covers the successful digests
    `A`, with at most `n` draws to a digest, dominates a round: the digests of a round that
    satisfy `F` are at most `n` times the success probability times the probability that the
    simulated digests satisfy `F`. -/
private theorem dominates_of_fibres {Dr W : Type} [SampleableType Dr] [SampleableType W]
    (out : Dr → W) (A F : W → Prop) (hFA : ∀ w, F w → A w) (n : ℕ)
    (hout : ∀ r, A (out r)) (hsurj : ∀ w, A w → ∃ r, out r = w)
    (hfib : ∀ w, Nat.card {r // out r = w} ≤ n) :
    Pr{let w ← $ᵗ W}[F w] ≤
      (n : ℝ≥0∞) * Pr{let w ← $ᵗ W}[A w] * Pr{let r ← $ᵗ Dr}[F (out r)] := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let : Fintype Dr := Fintype.ofFinite Dr
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample]
  have h1 : (Finset.univ.filter F).card ≤ (Finset.univ.filter fun r => F (out r)).card :=
    Finset.card_le_card_of_surjOn out fun w hw => by
      have hw' : F w := by simpa using hw
      obtain ⟨r, hr⟩ := hsurj w (hFA w hw')
      exact ⟨r, by simpa [hr] using hw', hr⟩
  have h2 : Fintype.card Dr ≤ n * (Finset.univ.filter A).card := by
    have hc := Finset.card_le_mul_card_image (f := out) Finset.univ n fun w _ => by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      simpa [Finset.filter_congr_decidable] using hfib w
    refine hc.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun w hw => ?_))
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hw
    simpa using hout r
  have hD : (Fintype.card Dr : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD' : (Fintype.card Dr : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have key : ((Finset.univ.filter F).card : ℝ≥0∞) * Fintype.card Dr ≤
      n * (Finset.univ.filter A).card * (Finset.univ.filter fun r => F (out r)).card := by
    exact_mod_cast (Nat.mul_le_mul h1 h2).trans_eq (by ring)
  simp only [div_eq_mul_inv]
  calc ((Finset.univ.filter F).card : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹
      = ((Finset.univ.filter F).card * Fintype.card Dr) *
          ((Fintype.card Dr : ℝ≥0∞)⁻¹ * (Fintype.card W : ℝ≥0∞)⁻¹) := by
        rw [mul_assoc, ← mul_assoc (Fintype.card Dr : ℝ≥0∞), ENNReal.mul_inv_cancel hD hD',
          one_mul]
    _ ≤ (n * (Finset.univ.filter A).card * (Finset.univ.filter fun r => F (out r)).card) *
          ((Fintype.card Dr : ℝ≥0∞)⁻¹ * (Fintype.card W : ℝ≥0∞)⁻¹) := by gcongr
    _ = _ := by ring

/-- The `u`-th element of the finite set `S` in a fixed enumeration. -/
private noncomputable def nth (S : Finset (ZMod qS)) (u : ℕ) : ZMod qS := S.toList.getD u 0

private theorem nth_eq {S : Finset (ZMod qS)} {u : ℕ} (hu : u < S.card) :
    nth S u = S.toList[u]'(by simpa using hu) := by
  rw [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hu),
    Option.getD_some]

private theorem nth_mem {S : Finset (ZMod qS)} {u : ℕ} (hu : u < S.card) : nth S u ∈ S := by
  rw [nth_eq hu]
  exact Finset.mem_toList.mp (List.getElem_mem _)

private theorem nth_inj {S : Finset (ZMod qS)} {u u' : ℕ} (hu : u < S.card) (hu' : u' < S.card)
    (h : nth S u = nth S u') : u = u' := by
  rw [nth_eq hu, nth_eq hu'] at h
  exact (S.nodup_toList.getElem_inj_iff).mp h

private theorem exists_nth {S : Finset (ZMod qS)} {x : ZMod qS} (hx : x ∈ S) :
    ∃ u, u < S.card ∧ nth S u = x := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
  exact ⟨u, by simpa using hu, nth_eq (by simpa using hu)⟩

/-! ## The simulated digests -/

/-- The size of an exact acceptance set at the length `D`: `4 (L_{D-28} - L_{D-29})`. -/
private def accCard (D : ℕ) : ℕ := 4 * (_root_.PQSB.Lmax (D - 28) - _root_.PQSB.Lmax (D - 29))

/-- The 256-bit value of the residue `x` that the simulator outputs: `x + q` when `b` is set and
    it fits in 256 bits, `x` otherwise. -/
private def liftN (x : ZMod qS) (b : Bool) : ℕ :=
  x.val + if b = true ∧ x.val + qS < 2 ^ 256 then qS else 0

private theorem liftN_lt (x : ZMod qS) (b : Bool) : liftN x b < 2 ^ 256 := by
  have hx : x.val < qS := ZMod.val_lt x
  have hq := _root_.PQSB.secpQ_range.2
  unfold liftN
  split_ifs with h
  · exact h.2
  · omega

private theorem liftN_cast (x : ZMod qS) (b : Bool) : ((liftN x b : ℕ) : ZMod qS) = x := by
  unfold liftN
  split_ifs <;> simp

/-- Every 256-bit value is a lift of its residue, for the bit that says whether it is at least
    `q`. -/
private theorem liftN_of_lt {y : ℕ} (hy : y < 2 ^ 256) :
    liftN (y : ZMod qS) (decide (qS ≤ y)) = y := by
  have h2 : 2 ^ 256 < 2 * qS := by
    have := _root_.PQSB.secpQ_gt
    omega
  have hv : (y : ZMod qS).val = y % qS := ZMod.val_natCast qS y
  unfold liftN
  rw [hv]
  by_cases hyq : qS ≤ y
  · have hm : y % qS = y - qS := by
      rw [Nat.mod_eq_sub_mod hyq, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    simp only [hyq, decide_true, true_and]
    split_ifs with hc
    · omega
    · omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [hyq]

/-- The map `(z_0, ..., z_h) ↦ (z_0, d_1, ..., d_h)` of `pqsb-lean` as an equivalence. -/
private noncomputable def diffsEquiv (hq : Fact (Nat.Prime qS)) (h : ℕ) :
    (Fin (h + 1) → ZMod qS) ≃ ZMod qS × (Fin h → ZMod qS) :=
  @Equiv.ofBijective _ _ (@_root_.PQSB.diffs qS hq h)
    (@_root_.PQSB.diffs_bijective qS hq h _root_.PQSB.secpQ_ne_two)

/-- The residues `z_0, ..., z_h` with first residue `z0` and challenges `d`. -/
private noncomputable def zRes (hq : Fact (Nat.Prime qS)) {h : ℕ} (z0 : ZMod qS)
    (d : Fin h → ZMod qS) : Fin (h + 1) → ZMod qS :=
  (diffsEquiv hq h).symm (z0, d)

private theorem zRes_spec (hq : Fact (Nat.Prime qS)) {h : ℕ} (z0 : ZMod qS) (d : Fin h → ZMod qS) :
    zRes hq z0 d 0 = z0 ∧
      (fun ℓ : Fin h => 2 * (zRes hq z0 d ℓ.succ - zRes hq z0 d ℓ.castSucc)) = d :=
  Prod.ext_iff.mp ((diffsEquiv hq h).apply_symm_apply (z0, d))

private theorem zRes_dAt (hq : Fact (Nat.Prime qS)) {h : ℕ} (z : Fin (h + 1) → ZMod qS) :
    zRes hq (z 0) (fun ℓ : Fin h => 2 * (z ℓ.succ - z ℓ.castSucc)) = z :=
  (diffsEquiv hq h).symm_apply_apply z

/-- The challenges of a draw: the `u ℓ`-th element of the acceptance set of the scalar `sc ℓ`. -/
private noncomputable def dOf {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (accCard (D ℓ) - 1 + 1)) (sc : Fin h → ZMod qS) : Fin h → ZMod qS :=
  fun ℓ => nth (accExact (D ℓ) (sc ℓ)) (u ℓ)

/-- The digests that the simulator outputs: at the hash-type byte `1` the lifts (bits `b`) of the
    residues `zRes z0 (dOf D u sc)`, at the other bytes the digests `rest`. -/
private noncomputable def wFrom (hq : Fact (Nat.Prime qS)) {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (accCard (D ℓ) - 1 + 1)) (z0 : ZMod qS) (b : Fin (h + 1) → Bool)
    (rest : Digests h) (sc : Fin h → ZMod qS) : Digests h :=
  fun j v => if v = 1 then ⟨liftN (zRes hq z0 (dOf D u sc) j) (b j), liftN_lt _ _⟩ else rest j v

private theorem zOf_wFrom (hq : Fact (Nat.Prime qS)) {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (accCard (D ℓ) - 1 + 1)) (z0 : ZMod qS) (b : Fin (h + 1) → Bool)
    (rest : Digests h) (sc : Fin h → ZMod qS) :
    zOf (wFrom hq D u z0 b rest sc) = zRes hq z0 (dOf D u sc) := by
  funext j
  simp only [zOf, digAt, wFrom, ↓reduceIte]
  exact liftN_cast _ _

private theorem chalAt_wFrom (hq : Fact (Nat.Prime qS)) {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (accCard (D ℓ) - 1 + 1)) (z0 : ZMod qS) (b : Fin (h + 1) → Bool)
    (rest : Digests h) (sc : Fin h → ZMod qS) :
    chalAt (wFrom hq D u z0 b rest sc) = dOf D u sc := by
  funext ℓ
  have h1 : chalAt (wFrom hq D u z0 b rest sc) ℓ = (fun ℓ : Fin h =>
      2 * (zRes hq z0 (dOf D u sc) ℓ.succ - zRes hq z0 (dOf D u sc) ℓ.castSucc)) ℓ := by
    simp only [chalAt, zOf_wFrom]
  rw [h1, (zRes_spec hq z0 (dOf D u sc)).2]

/-! ## The order, the selection and the search -/

private theorem mem_segwitRel {E c h μ : ℕ} {es : Fin h → Fin E} :
    es ∈ segwitRel E c h μ ↔ Function.Injective es ∧ ∃ ts,
      _root_.PQSB.picks E c (List.ofFn es) = some ts ∧
        _root_.PQSB.arrangementCount E c h (Finset.univ.image es) ts.toFinset ≤ μ := by
  classical
  unfold segwitRel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The pool rule of the script accepts every order of the public rule. -/
private theorem rel_poolRun {E c h μ : ℕ} {es : Fin h → Fin E} (hes : es ∈ segwitRel E c h μ) :
    ∃ r, Script.poolRun c 0 (List.finRange E) (List.ofFn es) = some r := by
  obtain ⟨-, ts, hts, -⟩ := mem_segwitRel.mp hes
  unfold _root_.PQSB.picks at hts
  rw [← poolRun_eq_pqsb] at hts
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hts
  exact ⟨r, hr⟩

/-- The selection of the order `es`: its gate entries at depth `0` and the pins' entries that the
    pool rule takes at depth `1`. -/
private def selOf {E : ℕ} (hE : 0 < E) (h c : ℕ) (es : Fin h → Fin E) : Fin (h + c) → Sel E :=
  segwitSel hE h c (List.ofFn es)
    (((Script.poolRun c 0 (List.finRange E) (List.ofFn es)).map Prod.fst).getD [])

private theorem orderSel_of {P W : Type} {E c h μ : ℕ} (hE : 0 < E) {es : Fin h → Fin E}
    (hes : es ∈ segwitRel E c h μ) (ord : P → W → Option (Fin h → Fin E)) (p : P) (w : W)
    (hord : ord p w = some es) :
    segwitOrderSel hE h c ord p w = some (selOf hE h c es) := by
  obtain ⟨r, hr⟩ := rel_poolRun hes
  simp [segwitOrderSel, hord, hr, selOf]

private theorem selOf_castAdd {E : ℕ} (hE : 0 < E) (h c : ℕ) (es : Fin h → Fin E) (ℓ : Fin h) :
    selOf hE h c es (Fin.castAdd c ℓ) = (es ℓ, 0) := by
  simp [selOf, segwitSel, List.getD_eq_getElem?_getD]

/-- Opening a component at depth `0` returns the secret. -/
private theorem base_sign_zero {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N t : ℕ) (ht : 0 < t) (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (i : Fin t) (e : Fin E) :
    (segwitBase Lw aux N t ht).sign H k i (e, 0) = k.1 e := by
  simp [Malleable.Scheme.withRetry, Chain.scheme]

/-- At a position, an acceptance set value names its entry. -/
private theorem acc_unique {E h : ℕ} {D : Fin h → ℕ} {k : (Fin E → Bytes) × (Fin E → Bytes)}
    (hk : SegwitKeyOk D k) (ℓ : Fin h) {x : ZMod qS} {e e' : Fin E}
    (hx : x ∈ accExact (D ℓ) (segwitScalar k.1 e))
    (hx' : x ∈ accExact (D ℓ) (segwitScalar k.1 e')) : e = e' := by
  by_contra hne
  exact Finset.disjoint_left.mp ((hk.2.2 ℓ).2 e e' hne) hx hx'

/-- The order of a round is the one whose positions accept the challenges. -/
private theorem segwitOrd_eq {E c h μ : ℕ} {D : Fin h → ℕ} {k : (Fin E → Bytes) × (Fin E → Bytes)}
    {w : Digests h} {es : Fin h → Fin E} (hk : SegwitKeyOk D k) (hes : es ∈ segwitRel E c h μ)
    (hacc : ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ))) :
    segwitOrd c h μ D k w = some es := by
  classical
  have hw : SegwitKeyOk D k ∧ ∃ es ∈ segwitRel E c h μ,
      ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ)) := ⟨hk, es, hes, hacc⟩
  unfold segwitOrd
  split_ifs
  exact congrArg some (funext fun ℓ => acc_unique hk ℓ (hw.2.choose_spec.2 ℓ) (hacc ℓ))

/-- The payload of a round with the order `es`. -/
private theorem segwitSearch_eq {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) (w : Digests h)
    (es : Fin h → Fin E) (hord : segwitOrd c h μ D k w = some es) :
    segwitSearch hE Lw aux N h c ht μ D gate H k w =
      some (segwitFill hE h c gate k.2 w (selOf hE h c es)
        fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE h c es i)) := by
  obtain ⟨-, hes, -⟩ := segwitOrd_some hord
  unfold segwitSearch Script.Construction.keySearch
  rw [orderSel_of hE hes _ _ _ hord]
  rfl

private theorem segwitSearch_isSome {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) (w : Digests h) :
    (segwitSearch hE Lw aux N h c ht μ D gate H k w).isSome = true ↔
      ∃ es, segwitOrd c h μ D k w = some es := by
  constructor
  · intro hs
    unfold segwitSearch Script.Construction.keySearch segwitOrderSel at hs
    cases ho : segwitOrd c h μ D k w with
    | none => simp [ho] at hs
    | some es => exact ⟨es, rfl⟩
  · rintro ⟨es, hord⟩
    rw [segwitSearch_eq hE Lw aux N h c ht μ D gate H k w es hord]
    rfl

/-! ## The simulator's draws -/

/-- The draws of the simulator: an order of the public rule, an index into the acceptance set of
    each position, the residue `z₀`, one lift bit for each digest, and the digests of the other
    hash-type bytes (zero at the byte `1`). -/
private abbrev SDraw (E c h μ : ℕ) (D : Fin h → ℕ) : Type :=
  ↥(segwitRel E c h μ) × ((ℓ : Fin h) → Fin (accCard (D ℓ) - 1 + 1)) × ZMod qS ×
    (Fin (h + 1) → Bool) × {w : Digests h // ∀ j, w j 1 = 0}

/-- The digests that the draw `r` outputs against the key `k`: the scalar of position `ℓ` is that
    of the entry `r.1.1 ℓ`. -/
private noncomputable def drawOut (hq : Fact (Nat.Prime qS)) {E c h μ : ℕ} (D : Fin h → ℕ)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (r : SDraw E c h μ D) : Digests h :=
  wFrom hq D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 fun ℓ => segwitScalar k.1 (r.1.1 ℓ)

/-- What the simulator outputs from the openings `σ` that it received: the digests, with the
    scalar of each position read from its opening, and the payload that the KEY writes. -/
private noncomputable def drawFill (hq : Fact (Nat.Prime qS)) {E : ℕ} (hE : 0 < E) (c h μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : SDraw E c h μ D) (σ : Fin (h + c) → Bytes) :
    Script.Stack × Digests h :=
  let w := wFrom hq D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 fun ℓ =>
    (((scalarOf (σ (Fin.castAdd c ℓ))).getD 0 : ℕ) : ZMod qS)
  (segwitFill hE h c gate p w (selOf hE h c r.1.1) σ, w)

/-- The tree of the simulator for the draw `r`: request the components of the selection of its
    order one by one, then output `drawFill`. -/
private noncomputable def drawTree (hq : Fact (Nat.Prime qS)) {E : ℕ} (hE : 0 < E) (c h μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : SDraw E c h μ D) :
    Script.SimTree Point Answer (Sel E) Bytes (h + c) (Script.Stack × Digests h) :=
  Script.SimTree.requestAll (selOf hE h c r.1.1) (h + c) id (drawFill hq hE c h μ D gate p r)

/-- Running a tree that requests the components of `n` one by one: it outputs `f` of the honest
    components, and has answered exactly these requests. -/
private theorem run_read {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c)
    (n : Fin (h + c) → Sel E) (f : (Fin (h + c) → Bytes) → Script.Stack × Digests h)
    (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    ∃ τ', (Script.SimTree.requestAll (X := Point) (V := Answer) n (h + c) id f).run
        (segwitBase Lw aux N (h + c) ht) H k Requests.empty =
      some (f fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (n i), τ') ∧
      ∀ i, τ' i = some (n i, (segwitBase Lw aux N (h + c) ht).sign H k i (n i)) := by
  obtain ⟨τ', hrun, hdone, -⟩ := Script.SimTree.run_requestAll (segwitBase Lw aux N (h + c) ht)
    H k (fun _ _ _ => rfl) n (h + c) id f Requests.empty Function.injective_id fun _ => rfl
  exact ⟨τ', hrun, hdone⟩

/-- A tree that requests the components of `n` one by one and outputs a payload that
    `segwitExtAll` reads back as `(n, σ)` from the openings `σ` that it received: it has
    answered its requests exactly with the components of the payload. -/
private theorem requests_of_read {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c)
    (n : Fin (h + c) → Sel E) (f : (Fin (h + c) → Bytes) → Script.Stack × Digests h)
    (hread : ∀ σ, segwitExtAll hE h c (f σ).1 = (n, σ)) (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    ∃ g w, (Script.SimTree.requestAll (X := Point) (V := Answer) n (h + c) id f).run
        (segwitBase Lw aux N (h + c) ht) H k Requests.empty =
      some ((g, w), fun i => some ((segwitExtAll hE h c g).1 i, (segwitExtAll hE h c g).2 i)) := by
  obtain ⟨τ', hrun, hdone⟩ := run_read Lw aux N h c ht n f H k
  refine ⟨(f fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (n i)).1,
    (f fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (n i)).2,
    hrun.trans (congrArg some (Prod.ext rfl (funext fun i => ?_)))⟩
  dsimp only
  rw [hdone i, hread]

private theorem drawFill_honest (hq : Fact (Nat.Prime qS)) {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c)
    (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (r : SDraw E c h μ D) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    drawFill hq hE c h μ D gate k.2 r
        (fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE h c r.1.1 i)) =
      (segwitFill hE h c gate k.2 (drawOut hq D k r) (selOf hE h c r.1.1)
        fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE h c r.1.1 i),
        drawOut hq D k r) := by
  simp only [drawFill, drawOut, selOf_castAdd, base_sign_zero, segwitScalar]

/-- The payload of a draw reads back as the selection of its order with the openings. -/
private theorem drawFill_read (hq : Fact (Nat.Prime qS)) {E : ℕ} (hE : 0 < E) (hEb : E < 256 ^ 3)
    (c h μ : ℕ) (hch : c ≤ h) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : SDraw E c h μ D) (σ : Fin (h + c) → Bytes) :
    segwitExtAll hE h c (drawFill hq hE c h μ D gate p r σ).1 = (selOf hE h c r.1.1, σ) :=
  segwitFill_read hE hEb hch (fun (_ : Fin E → Bytes) (_ : Digests h) => some r.1.1) gate p _
    (selOf hE h c r.1.1) σ (orderSel_of hE r.1.2 _ _ _ rfl)

/-! ## The fibres of the simulated digests -/

/-- A draw outputs digests that its order accepts. -/
private theorem drawOut_acc (hq : Fact (Nat.Prime qS)) {E c h μ : ℕ} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < accCard (D ℓ)) (r : SDraw E c h μ D) (ℓ : Fin h) :
    chalAt (drawOut hq D k r) ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (r.1.1 ℓ)) := by
  rw [drawOut, congrFun (chalAt_wFrom hq D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 _) ℓ]
  refine nth_mem ?_
  have h4 : (accExact (D ℓ) (segwitScalar k.1 (r.1.1 ℓ))).card = accCard (D ℓ) :=
    (hk.2.2 ℓ).1 (r.1.1 ℓ)
  have h2 := (r.2.1 ℓ).isLt
  have h3 := hpos ℓ
  omega

private theorem drawOut_ord (hq : Fact (Nat.Prime qS)) {E c h μ : ℕ} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < accCard (D ℓ)) (r : SDraw E c h μ D) :
    segwitOrd c h μ D k (drawOut hq D k r) = some r.1.1 :=
  segwitOrd_eq hk r.1.2 (drawOut_acc hq hk hpos r)

/-- A draw is determined by its digests and its bits. -/
private theorem drawOut_inj (hq : Fact (Nat.Prime qS)) {E c h μ : ℕ} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < accCard (D ℓ)) {r r' : SDraw E c h μ D}
    (hw : drawOut hq D k r = drawOut hq D k r') (hb : r.2.2.2.1 = r'.2.2.2.1) : r = r' := by
  have hes : r.1.1 = r'.1.1 := funext fun ℓ => acc_unique hk ℓ (drawOut_acc hq hk hpos r ℓ)
    (hw ▸ drawOut_acc hq hk hpos r' ℓ)
  obtain ⟨⟨es, hes1⟩, u, z0, b, rest, hrest⟩ := r
  obtain ⟨⟨es', hes2⟩, u', z0', b', rest', hrest'⟩ := r'
  change es = es' at hes
  change b = b' at hb
  subst hes hb
  have hz : zRes hq z0 (dOf D u fun ℓ => segwitScalar k.1 (es ℓ)) =
      zRes hq z0' (dOf D u' fun ℓ => segwitScalar k.1 (es ℓ)) := by
    have := congrArg zOf hw
    simpa only [drawOut, zOf_wFrom] using this
  have hz0 : z0 = z0' := by
    have := congrArg (fun z => z 0) hz
    rwa [(zRes_spec hq _ _).1, (zRes_spec hq _ _).1] at this
  have hd : dOf D u (fun ℓ => segwitScalar k.1 (es ℓ)) =
      dOf D u' fun ℓ => segwitScalar k.1 (es ℓ) := by
    have := congrArg (fun z => fun ℓ : Fin h => 2 * (z ℓ.succ - z ℓ.castSucc)) hz
    simpa only [(zRes_spec hq _ _).2] using this
  have hu : u = u' := funext fun ℓ => Fin.ext <| by
    have h4 : (accExact (D ℓ) (segwitScalar k.1 (es ℓ))).card = accCard (D ℓ) :=
      (hk.2.2 ℓ).1 (es ℓ)
    have h2 := (u ℓ).isLt
    have h2' := (u' ℓ).isLt
    have h3 := hpos ℓ
    exact nth_inj (S := accExact (D ℓ) (segwitScalar k.1 (es ℓ))) (by omega) (by omega)
      (congrFun hd ℓ)
  have hr : rest = rest' := funext fun j => funext fun v => by
    by_cases hv : v = 1
    · subst hv
      rw [hrest j, hrest' j]
    · have := congrFun (congrFun hw j) v
      simpa only [drawOut, wFrom, hv, ↓reduceIte] using this
  subst hz0 hu hr
  rfl

private theorem drawOut_surj (hq : Fact (Nat.Prime qS)) {E c h μ : ℕ} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k) {w : Digests h}
    {es : Fin h → Fin E} (hes : es ∈ segwitRel E c h μ)
    (hacc : ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ))) :
    ∃ r : SDraw E c h μ D, drawOut hq D k r = w := by
  choose uu huu hnth using fun ℓ => exists_nth (hacc ℓ)
  have hlt : ∀ ℓ, uu ℓ < accCard (D ℓ) - 1 + 1 := fun ℓ => by
    have h1 := huu ℓ
    have h4 : (accExact (D ℓ) (segwitScalar k.1 (es ℓ))).card = accCard (D ℓ) :=
      (hk.2.2 ℓ).1 (es ℓ)
    omega
  refine ⟨(⟨es, hes⟩, fun ℓ => ⟨uu ℓ, hlt ℓ⟩, zOf w 0, fun j => decide (qS ≤ (w j 1 : ℕ)),
    ⟨fun j v => if v = 1 then 0 else w j v, fun j => by simp⟩), ?_⟩
  funext j v
  by_cases hv : v = 1
  · subst hv
    have hd : dOf D (fun ℓ => ⟨uu ℓ, hlt ℓ⟩) (fun ℓ => segwitScalar k.1 (es ℓ)) =
        fun ℓ => 2 * (zOf w ℓ.succ - zOf w ℓ.castSucc) := funext hnth
    simp only [drawOut, wFrom, ↓reduceIte, hd, zRes_dAt]
    exact Fin.ext (liftN_of_lt (w j 1).isLt)
  · simp [drawOut, wFrom, hv]

/-- At most `2^(h+1)` draws give the same digests: the bits are the only freedom. -/
private theorem drawOut_fibre (hq : Fact (Nat.Prime qS)) {E c h μ : ℕ} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < accCard (D ℓ)) (w : Digests h) :
    Nat.card {r : SDraw E c h μ D // drawOut hq D k r = w} ≤ 2 ^ (h + 1) := by
  have hinj : Function.Injective
      (fun r : {r : SDraw E c h μ D // drawOut hq D k r = w} => r.1.2.2.2.1) := fun r r' hb =>
    Subtype.ext (drawOut_inj hq hk hpos (r.2.trans r'.2.symm) hb)
  calc Nat.card {r : SDraw E c h μ D // drawOut hq D k r = w}
      ≤ Nat.card (Fin (h + 1) → Bool) := Nat.card_le_card_of_injective _ hinj
    _ = 2 ^ (h + 1) := by simp [Nat.card_eq_fintype_card]

/-! ## The simulator -/

/-- The simulator: draw, then request the components of the selection. -/
private noncomputable def simMain (hq : Fact (Nat.Prime qS)) {E : ℕ} (hE : 0 < E) (c h μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) [SampleableType (SDraw E c h μ D)] :
    Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack
      (Digests h) :=
  fun p => drawTree hq hE c h μ D gate p <$> ($ᵗ (SDraw E c h μ D))

/-- The tree of a draw, run against the key `k`, outputs the payload and the digests of the draw
    and has answered the honest components of its selection. -/
private theorem drawTree_run (hq : Fact (Nat.Prime qS)) {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c)
    (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (r : SDraw E c h μ D) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    (drawTree hq hE c h μ D gate k.2 r).run (segwitBase Lw aux N (h + c) ht) H k
        Requests.empty =
      some ((segwitFill hE h c gate k.2 (drawOut hq D k r) (selOf hE h c r.1.1)
          fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE h c r.1.1 i),
        drawOut hq D k r),
        fun i => some (selOf hE h c r.1.1 i,
          (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE h c r.1.1 i))) := by
  obtain ⟨τ', hrun, hdone⟩ := run_read Lw aux N h c ht (selOf hE h c r.1.1)
    (drawFill hq hE c h μ D gate k.2 r) H k
  rw [drawTree, hrun, drawFill_honest hq hE Lw aux N h c ht μ D gate r H k, funext hdone]

/-- The simulator dominates a round with the loss `2^(h+1)`. -/
private theorem simMain_dominates (hq : Fact (Nat.Prime qS)) {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c)
    (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) [SampleableType (SDraw E c h μ D)] (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (Ev : Set (Script.Stack × Digests h)) :
    Pr{let w ← $ᵗ Digests h}[∃ g, segwitSearch hE Lw aux N h c ht μ D gate H k w = some g ∧
        (g, w) ∈ Ev] ≤
      2 ^ (h + 1) * Pr{let w ← $ᵗ Digests h}[
          (segwitSearch hE Lw aux N h c ht μ D gate H k w).isSome = true] *
        Pr{let s ← simMain hq hE c h μ D gate k.2}[∃ o ∈
          (s.run (segwitBase Lw aux N (h + c) ht) H k Requests.empty).map Prod.fst, o ∈ Ev] := by
  by_cases hsucc : ∃ w, (segwitSearch hE Lw aux N h c ht μ D gate H k w).isSome = true
  · obtain ⟨w₀, hw₀⟩ := hsucc
    obtain ⟨es₀, hord₀⟩ := (segwitSearch_isSome hE Lw aux N h c ht μ D gate H k w₀).mp hw₀
    obtain ⟨hk, -, hacc₀⟩ := segwitOrd_some hord₀
    have hpos : ∀ ℓ, 0 < accCard (D ℓ) := fun ℓ => by
      have h4 : (accExact (D ℓ) (segwitScalar k.1 (es₀ ℓ))).card = accCard (D ℓ) :=
        (hk.2.2 ℓ).1 (es₀ ℓ)
      have := Finset.card_pos.mpr ⟨_, hacc₀ ℓ⟩
      omega
    have hev : ∀ r : SDraw E c h μ D, (∃ o ∈ ((drawTree hq hE c h μ D gate k.2 r).run
        (segwitBase Lw aux N (h + c) ht) H k Requests.empty).map Prod.fst, o ∈ Ev) ↔
        ∃ g, segwitSearch hE Lw aux N h c ht μ D gate H k (drawOut hq D k r) = some g ∧
          (g, drawOut hq D k r) ∈ Ev := fun r => by
      rw [drawTree_run hq hE Lw aux N h c ht μ D gate r H k,
        segwitSearch_eq hE Lw aux N h c ht μ D gate H k _ _ (drawOut_ord hq hk hpos r)]
      simp
    have key := dominates_of_fibres (W := Digests h) (Dr := SDraw E c h μ D) (drawOut hq D k)
      (fun w => (segwitSearch hE Lw aux N h c ht μ D gate H k w).isSome = true)
      (fun w => ∃ g, segwitSearch hE Lw aux N h c ht μ D gate H k w = some g ∧ (g, w) ∈ Ev)
      (fun w ⟨g, hg, _⟩ => by rw [hg]; rfl) (2 ^ (h + 1))
      (fun r => (segwitSearch_isSome hE Lw aux N h c ht μ D gate H k _).mpr
        ⟨r.1.1, drawOut_ord hq hk hpos r⟩)
      (fun w hw => by
        obtain ⟨es, hord⟩ := (segwitSearch_isSome hE Lw aux N h c ht μ D gate H k w).mp hw
        obtain ⟨-, hes, hacc⟩ := segwitOrd_some hord
        exact drawOut_surj hq hk hes hacc)
      (fun w => drawOut_fibre hq hk hpos w)
    simp only [simMain, prEvent_map, hev]
    rw [Nat.cast_pow, Nat.cast_ofNat] at key
    exact key
  · have h0 : Pr{let w ← $ᵗ Digests h}[∃ g,
        segwitSearch hE Lw aux N h c ht μ D gate H k w = some g ∧ (g, w) ∈ Ev] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => hsucc ⟨w, by rw [hg]; rfl⟩
    rw [h0]
    exact zero_le

/-- **`Γ = 2^(h+1)` for PQSB-segwit**: the signer is simulatable without queries. -/
theorem segwit_simulatable (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ}
    (hE : 0 < E) (hEb : E < 256 ^ 3) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (hch : c ≤ h) (ht : 0 < h + c)
    (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) :
    ∃ sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack
        (Digests h),
      (segwitConA hq C key hE hEb Lw aux N h c hch ht μ D gate pub).Simulatable sim
          (2 ^ (h + 1)) ∧
        ∀ p, ∀ s ∈ support (sim p), s.Within 0 := by
  have _ := hhc -- not needed: `segwitRel` is empty unless the pool rule takes `h + c` entries
  classical
  by_cases hR : (segwitRel E c h μ).Nonempty
  · have hne : Nonempty (SDraw E c h μ D) :=
      ⟨(⟨hR.choose, hR.choose_spec⟩, fun _ => ⟨0, Nat.succ_pos _⟩, 0, fun _ => false,
        ⟨fun _ _ => 0, fun _ => rfl⟩)⟩
    let _inst : SampleableType (SDraw E c h μ D) := SampleableType.ofFintype _
    refine ⟨simMain hq hE c h μ D gate, ⟨fun H k s hs => ?_, fun H k Ev => ?_⟩, fun p s hs => ?_⟩
    · simp only [simMain, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hs
      obtain ⟨r, rfl⟩ := hs
      exact requests_of_read hE Lw aux N h c ht (selOf hE h c r.1.1)
        (drawFill hq hE c h μ D gate k.2 r) (drawFill_read hq hE hEb c h μ hch D gate k.2 r) H k
    · exact simMain_dominates hq hE Lw aux N h c ht μ D gate H k Ev
    · simp only [simMain, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hs
      obtain ⟨r, rfl⟩ := hs
      exact Script.SimTree.requestAll_within _ _ _ _
  · refine ⟨fun _ => pure (Script.SimTree.requestAll (X := Point) (V := Answer)
      (segwitExtAll hE h c []).1 (h + c) id fun σ => (segwitPad h c σ, fun _ _ => 0)),
      ⟨fun H k s hs => ?_, fun H k Ev => ?_⟩, fun p s hs => ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact requests_of_read hE Lw aux N h c ht (segwitExtAll hE h c []).1
        (fun σ => (segwitPad h c σ, fun _ _ => 0)) (fun σ => segwitExtAll_pad hE hch σ) H k
    · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => ?_))
        zero_le
      have hg' : segwitSearch hE Lw aux N h c ht μ D gate H k w = some g := hg
      obtain ⟨es, hord⟩ := (segwitSearch_isSome hE Lw aux N h c ht μ D gate H k w).mp
        (by rw [hg']; rfl)
      obtain ⟨-, hes, -⟩ := segwitOrd_some hord
      exact hR ⟨es, hes⟩
    · rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact Script.SimTree.requestAll_within _ _ _ _

end Introspection.PQSB
