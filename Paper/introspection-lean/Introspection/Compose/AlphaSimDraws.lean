import Introspection.Compose.AlphaSimDigests

/-! `Γ = 2^(h+1)` for PQSB-segwit, step 2: the order, the selection and the search
    (`segwitSearch_eq`), then the draws of the simulator (`SDraw`, `drawTree`, `drawFill_read`).
    Used by `AlphaSim.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace AlphaSim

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
def selOf {E : ℕ} (hE : 0 < E) (h c : ℕ) (es : Fin h → Fin E) : Fin (h + c) → Sel E :=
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
theorem acc_unique {E h : ℕ} {D : Fin h → ℕ} {k : (Fin E → Bytes) × (Fin E → Bytes)}
    (hk : SegwitKeyOk D k) (ℓ : Fin h) {x : ZMod qS} {e e' : Fin E}
    (hx : x ∈ accExact (D ℓ) (segwitScalar k.1 e))
    (hx' : x ∈ accExact (D ℓ) (segwitScalar k.1 e')) : e = e' := by
  by_contra hne
  exact Finset.disjoint_left.mp ((hk.2.2 ℓ).2 e e' hne) hx hx'

/-- The order of a round is the one whose positions accept the challenges. -/
theorem segwitOrd_eq {E c h μ : ℕ} {D : Fin h → ℕ} {k : (Fin E → Bytes) × (Fin E → Bytes)}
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
theorem segwitSearch_eq {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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

theorem segwitSearch_isSome {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
abbrev SDraw (E c h μ : ℕ) (D : Fin h → ℕ) : Type :=
  ↥(segwitRel E c h μ) × ((ℓ : Fin h) → Fin (legA (D ℓ) - 1 + 1)) × ZMod qS ×
    (Fin (h + 1) → Bool) × {w : Digests h // ∀ j, w j 1 = 0}

/-- The digests that the draw `r` outputs against the key `k`: the scalar of position `ℓ` is that
    of the entry `r.1.1 ℓ`. -/
noncomputable def drawOut {E c h μ : ℕ} (D : Fin h → ℕ)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (r : SDraw E c h μ D) : Digests h :=
  wFrom D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 fun ℓ => segwitScalar k.1 (r.1.1 ℓ)

/-- What the simulator outputs from the openings `σ` that it received: the digests, with the
    scalar of each position read from its opening, and the payload that the KEY writes. -/
noncomputable def drawFill {E : ℕ} (hE : 0 < E) (c h μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : SDraw E c h μ D) (σ : Fin (h + c) → Bytes) :
    Script.Stack × Digests h :=
  let w := wFrom D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 fun ℓ =>
    (((scalarOf (σ (Fin.castAdd c ℓ))).getD 0 : ℕ) : ZMod qS)
  (segwitFill hE h c gate p w (selOf hE h c r.1.1) σ, w)

/-- The tree of the simulator for the draw `r`: request the components of the selection of its
    order one by one, then output `drawFill`. -/
noncomputable def drawTree {E : ℕ} (hE : 0 < E) (c h μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : SDraw E c h μ D) :
    Script.SimTree Point Answer (Sel E) Bytes (h + c) (Script.Stack × Digests h) :=
  Script.SimTree.requestAll (selOf hE h c r.1.1) (h + c) id (drawFill hE c h μ D gate p r)

/-- Running a tree that requests the components of `n` one by one: it outputs `f` of the honest
    components, and has answered exactly these requests. -/
theorem run_read {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
theorem requests_of_read {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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

theorem drawFill_honest {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c)
    (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (r : SDraw E c h μ D) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    drawFill hE c h μ D gate k.2 r
        (fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE h c r.1.1 i)) =
      (segwitFill hE h c gate k.2 (drawOut D k r) (selOf hE h c r.1.1)
        fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE h c r.1.1 i),
        drawOut D k r) := by
  simp only [drawFill, drawOut, selOf_castAdd, base_sign_zero, segwitScalar]

/-- The payload of a draw reads back as the selection of its order with the openings. -/
theorem drawFill_read {E : ℕ} (hE : 0 < E) (hEb : E < 256 ^ 3)
    (c h μ : ℕ) (hch : c ≤ h) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : SDraw E c h μ D) (σ : Fin (h + c) → Bytes) :
    segwitExtAll hE h c (drawFill hE c h μ D gate p r σ).1 = (selOf hE h c r.1.1, σ) :=
  segwitFill_read hE hEb hch (fun (_ : Fin E → Bytes) (_ : Digests h) => some r.1.1) gate p _
    (selOf hE h c r.1.1) σ (orderSel_of hE r.1.2 _ _ _ rfl)

end AlphaSim
end Introspection.PQSB
