import Introspection.Compose.PoolBasic
import Introspection.Compose.AlphaSimDigests

/-! `Γ = 2^(h+1)` for a lock with a pool rule, step 1: the order, the selection and the search
    of `poolSearch` (`poolSearch_eq`), then the draws of the simulator (`PDraw`, `drawTree`,
    `drawFill_read`) for any rule `rel` whose orders `aim` serves. Used by `PoolSim.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace PoolSim

/-! ## The order, the selection and the search -/

theorem poolOrd_some {E h : ℕ} {rel : Finset (Fin h → Fin E)} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} {w : Digests h} {es : Fin h → Fin E}
    (hs : poolOrd rel D k w = some es) :
    SegwitKeyOk D k ∧ es ∈ rel ∧
      ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ)) := by
  classical
  unfold poolOrd at hs
  split_ifs at hs with hw
  obtain ⟨hmem, hacc⟩ := hw.2.choose_spec
  cases hs
  exact ⟨hw.1, hmem, hacc⟩

/-- `aim` serves every order of the public rule `poolRel`. -/
theorem aim_of_mem {E h c : ℕ} {L : PoolLock E h c}
    {cnt : Finset (Fin E) → Finset (Fin E) → ℕ} {μ : ℕ} {es : Fin h → Fin E}
    (hes : es ∈ poolRel L cnt μ) : ∃ ts, L.aim (List.ofFn es) = some ts := by
  classical
  unfold poolRel at hes
  obtain ⟨-, ts, hts, -⟩ := (Finset.mem_filter.mp hes).2
  exact ⟨ts, hts⟩

/-- The selection of the order `es`: its entries at depth `0` and the further entries that `aim`
    gives at depth `1`. -/
def selOf {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c) (es : Fin h → Fin E) :
    Fin (h + c) → Sel E :=
  segwitSel hE h c (List.ofFn es) ((L.aim (List.ofFn es)).getD [])

theorem selOf_of_aim {E h c : ℕ} (hE : 0 < E) {L : PoolLock E h c} {es : Fin h → Fin E}
    {ts : List (Fin E)} (hts : L.aim (List.ofFn es) = some ts) :
    selOf hE L es = segwitSel hE h c (List.ofFn es) ts := by
  simp [selOf, hts]

theorem orderSel_of {P W : Type} {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c)
    {es : Fin h → Fin E} (haim : ∃ ts, L.aim (List.ofFn es) = some ts)
    (ord : P → W → Option (Fin h → Fin E)) (p : P) (w : W) (hord : ord p w = some es) :
    orderSel hE h c L.aim ord p w = some (selOf hE L es) := by
  obtain ⟨ts, hts⟩ := haim
  simp [orderSel, hord, hts, selOf]

theorem selOf_castAdd {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c) (es : Fin h → Fin E)
    (ℓ : Fin h) : selOf hE L es (Fin.castAdd c ℓ) = (es ℓ, 0) := by
  simp [selOf, segwitSel, List.getD_eq_getElem?_getD]

/-- At a position, an acceptance set value names its entry. -/
theorem acc_unique {E h : ℕ} {D : Fin h → ℕ} {k : (Fin E → Bytes) × (Fin E → Bytes)}
    (hk : SegwitKeyOk D k) (ℓ : Fin h) {x : ZMod qS} {e e' : Fin E}
    (hx : x ∈ accExact (D ℓ) (segwitScalar k.1 e))
    (hx' : x ∈ accExact (D ℓ) (segwitScalar k.1 e')) : e = e' := by
  by_contra hne
  exact Finset.disjoint_left.mp ((hk.2.2 ℓ).2 e e' hne) hx hx'

/-- The order of a round is the one whose positions accept the challenges. -/
theorem poolOrd_eq {E h : ℕ} {rel : Finset (Fin h → Fin E)} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} {w : Digests h} {es : Fin h → Fin E}
    (hk : SegwitKeyOk D k) (hes : es ∈ rel)
    (hacc : ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ))) :
    poolOrd rel D k w = some es := by
  classical
  have hw : SegwitKeyOk D k ∧ ∃ es ∈ rel,
      ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ)) := ⟨hk, es, hes, hacc⟩
  unfold poolOrd
  split_ifs
  exact congrArg some (funext fun ℓ => acc_unique hk ℓ (hw.2.choose_spec.2 ℓ) (hacc ℓ))

/-- The payload of a round with the order `es`. -/
theorem poolSearch_eq {E h c : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (ht : 0 < h + c) (L : PoolLock E h c)
    (rel : Finset (Fin h → Fin E)) (hrel : ∀ es ∈ rel, ∃ ts, L.aim (List.ofFn es) = some ts)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) (w : Digests h)
    (es : Fin h → Fin E) (hord : poolOrd rel D k w = some es) :
    poolSearch hE Lw aux N h c ht L rel D gate H k w =
      some (L.fill (selOf hE L es)
        (fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L es i))
        (gate k.2 w (selOf hE L es)
          fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L es i))) := by
  obtain ⟨-, hes, -⟩ := poolOrd_some hord
  unfold poolSearch Script.Construction.keySearch
  rw [orderSel_of hE L (hrel es hes) _ _ _ hord]
  rfl

theorem poolSearch_isSome {E h c : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (ht : 0 < h + c) (L : PoolLock E h c)
    (rel : Finset (Fin h → Fin E)) (hrel : ∀ es ∈ rel, ∃ ts, L.aim (List.ofFn es) = some ts)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) (w : Digests h) :
    (poolSearch hE Lw aux N h c ht L rel D gate H k w).isSome = true ↔
      ∃ es, poolOrd rel D k w = some es := by
  constructor
  · intro hs
    unfold poolSearch Script.Construction.keySearch orderSel at hs
    cases ho : poolOrd rel D k w with
    | none => simp [ho] at hs
    | some es => exact ⟨es, rfl⟩
  · rintro ⟨es, hord⟩
    rw [poolSearch_eq hE Lw aux N ht L rel hrel D gate H k w es hord]
    rfl

/-! ## The simulator's draws -/

/-- The draws of the simulator: an order of the public rule `rel`, an index into the acceptance
    set of each position, the residue `z₀`, one lift bit for each digest, and the digests of the
    other hash-type bytes (zero at the byte `1`). -/
abbrev PDraw {E h : ℕ} (rel : Finset (Fin h → Fin E)) (D : Fin h → ℕ) : Type :=
  ↥rel × ((ℓ : Fin h) → Fin (legA (D ℓ) - 1 + 1)) × ZMod qS ×
    (Fin (h + 1) → Bool) × {w : Digests h // ∀ j, w j 1 = 0}

/-- The digests that the draw `r` outputs against the key `k`: the scalar of position `ℓ` is that
    of the entry `r.1.1 ℓ`. -/
noncomputable def drawOut {E h : ℕ} {rel : Finset (Fin h → Fin E)} (D : Fin h → ℕ)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (r : PDraw rel D) : Digests h :=
  wFrom D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 fun ℓ => segwitScalar k.1 (r.1.1 ℓ)

/-- What the simulator outputs from the openings `σ` that it received: the digests, with the
    scalar of each position read from its opening, and the witness `fill` of the lock. -/
noncomputable def drawFill {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c)
    {rel : Finset (Fin h → Fin E)} (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : PDraw rel D) (σ : Fin (h + c) → Bytes) :
    Script.Stack × Digests h :=
  let w := wFrom D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 fun ℓ =>
    (((scalarOf (σ (Fin.castAdd c ℓ))).getD 0 : ℕ) : ZMod qS)
  (L.fill (selOf hE L r.1.1) σ (gate p w (selOf hE L r.1.1) σ), w)

/-- The tree of the simulator for the draw `r`: request the components of the selection of its
    order one by one, then output `drawFill`. -/
noncomputable def drawTree {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c)
    {rel : Finset (Fin h → Fin E)} (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : PDraw rel D) :
    Script.SimTree Point Answer (Sel E) Bytes (h + c) (Script.Stack × Digests h) :=
  Script.SimTree.requestAll (selOf hE L r.1.1) (h + c) id (drawFill hE L D gate p r)

/-- Running a tree that requests the components of `n` one by one: it outputs `f` of the honest
    components, and has answered exactly these requests. -/
theorem run_read {E t : ℕ} {W : Type} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (ht : 0 < t)
    (n : Fin t → Sel E) (f : (Fin t → Bytes) → Script.Stack × W)
    (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    ∃ τ', (Script.SimTree.requestAll (X := Point) (V := Answer) n t id f).run
        (segwitBase Lw aux N t ht) H k Requests.empty =
      some (f fun i => (segwitBase Lw aux N t ht).sign H k i (n i), τ') ∧
      ∀ i, τ' i = some (n i, (segwitBase Lw aux N t ht).sign H k i (n i)) := by
  obtain ⟨τ', hrun, hdone, -⟩ := Script.SimTree.run_requestAll (segwitBase Lw aux N t ht)
    H k (fun _ _ _ => rfl) n t id f Requests.empty Function.injective_id fun _ => rfl
  exact ⟨τ', hrun, hdone⟩

/-- A tree that requests the components of `n` one by one and outputs a payload that `ext`
    reads back as `(n, σ)` from the openings `σ` that it received: it has answered its requests
    exactly with the components of the payload. -/
theorem requests_of_read {E t : ℕ} {W : Type} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (ht : 0 < t)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (n : Fin t → Sel E) (f : (Fin t → Bytes) → Script.Stack × W)
    (hread : ∀ σ, ext (f σ).1 = (n, σ)) (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    ∃ g w, (Script.SimTree.requestAll (X := Point) (V := Answer) n t id f).run
        (segwitBase Lw aux N t ht) H k Requests.empty =
      some ((g, w), fun i => some ((ext g).1 i, (ext g).2 i)) := by
  obtain ⟨τ', hrun, hdone⟩ := run_read Lw aux N ht n f H k
  refine ⟨(f fun i => (segwitBase Lw aux N t ht).sign H k i (n i)).1,
    (f fun i => (segwitBase Lw aux N t ht).sign H k i (n i)).2,
    hrun.trans (congrArg some (Prod.ext rfl (funext fun i => ?_)))⟩
  dsimp only
  rw [hdone i, hread]

theorem drawFill_honest {E h c : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (ht : 0 < h + c) (L : PoolLock E h c)
    {rel : Finset (Fin h → Fin E)} (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (r : PDraw rel D) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    drawFill hE L D gate k.2 r
        (fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L r.1.1 i)) =
      (L.fill (selOf hE L r.1.1)
        (fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L r.1.1 i))
        (gate k.2 (drawOut D k r) (selOf hE L r.1.1)
          fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L r.1.1 i)),
        drawOut D k r) := by
  have hs : ∀ (i : Fin (h + c)) (e : Fin E),
      (segwitBase Lw aux N (h + c) ht).sign H k i (e, 0) = k.1 e := fun _ _ => by
    simp [Malleable.Scheme.withRetry, Chain.scheme]
  simp only [drawFill, drawOut, selOf_castAdd, hs, segwitScalar]

/-- The payload of a draw reads back as the selection of its order with the openings. -/
theorem drawFill_read {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c) (hread : L.Reads hE)
    {rel : Finset (Fin h → Fin E)} (hrel : ∀ es ∈ rel, ∃ ts, L.aim (List.ofFn es) = some ts)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : Fin E → Bytes) (r : PDraw rel D) (σ : Fin (h + c) → Bytes) :
    L.ext (drawFill hE L D gate p r σ).1 = (selOf hE L r.1.1, σ) := by
  obtain ⟨ts, hts⟩ := hrel _ r.1.2
  simp only [drawFill, selOf_of_aim hE hts]
  exact hread r.1.1 ts hts σ _

end PoolSim
end Introspection.PQSB
