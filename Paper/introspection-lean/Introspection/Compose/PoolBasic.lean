import Introspection.Compose.LockBasic
import Introspection.Compose.AlphaPool
import Introspection.Compose.LockReal

/-! A lock with a pool rule, the interface that the in-flight theorems read (`PoolLock`): the
    lock with pins (`pinsLock`, `Compose/PoolPins.lean`) and the lock with tags (`tagsPool`,
    `Compose/TagsBridge.lean`) are its instances. Definitions.

    A `PoolLock E h c` for `E` commitments, `h` positions and `c` further entries (the pins'
    or the groups' tags) holds:
    * `lock p`: the lock script for the commitments `p`; `g0`, the position of its first
      gate's first opcode; `item i`, the first witness item of position `i`'s group (top
      first), whose items `item i + 1, ..., item i + 4` are `B, Σ, A, T`;
    * `rule es ts`: the rule accepts the entries `es` at the positions and `ts` for the
      further entries; `aim es`: the further entries that the signer uses for the order `es`
      (the pins' entries of the pool rule; for the lock with tags the tags that its solver
      finds, any choice that the rule accepts);
    * `ext`: the reading of a witness as a selection (positions at depth 0, the further entries
      at depth 1, `segwitSel`) and its openings and tags; `fill n s bat`: the witness that the
      signer writes for the selection `n`, the openings and tags `s` and the gate items `bat i`
      of position `i`; `pad s`: a witness with the openings `s` and nothing else.

    Its properties: `Impl` (the selection argument as `ext` reads it: `Script.segwit_impl` for
    pins, `Script.tags_impl` for tags), `AimOk` (the signer's further entries are accepted),
    `Reads` (`ext` reads back what `fill` writes for every order that `aim` serves), `Pads`.

    The signer of Proposition 3, case 1, for any pool lock: `poolRel` (distinct position
    entries whose disclosure leaves at most `μ` by the count `cnt`, the signer's cap),
    `poolOrd` (the order of a round, `segwitOrd`'s), `orderSel` (the selection of an order with
    its further entries), `poolSearch`, `poolConA` (Construction 2 with the ECDSA checks of
    `segwitChecks` from `g0`), `poolConRealA` (against the real builder). `orderCount L G Tg`:
    the orders of the gate entries `G` that the rule accepts with further entries in `Tg`, what
    a forger can use (`pqsb-lean`'s `arrangementCount` for pins). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- A lock with a pool rule, `E` commitments, `h` positions and `c` further entries. -/
structure PoolLock (E h c : ℕ) where
  lock : (Fin E → Bytes) → List Script.Op
  g0 : ℕ
  item : ℕ → ℕ
  rule : List (Fin E) → List (Fin E) → Prop
  aim : List (Fin E) → Option (List (Fin E))
  ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes)
  fill : (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → (ℕ → Bytes × Bytes × Bytes) →
    Script.Stack
  pad : (Fin (h + c) → Bytes) → Script.Stack

namespace PoolLock
variable {E h c : ℕ}

/-- The selection argument of a pool lock, as `ext` reads it, for the gate lengths `lims`: every
    witness `g ++ [cs]` that `lock p` accepts, under signature checks that obey Core's key rule
    and 20-byte commitments, has `5h + c` items above `cs` and reads as the selection of
    distinct entries `es` (positions) and `ts` (further entries) that the rule accepts; position
    `i`'s opening is the item `item i + 2`, its HASH160 is `p es[i]`; the further entry `j`'s
    item has RIPEMD160 `p ts[j]`; and the gate of position `i`, its first opcode at `g0 + 14 i`,
    passes on the items `item i + 1, ..., item i + 4`. -/
def Impl (hE : 0 < E) (L : PoolLock E h c) (lims : List ℕ) : Prop :=
  ∀ env : Script.Env, Script.KeyLen env.sigOk → ∀ p : Fin E → Bytes,
    (∀ e, (p e).val.length = 20) → ∀ g cs, Script.AcceptsWitness env (L.lock p) (g ++ [cs]) →
      g.length = 5 * h + c ∧ ∃ es ts : List (Fin E), es.length = h ∧ ts.length = c ∧
        (es ++ ts).Nodup ∧ L.rule es ts ∧ (L.ext g).1 = segwitSel hE h c es ts ∧
        (∀ i : Fin h, (L.ext g).2 (Fin.castAdd c i) = g.getD (L.item i + 2) Script.empty ∧
          Script.hash160 env.H ((L.ext g).2 (Fin.castAdd c i)) = p (es.getD i ⟨0, hE⟩)) ∧
        (∀ j : Fin c,
          Script.ripemd160 env.H ((L.ext g).2 (Fin.natAdd h j)) = p (ts.getD j ⟨0, hE⟩)) ∧
        ∀ i (hi : i < lims.length), Script.GateOk env (L.g0 + 14 * i) lims[i]
          (g.getD (L.item i + 1) Script.empty) (g.getD (L.item i + 2) Script.empty)
          (g.getD (L.item i + 3) Script.empty) (g.getD (L.item i + 4) Script.empty)

/-- The signer's further entries for an order of the `h` positions are `c`, and the rule
    accepts them. -/
def AimOk (L : PoolLock E h c) : Prop :=
  ∀ (es : Fin h → Fin E) ts, L.aim (List.ofFn es) = some ts →
    ts.length = c ∧ L.rule (List.ofFn es) ts

/-- `ext` reads back what `fill` writes, at every order that `aim` serves. -/
def Reads (hE : 0 < E) (L : PoolLock E h c) : Prop :=
  ∀ (es : Fin h → Fin E) ts, L.aim (List.ofFn es) = some ts → ∀ s bat,
    L.ext (L.fill (segwitSel hE h c (List.ofFn es) ts) s bat) =
      (segwitSel hE h c (List.ofFn es) ts, s)

/-- `ext` reads back the openings of `pad`, at the selection that it reads from no item. -/
def Pads (L : PoolLock E h c) : Prop := ∀ s, L.ext (L.pad s) = ((L.ext []).1, s)

end PoolLock

/-! ## The signer -/

/-- The orders of the gate entries `G` that the rule accepts with further entries in `Tg`. -/
noncomputable def orderCount {E h c : ℕ} (L : PoolLock E h c) (G Tg : Finset (Fin E)) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin h → Fin E => Function.Injective f ∧
    Finset.univ.image f = G ∧ ∃ ts, L.rule (List.ofFn f) ts ∧ ∀ t ∈ ts, t ∈ Tg).card

/-- The public rule of the signer: distinct entries at the `h` positions that `aim` serves, whose
    disclosure counts at most `μ` by `cnt` (the cap). -/
noncomputable def poolRel {E h c : ℕ} (L : PoolLock E h c)
    (cnt : Finset (Fin E) → Finset (Fin E) → ℕ) (μ : ℕ) : Finset (Fin h → Fin E) := by
  classical
  exact Finset.univ.filter fun es => Function.Injective es ∧ ∃ ts,
    L.aim (List.ofFn es) = some ts ∧ cnt (Finset.univ.image es) ts.toFinset ≤ μ

/-- One round of the signer at the digests `w`: the order of the rule `rel` whose every position
    accepts its challenge, for a key with `SegwitKeyOk` (`segwitOrd` for any rule). -/
noncomputable def poolOrd {E h : ℕ} (rel : Finset (Fin h → Fin E)) (D : Fin h → ℕ)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (w : Digests h) : Option (Fin h → Fin E) := by
  classical
  exact if hw : SegwitKeyOk D k ∧ ∃ es ∈ rel,
      ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ))
    then some hw.2.choose else none

theorem segwitOrd_eq_poolOrd {E c h μ : ℕ} (D : Fin h → ℕ) :
    (segwitOrd c h μ D : (Fin E → Bytes) × (Fin E → Bytes) → Digests h → Option (Fin h → Fin E))
      = poolOrd (segwitRel E c h μ) D := rfl

/-- The selection of the order `ord p w` with the further entries that `aim` gives, none when
    it gives none (`segwitOrderSel` for any rule). -/
def orderSel {P W : Type} {E : ℕ} (hE : 0 < E) (h c : ℕ)
    (aim : List (Fin E) → Option (List (Fin E))) (ord : P → W → Option (Fin h → Fin E))
    (p : P) (w : W) : Option (Fin (h + c) → Sel E) :=
  (ord p w).bind fun o => (aim (List.ofFn o)).map fun ts => segwitSel hE h c (List.ofFn o) ts

theorem segwitOrderSel_eq_orderSel {P W : Type} {E : ℕ} (hE : 0 < E) (h c : ℕ)
    (ord : P → W → Option (Fin h → Fin E)) :
    segwitOrderSel hE h c ord =
      orderSel hE h c (fun es => (Script.poolRun c 0 (List.finRange E) es).map Prod.fst) ord := by
  funext p w
  simp only [segwitOrderSel, orderSel, Option.map_map]
  rfl

/-- The signer of a pool lock as the search of Construction 2 on `segwitBase`: the order of
    `poolOrd`, its further entries by `aim` (`orderSel`), the witness `fill` with the gate items
    of `gate`. -/
noncomputable def poolSearch {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (L : PoolLock E h c)
    (rel : Finset (Fin h → Fin E)) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :
    (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → Digests h → Option Script.Stack :=
  Script.Construction.keySearch (segwitBase Lw aux N (h + c) ht)
    (orderSel hE h c L.aim (poolOrd rel D)) fun p w n s => L.fill n s (gate p w n s)

/-- The signer's payload carries the honest openings and tags of its selection. -/
theorem poolSearch_sign {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (L : PoolLock E h c)
    (hread : L.Reads hE) (rel : Finset (Fin h → Fin E)) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :
    ∀ H k w g, poolSearch hE Lw aux N h c ht L rel D gate H k w = some g →
      (L.ext g).2 = fun i => (segwitBase Lw aux N (h + c) ht).sign H k i ((L.ext g).1 i) :=
  Script.Construction.keySearch_sign _ _ _ _ fun k w n hn s => by
    obtain ⟨o, -, hn⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact hread o ts hts s _

/-- Construction 2 on a pool lock with the ECDSA checks of `segwitChecks` (gates from `L.g0`,
    exact lengths `D`), the signer `poolSearch` with the rule `poolRel L cnt μ`, and `L.ext`. -/
noncomputable abbrev poolConA {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ)
    (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (L : PoolLock E h c) (cnt : Finset (Fin E) → Finset (Fin E) → ℕ)
    (hread : L.Reads hE) :=
  lockCon Lw aux N (h + c) ht (segwitChecks C key h L.g0) L.lock
    (poolSearch hE Lw aux N h c ht L (poolRel L cnt μ) D gate) L.ext
    (poolSearch_sign hE Lw aux N h c ht L hread (poolRel L cnt μ) D gate)

/-- `poolConA` against the real builder (its signer at the cap `0`: it reads no key
    generation, so every cap gives the same signer). -/
noncomputable abbrev poolConRealA {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (h c : ℕ)
    (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (L : PoolLock E h c) (cnt : Finset (Fin E) → Finset (Fin E) → ℕ)
    (hread : L.Reads hE) :=
  lockConReal Lw aux (h + c) ht (segwitChecks C key h L.g0) L.lock
    (poolSearch hE Lw aux 0 h c ht L (poolRel L cnt μ) D gate) L.ext
    (poolSearch_sign hE Lw aux 0 h c ht L hread (poolRel L cnt μ) D gate)

end Introspection.PQSB
