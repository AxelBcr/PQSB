import Introspection.Compose.AlphaLegacyBasic
import Introspection.Compose.Sim

/-! `Γ` of Theorem 2 for PQSB-legacy when the subset sizes `t_1, t_2, t_3` are pairwise
    distinct: definitions.

    The digests (`legTab`). `LegacyDigests K` is a table of 256-bit values indexed by
    `LegIdx K = Fin 5 × Finset (Fin K) × Fin 256` (separators, deleted dummies, hash-type byte);
    `legTab` is that reading, `legRes` the residue modulo `q` that Core uses.

    The signer (`legacySearch`, Section `sec:legacy-work`, `legacy_four.search`). Slot `i` has a
    pivot (`legPiv`: the `SIGHASH_ALL` digest of `Scr` for slot 0, of `Y_i` for slot `i`) and one
    place per candidate subset `X` (`legPlc X`: the digest of `V ∖ J_X`; slot 0 has the one
    candidate `∅`, the digest of `V`). Its challenge at `X` is `d = 2 (z₀ - z₁)` (`legCh`), and
    the slot keeps the first candidate in the order `legRank` whose challenge lies in the
    acceptance set `accExact (D_i) s_e` of one of its `N_i` scalars, with that scalar (`legHit`).
    Slot `i` tries the `t_i`-subsets of the list that avoid the entries of the earlier slots
    (`legCand`). `legacyPick` runs slots 0 to 3; `legacySel` is the selection of
    `LegacyShape` (`legSelOfPick`) when the key passes `LegacySignOk` (every scalar secret of the
    four vectors an opening, the acceptance sets of a vector of equal size `a_i` and pairwise
    disjoint: the hypothesis of Proposition 3); `legacyFill` writes the witness that
    `Legacy.implExt` reads back, the items that the extraction does not read from `gate`.

    Where distinct sizes enter. Slot `i` reads only its block of digests: its pivot and the
    places `(1, X, 1)` with `|X| = t_i` (slot 0: `(0, ∅, 1)` and `(1, ∅, 1)`). The four blocks are
    pairwise disjoint exactly when `t_1, t_2, t_3` are pairwise distinct (and positive). The
    number of successful values of block `i` is then the same for every outcome of slots `0` to
    `i - 1` (it depends on `T` only through `|T| = G_i`), so the success probability is at least
    `∏ θ_i` (`legTheta`), and the simulator below can write the blocks independently.

    The simulator (`legSim`). It draws `z = (j, u, f₀)` uniformly (`LegZ`): an index `j_i` of a
    scalar of each vector, an index `u_i` for each slot, and a whole table `f₀`. It requests the
    four scalar openings (`legSimTree`, first `requestList`), reads the scalars `s_i`, and builds
    the table (`legBuild`): slot by slot, the `u_i`-th table (`legDecode`) of the tables at which
    slot `i` with the one scalar `s_i` accepts a candidate (`legSimSet`) is written at the places of
    slot `i` (`legOver`), and the slot's subset is the first one that `s_i` accepts there
    (`legOneHit`). It then requests the list openings of that selection and outputs the witness
    `legacyFill` with the table. Each tree makes no query to `H`.

    The loss. `θ_i = (2^(256 m_i) - (2^256 - N_i a_i)^(m_i)) / 2^(256 m_i)` bounds the success of
    slot `i` (`m_0 = 1`, `m_i = C(K - G_i, t_i)`, `legM`; `a_i = 4 (L_{D_i-28} - L_{D_i-29})`,
    `legA`); the simulator puts mass at least `1 / (N_i θ'_i)` on each successful value of block
    `i` relative to uniform, `θ'_i = (2^(256 m_i) - (q - a_i)^(m_i)) / 2^(256 m_i)`
    (`legThetaSim` is `N_i θ'_i`). `Γ = ∏_i N_i θ'_i / θ_i` (`legacyGamma`). With digests uniform
    modulo `q` (`2^256` replaced by `q`) each factor is Proposition 3's
    `N (1 - (1 - x)^m) / (1 - (1 - N x)^m)` (`pqsb-lean`'s `SimSubset.gammaLoss`, `x = a / q`); the
    256-bit digests replace `1 - x` by `(q - a) / 2^256` in the numerator only, a factor about
    `1 + (2^256 - q) / a` per slot. -/

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-! ## The digests as a table -/

/-- The coordinates of the digests: separators, deleted dummies, hash-type byte. -/
abbrev LegIdx (K : ℕ) := Fin 5 × Finset (Fin K) × Fin 256

/-- The digests as a function of their coordinates. -/
def legTab (K : ℕ) : LegacyDigests K ≃ (LegIdx K → Fin (2 ^ 256)) where
  toFun w c := w c.1 c.2.1 c.2.2
  invFun f j X v := f (j, X, v)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The residue modulo `q` of the digest at `c`. -/
def legRes {K : ℕ} (f : LegIdx K → Fin (2 ^ 256)) (c : LegIdx K) : ZMod qS :=
  ((f c : ℕ) : ZMod qS)

theorem legDig_eq {K : ℕ} (w : LegacyDigests K) (j : Fin 5) (X : Finset (Fin K)) (v : Fin 256) :
    legDig w j X v = legRes (legTab K w) (j, X, v) := rfl

/-! ## The signer -/

/-- The pivot of slot `i`: the `SIGHASH_ALL` digest of `Scr` (slot 0, no separator) or of `Y_i`
    (slot `i`, after `i + 1` separators). -/
def legPiv {K : ℕ} (i : Fin 4) : LegIdx K := (if i = 0 then 0 else i.succ, ∅, 1)

/-- The place of the subset `X`: the `SIGHASH_ALL` digest of `V` with the dummies of `X`
    deleted. -/
def legPlc {K : ℕ} (X : Finset (Fin K)) : LegIdx K := (1, X, 1)

/-- The challenge of slot `i` at the pivot residue `z` and the place residue `v`:
    `d = 2 (z₀ - z₁)`, with `(z₀, z₁) = (V, Scr)` in slot 0 and `(Y_i, V ∖ J_X)` in slot `i`
    (Appendix `app:legacy-digests`). -/
def legCh (i : Fin 4) (z v : ZMod qS) : ZMod qS := if i = 0 then 2 * (v - z) else 2 * (z - v)

/-- The candidate subsets of slot `i` when the list entries `T` are taken: `∅` for slot 0, the
    `t_i`-subsets of the list that avoid `T` for slot `i`. -/
def legCand (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K)) :
    Finset (Finset (Fin L.K)) :=
  if i = 0 then {∅} else (Finset.univ.powersetCard (L.ti i)).filter fun X => Disjoint X T

/-- The order in which a slot tries its subsets: the number with the binary digits `X`. -/
def legRank {K : ℕ} (X : Finset (Fin K)) : ℕ := ∑ x ∈ X, 2 ^ (x : ℕ)

/-- Slot `i` with the acceptance sets `A` of its scalars, the entries `T` taken, at the digests
    `f`: the first candidate in the order `legRank` whose challenge lies in some `A e`, with
    that `e`; none if no candidate is accepted. -/
noncomputable def legHit (L : Script.Legacy) (i : Fin 4) (A : Fin (L.N i) → Finset (ZMod qS))
    (T : Finset (Fin L.K)) (f : LegIdx L.K → Fin (2 ^ 256)) :
    Option (Fin (L.N i) × Finset (Fin L.K)) := by
  classical
  exact if h : ∃ X ∈ legCand L i T,
      (∃ e, legCh i (legRes f (legPiv i)) (legRes f (legPlc X)) ∈ A e) ∧
      ∀ X' ∈ legCand L i T, (∃ e, legCh i (legRes f (legPiv i)) (legRes f (legPlc X')) ∈ A e) →
        legRank X ≤ legRank X'
    then some (h.choose_spec.2.1.choose, h.choose) else none

/-- The four slots in order: the entries of the four scalars (`off i + e`) and the subsets of
    slots 1 to 3, each slot avoiding the subsets of the earlier ones. -/
noncomputable def legacyPick (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS)) (f : LegIdx L.K → Fin (2 ^ 256)) :
    Option ((Fin 4 → ℕ) × (Fin 3 → Finset (Fin L.K))) :=
  (legHit L 0 (A 0) ∅ f).bind fun r0 =>
  (legHit L 1 (A 1) ∅ f).bind fun r1 =>
  (legHit L 2 (A 2) r1.2 f).bind fun r2 =>
  (legHit L 3 (A 3) (r1.2 ∪ r2.2) f).map fun r3 =>
    (![L.off 0 + (r0.1 : ℕ), L.off 1 + (r1.1 : ℕ), L.off 2 + (r2.1 : ℕ), L.off 3 + (r3.1 : ℕ)],
      ![r1.2, r2.2, r3.2])

/-- The scalar of entry `j` of vector `i` of the secrets `x` (`0` if it is no opening). -/
noncomputable def legScalar (L : Script.Legacy) (x : Fin (L.S + L.K) → Bytes) (i : Fin 4)
    (j : ℕ) : ZMod qS :=
  ((scalarOf (L.pAt x (L.off i + j))).getD 0 : ℕ)

/-- The honest acceptance sets of the scalars of vector `i` at the exact length `D_i`. -/
noncomputable def legSets (L : Script.Legacy) (x : Fin (L.S + L.K) → Bytes) (i : Fin 4)
    (j : Fin (L.N i)) : Finset (ZMod qS) :=
  accExact (L.D i) (legScalar L x i j)

/-- `m_i`, the subsets of slot `i`: `1` for slot 0, `C(K - G_i, t_i)` for slot `i`. -/
def legM (L : Script.Legacy) (i : Fin 4) : ℕ :=
  if i = 0 then 1 else (L.K - L.G i).choose (L.ti i)

/-- A key the signer uses (the hypothesis of Proposition 3): every scalar secret of the four
    vectors is the opening of a scalar, and the acceptance sets of a vector have the size `a_i`
    and are pairwise disjoint. -/
def LegacySignOk (L : Script.Legacy) (x : Fin (L.S + L.K) → Bytes) : Prop :=
  ∀ i : Fin 4, ∀ j : Fin (L.N i), (scalarOf (L.pAt x (L.off i + j))).isSome ∧
    (legSets L x i j).card = legA (L.D i) ∧
    ∀ j', j ≠ j' → Disjoint (legSets L x i j) (legSets L x i j')

/-- The selection of a pick: its scalars and its subsets in increasing order. -/
noncomputable def legSelOfPick (L : Script.Legacy) (h0 : 0 < L.N 0)
    (r : (Fin 4 → ℕ) × (Fin 3 → Finset (Fin L.K))) : Fin (4 + L.tsum) → Sel (L.S + L.K) :=
  legacySelOf L h0 r.1 fun j => ((r.2 j).sort (· ≤ ·)).map Fin.val

/-- One round of the signer at the digests `w`: the pick at the honest acceptance sets, for a
    key that passes `LegacySignOk`. -/
noncomputable def legacySel (L : Script.Legacy) (h0 : 0 < L.N 0)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (w : LegacyDigests L.K) :
    Option (Fin (4 + L.tsum) → Sel (L.S + L.K)) := by
  classical
  exact if LegacySignOk L k.1 then
    (legacyPick L (legSets L k.1) (legTab L.K w)).map (legSelOfPick L h0) else none

/-- The items of a witness that the extraction does not read: `gate p w n σ i r` is item `r` of
    slot `i`, `A, B, T` for `r = 0, 1, 2` and the key of the `k`-th dummy for `r = 3 + k`. -/
abbrev LegGate (L : Script.Legacy) :=
  (Fin (L.S + L.K) → Bytes) → LegacyDigests L.K → (Fin (4 + L.tsum) → Sel (L.S + L.K)) →
    (Fin (4 + L.tsum) → Bytes) → ℕ → ℕ → Bytes

/-- The witness below the co-signature for the selection `n` with the openings `σ`, top first:
    slot 0's `A, T, B, Σ, mi`, then the groups of slots 1 to 3 (indices, openings, keys,
    `B, A, T, Σ, mi`). Slot `i`'s scalar is component `i + G_i`, its `k`-th list entry component
    `i + G_i + 1 + k`; `mi` is the position of the scalar's commitment in the region that the
    extraction sees (`Legacy.target`), the index of the `k`-th selector `k + 3` plus the position
    of the entry's commitment in the list (`Legacy.es`). -/
noncomputable def legacyFill (L : Script.Legacy) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (w : LegacyDigests L.K) (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (σ : Fin (4 + L.tsum) → Bytes) : Script.Stack :=
  let it : ℕ → ℕ → Bytes := gate p w n σ
  let sel : ℕ → ℕ := fun c => (((List.ofFn n).getD c (n ⟨0, by omega⟩)).1 : ℕ)
  let sig : ℕ → Bytes := fun c => (List.ofFn σ).getD c Script.empty
  let pos : ℕ → ℕ := fun i => i + L.G i
  let xs : ℕ → List ℕ := fun i => (List.range (L.ti i)).map fun k => sel (pos i + 1 + k) - L.S
  let u : ℕ → List ℕ := fun i => ((List.range (i - 1)).map fun a => xs (a + 1)).flatten
  let sc : ℕ → List ℕ := fun i =>
    (L.vecs 1 4).filter fun x => x ∉ (List.range (i - 1)).map fun a => sel (pos (a + 1))
  let mi : ℕ → ℕ := fun i => (Script.Impl.region L.K (u i) (sc i)).idxOf (.sc (sel (pos i)))
  let idx : ℕ → ℕ → ℕ := fun i k =>
    k + 3 + (Script.Impl.auxTags L.K (u i ++ (xs i).take k)).idxOf (.com ((xs i).getD k 0))
  let grp : ℕ → Script.Stack := fun i =>
    ((List.range (L.ti i)).reverse.map fun k => Script.encode ((idx i k : ℕ) : ℤ)) ++
    ((List.range (L.ti i)).reverse.map fun k => sig (pos i + 1 + k)) ++
    ((List.range (L.ti i)).reverse.map fun k => it i (3 + k)) ++
    [it i 1, it i 0, it i 2, sig (pos i), Script.encode ((mi i : ℕ) : ℤ)]
  [it 0 0, it 0 2, it 0 1, sig 0, Script.encode ((sel 0 : ℕ) : ℤ)] ++ grp 1 ++ grp 2 ++ grp 3

/-- The signer of PQSB-legacy (Section `sec:legacy-work`) as the search of Construction 2 on
    `legacyBase`. -/
noncomputable def legacySearch (L : Script.Legacy) (h0 : 0 < L.N 0) {A : Type} (N Lw : ℕ)
    (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (gate : LegGate L) :
    (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) →
      LegacyDigests L.K → Option Script.Stack :=
  Script.Construction.keySearch (legacyBase L N Lw n aux cell (4 + L.tsum) (by omega))
    (legacySel L h0) (legacyFill L gate)

/-! ## The loss -/

/-- `θ_i`: a lower bound on the success probability of slot `i`. -/
noncomputable def legTheta (L : Script.Legacy) (i : Fin 4) : ℝ≥0∞ :=
  (((2 ^ 256) ^ legM L i - (2 ^ 256 - L.N i * legA (L.D i)) ^ legM L i : ℕ) : ℝ≥0∞) /
    (((2 ^ 256) ^ legM L i : ℕ) : ℝ≥0∞)

/-- `N_i θ'_i`: the simulator puts mass at least `1 / (N_i θ'_i)` times uniform on each
    successful value of block `i`. -/
noncomputable def legThetaSim (L : Script.Legacy) (i : Fin 4) : ℝ≥0∞ :=
  (L.N i : ℝ≥0∞) * (((2 ^ 256) ^ legM L i - (qS - legA (L.D i)) ^ legM L i : ℕ) : ℝ≥0∞) /
    (((2 ^ 256) ^ legM L i : ℕ) : ℝ≥0∞)

/-- **`Γ` of PQSB-legacy**: `∏_i N_i θ'_i / θ_i`, the product of the slots' factors. -/
noncomputable def legacyGamma (L : Script.Legacy) : ℝ≥0∞ := ∏ i, legThetaSim L i / legTheta L i

/-! ## The simulator -/

/-- The range of the index that the simulator draws for slot `i`: the number of tables at which
    slot `i` with one scalar accepts, at most
    `2^(256 (|LegIdx| - m_i)) (2^(256 m_i) - (q - a_i)^(m_i))`. -/
def legNmax (L : Script.Legacy) (i : Fin 4) : ℕ :=
  (2 ^ 256) ^ (Fintype.card (LegIdx L.K) - legM L i) *
    ((2 ^ 256) ^ legM L i - (qS - legA (L.D i)) ^ legM L i)

/-- The simulator's draws: a scalar index of each vector, an index for each slot, a table. -/
abbrev LegZ (L : Script.Legacy) :=
  ((i : Fin 4) → Fin (L.N i - 1 + 1)) × ((i : Fin 4) → Fin (legNmax L i - 1 + 1)) ×
    (LegIdx L.K → Fin (2 ^ 256))

noncomputable instance (L : Script.Legacy) : SampleableType (LegZ L) :=
  SampleableType.ofFintype _

/-- The table `g` at the places of slot `i`'s candidates of `T`, `F` elsewhere. -/
def legOver (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K))
    (g F : LegIdx L.K → Fin (2 ^ 256)) : LegIdx L.K → Fin (2 ^ 256) :=
  fun c => if c ∈ (legCand L i T).image legPlc then g c else F c

/-- The tables at which slot `i` with the one scalar `s`, the candidates of `T` and the pivot
    residue `z` accepts some candidate. -/
noncomputable def legSimSet (L : Script.Legacy) (i : Fin 4) (s : ZMod qS) (T : Finset (Fin L.K))
    (z : ZMod qS) : Finset (LegIdx L.K → Fin (2 ^ 256)) := by
  classical
  exact Finset.univ.filter fun g =>
    ∃ X ∈ legCand L i T, legCh i z (legRes g (legPlc X)) ∈ accExact (L.D i) s

/-- The `u`-th element of `S` (in the order of `Finset.equivFin`), `d` past the end. -/
noncomputable def legDecode {α : Type} (S : Finset α) (u : ℕ) (d : α) : α :=
  if h : u < S.card then (S.equivFin.symm ⟨u, h⟩ : α) else d

/-- The acceptance sets of slot `i` when only the scalar `j` (with value `s`) is known. -/
noncomputable def legOne (L : Script.Legacy) (i : Fin 4) (j : ℕ) (s : ZMod qS) :
    Fin (L.N i) → Finset (ZMod qS) :=
  fun j' => if (j' : ℕ) = j then accExact (L.D i) s else ∅

/-- Some candidate of slot `i` (`∅` if there is none). -/
noncomputable def legDefault (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K)) :
    Finset (Fin L.K) := by
  classical
  exact if h : (legCand L i T).Nonempty then h.choose else ∅

/-- The subset of slot `i` with the one scalar `j`, `legDefault` if it accepts none. -/
noncomputable def legOneHit (L : Script.Legacy) (i : Fin 4) (j : ℕ) (s : ZMod qS)
    (T : Finset (Fin L.K)) (F : LegIdx L.K → Fin (2 ^ 256)) : Finset (Fin L.K) :=
  ((legHit L i (legOne L i j s) T F).map Prod.snd).getD (legDefault L i T)

/-- The table and the subsets that the simulator builds from the scalar indices `j`, the
    scalars `s`, the indices `u` and the table `f₀`: slot by slot, the `u_i`-th table of
    `legSimSet` at slot `i`'s places, and slot `i`'s subset with its one scalar. -/
noncomputable def legBuild (L : Script.Legacy) (j : Fin 4 → ℕ) (s : Fin 4 → ZMod qS)
    (u : Fin 4 → ℕ) (f₀ : LegIdx L.K → Fin (2 ^ 256)) :
    (LegIdx L.K → Fin (2 ^ 256)) × (Fin 3 → Finset (Fin L.K)) :=
  let step : Fin 4 → Finset (Fin L.K) → (LegIdx L.K → Fin (2 ^ 256)) →
      LegIdx L.K → Fin (2 ^ 256) := fun i T F =>
    legOver L i T (legDecode (legSimSet L i (s i) T (legRes f₀ (legPiv i))) (u i) f₀) F
  let F1 := step 1 ∅ (step 0 ∅ f₀)
  let X1 := legOneHit L 1 (j 1) (s 1) ∅ F1
  let F2 := step 2 X1 F1
  let X2 := legOneHit L 2 (j 2) (s 2) X1 F2
  let F3 := step 3 (X1 ∪ X2) F2
  (F3, ![X1, X2, legOneHit L 3 (j 3) (s 3) (X1 ∪ X2) F3])

/-- Default subsets of the right sizes (the simulator's first requests read only the scalar
    components of a selection, which do not depend on the subsets). -/
noncomputable def legDefXs (L : Script.Legacy) : Fin 3 → Finset (Fin L.K) :=
  let X1 := legDefault L 1 ∅
  let X2 := legDefault L 2 X1
  ![X1, X2, legDefault L 3 (X1 ∪ X2)]

/-- The simulator's selection: the scalars `off i + j_i` and the subsets `X`. -/
noncomputable def legSimSel (L : Script.Legacy) (h0 : 0 < L.N 0) (j : Fin 4 → ℕ)
    (X : Fin 3 → Finset (Fin L.K)) : Fin (4 + L.tsum) → Sel (L.S + L.K) :=
  legSelOfPick L h0 (fun i => L.off i + j i, X)

/-- The scalars of the secrets `x` at the scalar indices `j`. -/
noncomputable def legSimScal (L : Script.Legacy) (x : Fin (L.S + L.K) → Bytes) (j : Fin 4 → ℕ) :
    Fin 4 → ZMod qS :=
  fun i => legScalar L x i (j i)

/-- The simulator's tree at the draws `z`: request the four scalar openings, build the table,
    request the list openings of the selection, output the witness with the table. -/
noncomputable def legSimTree (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (z : LegZ L) :
    Script.SimTree Point Answer (Sel (L.S + L.K)) Bytes (4 + L.tsum)
      (Script.Stack × LegacyDigests L.K) :=
  let j : Fin 4 → ℕ := fun i => z.1 i
  let n₁ := legSimSel L h0 j (legDefXs L)
  Script.SimTree.requestList n₁
    ((List.finRange (4 + L.tsum)).filter fun c => ((n₁ c).1 : ℕ) < L.S) [] fun acc =>
    let s : Fin 4 → ZMod qS := fun i =>
      ((scalarOf (Script.lookupSel acc (L.toSel h0 (L.off i + j i, 0)) Script.empty)).getD 0 : ℕ)
    let b := legBuild L j s (fun i => z.2.1 i) z.2.2
    let n := legSimSel L h0 j b.2
    Script.SimTree.requestList n
      ((List.finRange (4 + L.tsum)).filter fun c => L.S ≤ ((n c).1 : ℕ)) acc fun acc' =>
      .done (legacyFill L gate p ((legTab L.K).symm b.1) n
        (fun c => Script.lookupSel acc' (n c) Script.empty), (legTab L.K).symm b.1)

/-- The simulator of PQSB-legacy: one uniform draw `z`, then `legSimTree`. -/
noncomputable def legSim (L : Script.Legacy) (h0 : 0 < L.N 0) (gate : LegGate L) :
    Script.Simulator Point Answer (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes
      (4 + L.tsum) Script.Stack (LegacyDigests L.K) :=
  fun p => legSimTree L h0 gate p <$> ($ᵗ (LegZ L))

end Introspection.PQSB
