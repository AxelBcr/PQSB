import Introspection.Malleable.Chain.KdfBasic

/-! Favilla (issue #7 of PQSB): a hardware key derives the secrets of a lock from its recovery
    words through three levels of a keyed hash, draws each scalar by rejection sampling within
    its cell, and gives a phone the top bits of every scalar. Definitions and the facts shared
    by the proof files. The model follows the description of issue #7, not the source of
    the KEY (`pqv.c`, not checked).

    Oracle. One uniform oracle `H : Pt D Mn Y J → Y` on tagged points (`Pt`): the chain points
    `D` (`chainPt enc`, the hash functions of the links) and the inputs of the three levels of
    the key derivation, each level with a tag of its own: `seedPt m` for the recovery words
    `m : Mn`, `rootPt k` and `itemPt k j`.

    Key generation (`favKeygen`). Draw `m ← mnemonic`; `k₁ = H (seedPt m)` is the BIP-39 seed
    (PBKDF2 as one call), `k₂ = H (rootPt k₁)` the root, and the value of the item `j : J` is
    `H (itemPt k₂ j)`. The secrets are `xOf v` of the values `v`, with their commitments
    (`keyOf`). Signing, verification and the variants are those of `Chain.scheme`
    (`keyScheme`).

    Secrets of Favilla (`favSecrets`). The items are `Item I E C`: the cell-order items `I` and,
    for each entry `i` and counter `c ≤ C`, the scalar item `(i, c)`. The cells
    `cellsOf cells v` are any function of the cell-order values. The scalar of entry `i`
    (`scalars`) is the first value of its items `(i, c)` that lies in the free part `free γ` of
    its cell, else the value of `(i, C)` (`pick`), and its secret is `derive` of it.

    KDF step. `realKeygen seed pt K` draws `s ← seed` and returns `K (fun j => H (pt s j)) H`,
    where `K u` reads the oracle only off the points of every seed (`ReadsOff`);
    `idealKeygen K` returns `K u H` for independent uniform values `u` (`draw`). The two leak
    games differ only when the adversary queries a point `pt s j` of the drawn seed (`SwapHit`
    in `swapGame`). Favilla is three such steps (`favKeygen_eq`, `idealKeygen_seed`,
    `idealKeygen_root`), and the last ideal key generation is `Chain.scheme` with `favSecrets`
    (`keyScheme_idealKeygen`). The seed of the second and third steps is `unitDraw`, of
    guessing probability `1/|Y|` (`prEvent_unitDraw`).

    Blocks. `blk : Y → Λb` cuts the values into blocks; in the proofs every block lies inside
    or outside each free part. `blockLaw` is the law of the blocks of the scalars,
    `blockSecrets derive b` the secrets of independent uniform scalars in the blocks `b`
    (`blockUniform`), and `epsBlock b` the sum over the entries of one over the size of
    their block.

    Proof plan of the main theorems (`PQSB/Favilla.lean`).
    * `FavSwap`: one KDF step (`swap_le`), and the same without the adversary for events of
      the key alone (`keyEvent_eq`). `FavHit`: `Pr[SwapHit] ≤ Q·κ` (`hit_le`).
    * `FavSymm`: the point mass of the scalars is the same on vectors of scalars with the
      same blocks (`scalars_const`), and a scalar takes a value `y` with probability at most
      `Pr[y in its free part]/m + 1/|Y|` (`scalars_mass_le`).
    * `FavBlock`: a law whose point mass is constant on blocks is the law of its block
      followed by a uniform element of the block (`eq_blockMix`); so `favSecrets` is
      `blockLaw` followed by `blockSecrets` (`favSecrets_eq_mix`).
    * `FavGuess`: `GuessBound (blockSecrets derive b) (epsBlock b)`.
    * `FavMass`: the average of `epsBlock` under `blockLaw` is at most
      `E·(nIn/m + nAll/|Y|)`, for at most `nIn` blocks meeting a free part and `nAll` blocks.
    * `FavLeak`: per-leak bounds `c₀ + K·ε l`, averaged over the leak. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

/-! ## Key generation through the oracle -/

section keygen
variable {S J B D Y : Type} {E t : ℕ}

/-- `K` reads the oracle only off the points `pt s j`: two oracles that agree off them give the
    same value. -/
def ReadsOff {α : Type} (pt : S → J → D) (K : (D → Y) → α) : Prop :=
  ∀ H H' : D → Y, (∀ y, (∀ s j, pt s j ≠ y) → H y = H' y) → K H = K H'

/-- Independent uniform values of the items `J`. -/
noncomputable def draw (J Y : Type) [Fintype J] [SampleableType Y] : ProbComp (J → Y) :=
  $ᵗ (J → Y)

/-- Key generation that reads the oracle at the points `pt s j` of a seed `s ← seed`. -/
def realKeygen (seed : ProbComp S) (pt : S → J → D)
    (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B)) (H : D → Y) :
    ProbComp ((Fin E → B) × (Fin E → B)) := do
  let s ← seed
  return K (fun j => H (pt s j)) H

/-- `realKeygen` with independent uniform values in place of the answers `H (pt s j)`. -/
noncomputable def idealKeygen [Fintype J] [SampleableType Y]
    (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B)) (H : D → Y) :
    ProbComp ((Fin E → B) × (Fin E → B)) := do
  let u ← draw J Y
  return K u H

section scheme
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  [DecidableEq B] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The chain scheme with the key generation `kg`. Signing, verification and the variants are
    those of `Chain.scheme`; its distribution `secrets` is never read. -/
def keyScheme (kg : (D → Y) → ProbComp ((Fin E → B) × (Fin E → B))) :
    Scheme D Y ((Fin E → B) × (Fin E → B)) (Fin E → B) (Sel E) B t :=
  { Chain.scheme len enc dec secrets allowed adm ht with keygen := kg }

/-- The scheme with the key generation `kg` runs as the chain scheme. -/
theorem run_keyScheme (kg : (D → Y) → ProbComp ((Fin E → B) × (Fin E → B)))
    (secrets' : ProbComp (Fin E → B)) (H : D → Y) (k : (Fin E → B) × (Fin E → B))
    (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) :
    run (keyScheme len enc dec secrets allowed adm ht kg) H k a τ =
      run (Chain.scheme len enc dec secrets' allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

/-- A win against the scheme with the key generation `kg` is a win against the chain
    scheme. -/
theorem wins_keyScheme (kg : (D → Y) → ProbComp ((Fin E → B) × (Fin E → B)))
    (secrets' : ProbComp (Fin E → B)) (H : D → Y) (k : (Fin E → B) × (Fin E → B))
    (a : Tree D Y (Sel E) B t) :
    wins (keyScheme len enc dec secrets allowed adm ht kg) H k a ↔
      wins (Chain.scheme len enc dec secrets' allowed adm ht) H k a := by
  unfold wins
  rw [run_keyScheme len enc dec secrets allowed adm ht kg secrets']
  rfl

/-- The game after a KDF step: the seed, the oracle, uniform values `u`, and the tree that the
    adversary draws from the commitments and the leak of the key `K u H`. Only `SwapHit`
    reads the seed. -/
noncomputable def swapGame [Fintype D] [DecidableEq D] [Fintype J] [SampleableType Y]
    {Λ : Type} (seed : ProbComp S) (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B))
    (leak : (Fin E → B) × (Fin E → B) → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) :
    ProbComp (S × (D → Y) × (J → Y) × Tree D Y (Sel E) B t) := do
  let s ← seed
  let H ← $ᵗ (D → Y)
  let u ← draw J Y
  let a ← adv ((K u H).2, leak (K u H))
  return (s, H, u, a)

/-- The adversary queries the point `pt s j` of some item under the seed `s`, in the run
    against the oracle `H` and the key `K u H`. -/
def SwapHit (pt : S → J → D) (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B)) (s : S)
    (H : D → Y) (u : J → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  ∃ j, pt s j ∈ queries (Chain.scheme len enc dec secrets allowed adm ht) H (K u H) a
    Requests.empty

end scheme

/-- Walks read the oracle only at chain points. -/
theorem walk_congr {enc : Fin E → ℕ → B → D} (dec : Fin E → ℕ → Y → B) {H H' : D → Y}
    (h : ∀ e k b, H (enc e k b) = H' (enc e k b)) (e : Fin E) (d j : ℕ) (b : B) :
    walk enc dec H e d j b = walk enc dec H' e d j b := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk_succ, walk_succ, ih, h]

/-- Commitments read the oracle only at chain points. -/
theorem pkOf_congr (len : Fin E → ℕ) {enc : Fin E → ℕ → B → D} (dec : Fin E → ℕ → Y → B)
    {H H' : D → Y} (h : ∀ e k b, H (enc e k b) = H' (enc e k b)) (x : Fin E → B) :
    pkOf len enc dec H x = pkOf len enc dec H' x :=
  funext fun e => walk_congr dec h e 0 (len e) (x e)

end keygen

/-! ## The leak game -/

section leak
variable {B D Y K Λ : Type} {E t : ℕ} [Fintype D] [DecidableEq D] [SampleableType Y]

/-- A win has pairwise distinct commitments, or the key has two equal commitments. -/
theorem advantageLeak_le (sch : Scheme D Y K (Fin E → B) (Sel E) B t) (leak : K → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) :
    advantageLeak sch leak adv ≤ advantageLeakDistinct sch leak adv +
      Pr{let H ← $ᵗ (D → Y); let k ← sch.keygen H}[¬ Function.Injective (sch.pk k)] := by
  unfold advantageLeak advantageLeakDistinct
  refine (prEvent_mono_of_support _ _ (fun w => (wins sch w.1 w.2.1 w.2.2 ∧
    Function.Injective (sch.pk w.2.1)) ∨ ¬ Function.Injective (sch.pk w.2.1))
    fun w _ h => ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (le_of_eq ?_)))
  · by_cases hi : Function.Injective (sch.pk w.2.1)
    exacts [Or.inl ⟨h, hi⟩, Or.inr hi]
  · simp only [experimentLeak, prEvent_norm]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
    exact OracleComp.prEvent_bind_const _ _

end leak

/-! ## Favilla -/

section favilla
variable {Mn J B D Y : Type} {E : ℕ}

/-- The points of the oracle in Favilla: the chain points, then the inputs of the three levels
    of the key derivation, each level with a tag of its own. -/
abbrev Pt (D Mn Y J : Type) := D ⊕ Mn ⊕ Y ⊕ (Y × J)

/-- Equality of points is decidable (one instance for the whole sum keeps instance terms
    small). -/
instance [DecidableEq D] [DecidableEq Mn] [DecidableEq Y] [DecidableEq J] :
    DecidableEq (Pt D Mn Y J) :=
  inferInstanceAs (DecidableEq (D ⊕ Mn ⊕ Y ⊕ (Y × J)))

instance [Fintype D] [Fintype Mn] [Fintype Y] [Fintype J] : Fintype (Pt D Mn Y J) :=
  inferInstanceAs (Fintype (D ⊕ Mn ⊕ Y ⊕ (Y × J)))

/-- Link `k` of entry `e` hashes `b` at the chain point `enc e k b`. -/
def chainPt (enc : Fin E → ℕ → B → D) (e : Fin E) (k : ℕ) (b : B) : Pt D Mn Y J :=
  .inl (enc e k b)

/-- The point of the recovery words `m`: their BIP-39 seed (PBKDF2, as one call). -/
def seedPt (m : Mn) : Pt D Mn Y J := .inr (.inl m)

/-- The point of the seed `k`: its root, `HMAC-SHA512` keyed by the lock's label. -/
def rootPt (k : Y) : Pt D Mn Y J := .inr (.inr (.inl k))

/-- The point of the item `j` under the root `k`: `HMAC-SHA512(k, tag | vault | level | item |
    counter)`, read as its first 32 bytes. -/
def itemPt (k : Y) (j : J) : Pt D Mn Y J := .inr (.inr (.inr (k, j)))

/-- The seed of the second and third levels: the answer at one point. -/
noncomputable def unitDraw [SampleableType Y] : ProbComp Y :=
  (fun u => u ()) <$> draw Unit Y

/-- A uniform answer takes each value with probability `1/|Y|`. -/
theorem prEvent_unitDraw [Fintype Y] [SampleableType Y] (c : Y) :
    Pr{let k ← unitDraw}[k = c] = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have h : ∀ u : Unit → Y, (u () = c) = (u = fun _ => c) := fun u =>
    propext ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [unitDraw, draw, prEvent_map, h]
  rw [@SampleableType.prEvent_uniformSample_eq_singleton (Unit → Y) instSampleableTypePiFintype]
  simp

theorem seedPt_injective :
    Function.Injective (Function.uncurry fun (m : Mn) (_ : Unit) => (seedPt m : Pt D Mn Y J)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

theorem rootPt_injective :
    Function.Injective (Function.uncurry fun (k : Y) (_ : Unit) => (rootPt k : Pt D Mn Y J)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

theorem itemPt_injective : Function.Injective (Function.uncurry (itemPt : Y → J → Pt D Mn Y J)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (xOf : (J → Y) → Fin E → B)

theorem seedPt_ne (m : Mn) (e : Fin E) (k : ℕ) (b : B) :
    (seedPt m : Pt D Mn Y J) ≠ chainPt enc e k b := nofun

theorem rootPt_ne (r : Y) (e : Fin E) (k : ℕ) (b : B) :
    (rootPt r : Pt D Mn Y J) ≠ chainPt enc e k b := nofun

theorem itemPt_ne (r : Y) (j : J) (e : Fin E) (k : ℕ) (b : B) :
    (itemPt r j : Pt D Mn Y J) ≠ chainPt (Mn := Mn) enc e k b := nofun

/-- The key of the values `v`: the secrets `xOf v` and their commitments. -/
def keyOf (v : J → Y) (H : Pt D Mn Y J → Y) : (Fin E → B) × (Fin E → B) :=
  (xOf v, pkOf len (chainPt enc) dec H (xOf v))

/-- The key under the root `k`: the values are the answers at the item points. -/
def keyRoot (k : Y) (H : Pt D Mn Y J → Y) : (Fin E → B) × (Fin E → B) :=
  keyOf len enc dec xOf (fun j => H (itemPt k j)) H

/-- The key under the seed `k`: the root is the answer at its root point. -/
def keySeed (k : Y) (H : Pt D Mn Y J → Y) : (Fin E → B) × (Fin E → B) :=
  keyRoot len enc dec xOf (H (rootPt k)) H

/-- Favilla key generation: recovery words `m ← mnemonic`, the seed `H (seedPt m)`, the root,
    the values of the items, and the key of the values. -/
def favKeygen (mnemonic : ProbComp Mn) (H : Pt D Mn Y J → Y) :
    ProbComp ((Fin E → B) × (Fin E → B)) := do
  let m ← mnemonic
  return keySeed len enc dec xOf (H (seedPt m)) H

theorem favKeygen_eq (mnemonic : ProbComp Mn) :
    favKeygen len enc dec xOf mnemonic =
      realKeygen mnemonic (fun m (_ : Unit) => (seedPt m : Pt D Mn Y J))
        fun u => keySeed len enc dec xOf (u ()) := rfl

/-- The first ideal key generation is the second real one. -/
theorem idealKeygen_seed [SampleableType Y] :
    idealKeygen (fun u : Unit → Y => keySeed (Mn := Mn) len enc dec xOf (u ())) =
      realKeygen unitDraw (fun k (_ : Unit) => (rootPt k : Pt D Mn Y J))
        fun u => keyRoot len enc dec xOf (u ()) := by
  funext H
  simp [idealKeygen, realKeygen, unitDraw, keySeed]

/-- The second ideal key generation is the third real one. -/
theorem idealKeygen_root [SampleableType Y] :
    idealKeygen (fun u : Unit → Y => keyRoot (Mn := Mn) len enc dec xOf (u ())) =
      realKeygen unitDraw (itemPt : Y → J → Pt D Mn Y J) (keyOf len enc dec xOf) := by
  funext H
  simp [idealKeygen, realKeygen, unitDraw, keyRoot]

/-- The third ideal key generation is that of the chain scheme with the secrets `xOf` of
    uniform values. -/
theorem keyScheme_idealKeygen [Fintype J] [SampleableType Y] [DecidableEq B] {t : ℕ}
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    keyScheme len (chainPt (Mn := Mn) (J := J) enc) dec (xOf <$> draw J Y) allowed adm ht
        (idealKeygen (keyOf len enc dec xOf)) =
      Chain.scheme len (chainPt enc) dec (xOf <$> draw J Y) allowed adm ht := by
  have h : idealKeygen (keyOf (Mn := Mn) len enc dec xOf) =
      (Chain.scheme len (chainPt enc) dec (xOf <$> draw J Y) allowed adm ht).keygen := by
    funext H
    simp [idealKeygen, keyOf, Chain.scheme]
    rfl
  rw [keyScheme, h]

/-- An event of the key under the third ideal key generation is an event of the secrets
    `xOf v` of uniform values and their commitments. -/
theorem prEvent_idealKeygen_keyOf [Fintype D] [Fintype Mn] [Fintype Y] [Fintype J]
    [SampleableType Y] (R : (Fin E → B) × (Fin E → B) → Prop) :
    Pr{let H ← $ᵗ (Pt D Mn Y J → Y); let k ← idealKeygen (keyOf len enc dec xOf) H}[R k] =
      Pr{let H ← $ᵗ (Pt D Mn Y J → Y); let x ← xOf <$> draw J Y}[
        R (x, pkOf len (chainPt enc) dec H x)] := by
  simp [idealKeygen, keyOf]

/-- The key of the values reads the oracle only at chain points. -/
theorem readsOff_keyOf (v : J → Y) :
    ReadsOff (itemPt : Y → J → Pt D Mn Y J) (keyOf len enc dec xOf v) := by
  intro H H' h
  simp only [keyOf]
  rw [pkOf_congr len dec fun e k b => h _ fun s j => itemPt_ne enc s j e k b]

/-- The key under a root reads the oracle off the root points. -/
theorem readsOff_keyRoot (u : Unit → Y) :
    ReadsOff (fun k (_ : Unit) => (rootPt k : Pt D Mn Y J))
      (keyRoot len enc dec xOf (u ())) := by
  intro H H' h
  have hi : (fun j => H (itemPt (u ()) j)) = fun j => H' (itemPt (u ()) j) :=
    funext fun j => h _ fun _ _ h => by cases h
  simp only [keyRoot, keyOf, hi]
  rw [pkOf_congr len dec fun e k b => h _ fun _ _ h => by cases h]

/-- The key under a seed reads the oracle off the seed points. -/
theorem readsOff_keySeed (u : Unit → Y) :
    ReadsOff (fun m (_ : Unit) => (seedPt m : Pt D Mn Y J))
      (keySeed len enc dec xOf (u ())) := by
  intro H H' h
  have hr : H (rootPt (u ())) = H' (rootPt (u ())) := h _ fun _ _ h => by cases h
  have hi : ∀ r, (fun j => H (itemPt r j)) = fun j => H' (itemPt r j) :=
    fun r => funext fun j => h _ fun _ _ h => by cases h
  simp only [keySeed, keyRoot, keyOf, hr, hi]
  rw [pkOf_congr len dec fun e k b => h _ fun _ _ h => by cases h]

end favilla

/-! ## The secrets of Favilla -/

section sampler
variable {Y Γ I : Type} [DecidableEq Y] {E C : ℕ}

/-- The capped rejection sampler: the first value `w c` (`c ≤ C`) in `F`, else `w C`. The
    value itself is the scalar, with no mask and no offset. -/
def pick (F : Finset Y) (w : Fin (C + 1) → Y) : Y :=
  match (List.finRange (C + 1)).find? fun c => decide (w c ∈ F) with
  | some c => w c
  | none => w (Fin.last C)

/-- A permutation that keeps `F` commutes with the sampler. -/
theorem pick_perm (σ : Equiv.Perm Y) {F : Finset Y} (hσ : ∀ y, σ y ∈ F ↔ y ∈ F)
    (w : Fin (C + 1) → Y) : pick F (fun c => σ (w c)) = σ (pick F w) := by
  unfold pick
  simp only [hσ]
  cases (List.finRange (C + 1)).find? fun c => decide (w c ∈ F) <;> rfl

/-- A value outside `F` is the value of the last counter. -/
theorem pick_eq_last {F : Finset Y} (w : Fin (C + 1) → Y) (h : pick F w ∉ F) :
    pick F w = w (Fin.last C) := by
  unfold pick at h ⊢
  cases hc : (List.finRange (C + 1)).find? fun c => decide (w c ∈ F) with
  | none => rfl
  | some c =>
    rw [hc] at h
    exact absurd (by simpa using List.find?_some hc) h

/-- The items: the cell-order items `I`, and the scalar items `(i, c)` of each entry `i` and
    counter `c ≤ C`. -/
abbrev Item (I : Type) (E C : ℕ) := I ⊕ (Fin E × Fin (C + 1))

variable (free : Γ → Finset Y) (cells : (I → Y) → Fin E → Γ)

/-- The cells of the entries, read from the values of the cell-order items. -/
def cellsOf (v : Item I E C → Y) : Fin E → Γ := cells fun k => v (.inl k)

/-- The scalar of entry `i`: the first value of its items in the free part of its cell, else
    the value of its last item. -/
def scalars (v : Item I E C → Y) : Fin E → Y :=
  fun i => pick (free (cellsOf cells v i)) fun c => v (.inr (i, c))

/-- The secrets of Favilla: `derive` of the scalars of uniform values. -/
noncomputable def favSecrets [Fintype I] [SampleableType Y] {B : Type} (C : ℕ)
    (derive : Y → B) : ProbComp (Fin E → B) :=
  (fun v i => derive (scalars free cells v i)) <$> draw (Item I E C) Y

/-- The values with the permutation `σ i` applied to the values of the items of entry `i`. -/
def permVals (σ : Fin E → Equiv.Perm Y) : Equiv.Perm (Item I E C → Y) :=
  Equiv.piCongrRight fun j => Sum.elim (fun _ => Equiv.refl Y) (fun p => σ p.1) j

omit [DecidableEq Y] in
@[simp] theorem permVals_inl (σ : Fin E → Equiv.Perm Y) (v : Item I E C → Y) (k : I) :
    permVals σ v (.inl k) = v (.inl k) := rfl

omit [DecidableEq Y] in
@[simp] theorem permVals_inr (σ : Fin E → Equiv.Perm Y) (v : Item I E C → Y) (i : Fin E)
    (c : Fin (C + 1)) : permVals σ v (.inr (i, c)) = σ i (v (.inr (i, c))) := rfl

omit [DecidableEq Y] in
theorem cellsOf_permVals (σ : Fin E → Equiv.Perm Y) (v : Item I E C → Y) :
    cellsOf cells (permVals σ v) = cellsOf cells v := rfl

/-- Permutations that keep the free part of each entry's cell commute with the scalars. -/
theorem scalars_permVals (σ : Fin E → Equiv.Perm Y) (v : Item I E C → Y)
    (hσ : ∀ i y, σ i y ∈ free (cellsOf cells v i) ↔ y ∈ free (cellsOf cells v i)) (i : Fin E) :
    scalars free cells (permVals σ v) i = σ i (scalars free cells v i) :=
  pick_perm (σ i) (hσ i) _

/-- A uniform law is invariant under a permutation. -/
theorem prEvent_uniform_perm {α : Type} [Fintype α] [SampleableType α] (T : Equiv.Perm α)
    (p : α → Prop) : Pr{let x ← $ᵗ α}[p (T x)] = Pr{let x ← $ᵗ α}[p x] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  congr 2
  exact Finset.card_bij (fun x _ => T x) (by simp) (fun _ _ _ _ h => T.injective h)
    fun y hy => ⟨T.symm y, by simpa using hy, by simp⟩

end sampler

/-! ## Blocks -/

section blocks
variable {Y Γ I Λb : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Λb] {E : ℕ} (blk : Y → Λb)

/-- The blocks of a vector of scalars. -/
def blkV (s : Fin E → Y) : Fin E → Λb := fun i => blk (s i)

/-- The values of the block `c`. -/
def fibre (c : Λb) : Finset Y := Finset.univ.filter fun y => blk y = c

/-- The guessing probability of uniform scalars in the blocks `b`: the sum over the entries of
    one over the size of their block. -/
noncomputable def epsBlock (b : Fin E → Λb) : ℝ≥0∞ :=
  ∑ i, ((fibre blk (b i)).card : ℝ≥0∞)⁻¹

/-- A uniform element of the fibre of `ψ` over `b`, when it is not empty. -/
noncomputable def blockUniform {α Λ : Type} [Fintype α] [SampleableType α] [DecidableEq Λ]
    (ψ : α → Λ) (b : Λ) : ProbComp α :=
  if h : ∃ a, ψ a = b then
    letI : Nonempty {a // ψ a = b} := h.elim fun a ha => ⟨⟨a, ha⟩⟩
    letI : SampleableType {a // ψ a = b} := SampleableType.ofFintype _
    Subtype.val <$> ($ᵗ {a // ψ a = b})
  else $ᵗ α

theorem mem_support_blockUniform {α Λ : Type} [Fintype α] [SampleableType α] [DecidableEq Λ]
    {ψ : α → Λ} {b : Λ} (hb : ∃ a, ψ a = b) {a : α} (ha : a ∈ support (blockUniform ψ b)) :
    ψ a = b := by
  rw [blockUniform, dite_eq_left_of_eq_true (eq_true hb), support_map] at ha
  obtain ⟨p, _, rfl⟩ := ha
  exact p.2

variable [SampleableType Y] {B : Type}

/-- The secrets `derive` of independent uniform scalars in the blocks `b`. -/
noncomputable def blockSecrets (derive : Y → B) (b : Fin E → Λb) : ProbComp (Fin E → B) :=
  (fun s i => derive (s i)) <$> blockUniform (blkV blk) b

omit [DecidableEq Y] in
theorem mem_support_blockSecrets {derive : Y → B} {b : Fin E → Λb}
    (hb : ∃ s, blkV blk s = b) {x : Fin E → B} (hx : x ∈ support (blockSecrets blk derive b)) :
    ∃ s, blkV blk s = b ∧ x = fun i => derive (s i) := by
  simp only [blockSecrets, support_map, Set.mem_image] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨s, mem_support_blockUniform hb hs, rfl⟩

variable [Fintype I] (free : Γ → Finset Y) (cells : (I → Y) → Fin E → Γ)

/-- The law of the blocks of the scalars. -/
noncomputable def blockLaw (C : ℕ) : ProbComp (Fin E → Λb) :=
  (fun v => blkV blk (scalars free cells v)) <$> draw (Item I E C) Y

omit [Fintype Y] [DecidableEq Λb] in
theorem mem_support_blockLaw {C : ℕ} {b : Fin E → Λb}
    (hb : b ∈ support (blockLaw blk free cells C)) : ∃ s, blkV blk s = b := by
  simp only [blockLaw, support_map, Set.mem_image] at hb
  obtain ⟨v, _, rfl⟩ := hb
  exact ⟨_, rfl⟩

end blocks

end Fav

end Introspection.Malleable.Chain
