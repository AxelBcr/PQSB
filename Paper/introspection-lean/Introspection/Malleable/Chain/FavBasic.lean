import Introspection.Malleable.Chain.KdfBasic

/-! Favilla: the definitions and facts that the proof files of the Favilla models share.

    Two models are in this development. The KEY model follows the code of the KEY (`pqv.c`):
    `Chain/FavKey*.lean` and `PQSB/FavillaKey*.lean`. The first model follows the description
    of issue #7 of PQSB; it is superseded by the KEY model and kept in `Legacy/FavillaFirst/`
    (its key generation `favKeygen`, its sampler `pick`, `scalars`, `favSecrets`, its law of
    the blocks `blockLaw` and its KDF steps `realKeygen`, `idealKeygen`, `swapGame`, `SwapHit`
    are there). This file holds what the KEY model uses.

    Oracle. One uniform oracle `H : Pt D Mn Y J → Y` on tagged points (`Pt`): the chain points
    `D` (`chainPt enc`, the hash functions of the links) and the inputs of the three levels of
    the key derivation, each level with a tag of its own: `seedPt m` for the recovery words
    `m : Mn`, `rootPt k` and `itemPt k j`. The three maps are injective and never meet a chain
    point (`seedPt_ne`, `rootPt_ne`, `itemPt_ne`).

    KDF steps. `ReadsOff pt K`: `K` reads the oracle only off the points `pt s j` of the
    seeds `s`. `draw J Y` draws independent uniform values of the items `J`; `unitDraw` is the
    seed of the second and third levels, of guessing probability `1/|Y|` (`prEvent_unitDraw`).
    `walk_congr` and `pkOf_congr`: walks and commitments read the oracle only at chain points.

    Items. `Item I E C` are the cell-order items `I` and, for each entry `i` and counter
    `c ≤ C`, the scalar item `(i, c)`. `prEvent_uniform_perm`: a uniform law is invariant
    under a permutation.

    Blocks. `blk : Y → Λb` cuts the values into blocks, `blockSecrets derive b` are the
    secrets of independent uniform scalars in the blocks `b` (`blockUniform`), and
    `epsBlock b` is the sum over the entries of one over the size of their block. The facts
    about blocks that the proofs use (`eq_blockMix`, `guessBound_blockSecrets`, `leak_avg_le`)
    are in `Chain/FavBlock.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

/-! ## Reading the oracle off the points of a seed -/

section keygen
variable {S J B D Y : Type} {E t : ℕ}

/-- `K` reads the oracle only off the points `pt s j`: two oracles that agree off them give the
    same value. -/
def ReadsOff {α : Type} (pt : S → J → D) (K : (D → Y) → α) : Prop :=
  ∀ H H' : D → Y, (∀ y, (∀ s j, pt s j ≠ y) → H y = H' y) → K H = K H'

/-- Independent uniform values of the items `J`. -/
noncomputable def draw (J Y : Type) [Fintype J] [SampleableType Y] : ProbComp (J → Y) :=
  $ᵗ (J → Y)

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

/-! ## The points of the oracle -/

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

variable (enc : Fin E → ℕ → B → D)

theorem seedPt_ne (m : Mn) (e : Fin E) (k : ℕ) (b : B) :
    (seedPt m : Pt D Mn Y J) ≠ chainPt enc e k b := nofun

theorem rootPt_ne (r : Y) (e : Fin E) (k : ℕ) (b : B) :
    (rootPt r : Pt D Mn Y J) ≠ chainPt enc e k b := nofun

theorem itemPt_ne (r : Y) (j : J) (e : Fin E) (k : ℕ) (b : B) :
    (itemPt r j : Pt D Mn Y J) ≠ chainPt (Mn := Mn) enc e k b := nofun

end favilla

/-! ## Items -/

/-- The items: the cell-order items `I`, and the scalar items `(i, c)` of each entry `i` and
    counter `c ≤ C`. -/
abbrev Item (I : Type) (E C : ℕ) := I ⊕ (Fin E × Fin (C + 1))

/-- A uniform law is invariant under a permutation. -/
theorem prEvent_uniform_perm {α : Type} [Fintype α] [SampleableType α] (T : Equiv.Perm α)
    (p : α → Prop) : Pr{let x ← $ᵗ α}[p (T x)] = Pr{let x ← $ᵗ α}[p x] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  congr 2
  exact Finset.card_bij (fun x _ => T x) (by simp) (fun _ _ _ _ h => T.injective h)
    fun y hy => ⟨T.symm y, by simpa using hy, by simp⟩

/-! ## Blocks -/

section blocks
variable {Y Λb : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Λb] {E : ℕ} (blk : Y → Λb)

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

end blocks

end Fav

end Introspection.Malleable.Chain
