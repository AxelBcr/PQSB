import Introspection.Malleable.Chain.FavKeyBasic
import Introspection.Malleable.Chain.DeriveSwap
import Introspection.Malleable.Chain.Derive64

/-! The Favilla KEY with the seed and the root of 64 bytes of its code: definitions, and the facts
    that `PQSB/FavillaKey64.lean` uses. The vault is that of `Chain/FavKeyBasic.lean`
    (`vaultOf`); only the derivation of the item values changes.

    Points (`Pt64`). The oracle is that of `Chain/FavKeyBasic.lean`, `Pt D Mn' Y J`, with the
    halves `Kdf64 Mn Y J` of the inputs of the three 64-byte functions (`In64 Mn Y J`) in the
    place `Mn'` of the words (`seedPt`): `half x b` is half `b` of the value at the input `x`,
    half `false` its first 32 bytes, half `true` its last 32. `seedPt64 m b`: half `b` of the
    BIP-39 seed of the words `m`; `rootPt64 s b`: half `b` of the root of the 64-byte seed `s`;
    `itemPt64 r j`: the first 32 bytes of the item `j` under the 64-byte root `r` (its last
    32 bytes, `half (.inr (.inr (r, j))) true`, are a point that the KEY never reads, as the code
    discards them). The points `rootPt` and `itemPt` of `Pt` (a seed and a root of 32 bytes) are
    still points of the oracle, which nothing reads here and which the interface of the code
    does not offer.

    The KEY (`keyGen64`). The words `m ← mnemonic`; the seed `s = (H (seedPt64 m false),
    H (seedPt64 m true))`; the root `r = (H (rootPt64 s false), H (rootPt64 s true))`, a function
    of the whole seed; the value of item `j` is `H (itemPt64 r j)`, a function of the whole root;
    and the vault `vaultOf` of the item values.

    Values. `whole` maps a point to the value that it reads: the two halves of a 64-byte value
    read the same value (`whole` of both is the half `false`); any other point is its own value.
    The adversary of the model pays two queries for a 64-byte value, but reads one value
    (`Derive.Reads`).

    The interface of the code (`CodePt64`, `halves`). The code's functions are queried at a
    chain point (one answer of 32 bytes, given twice) or at an input `x : In64 Mn Y J` of a
    64-byte function (its two halves): `Derive.pairOracle halves H`. `advantageMadePair`,
    `advantageGivenMadePair`: the games of `Chain/FavKeyBasic.lean` for an adversary of the
    interface (`Derive.winsPair`); `advantageMadePair_eq`: the game of the adversary's model trees
    (`Derive.pairTree halves`). `halves_mem`, `halves_ne`: a point is a half of at most one input
    of the interface, and the two halves of a 64-byte input are two points: `pairOracle halves H`
    answers each input from points of its own, two distinct points for a 64-byte function.

    KDF steps (`Chain/DeriveBasic.lean`). The KEY is three steps of `Derive.realGen`
    (`keyGen64_eq`, `idealGen_seed64`, `idealGen_root64`), with the items `Bool` (the halves) for
    the seed and the root and `Item I E C` for the items; the seed of the second and third steps is
    `Derive.pairDraw`, of guessing probability `1/|Y|^2`. `keyEvent_keyGen64` and
    `keyEvent_keyGen`: an event of the vault has the same probability under the KEY with 64-byte
    values, under the KEY of `Chain/FavKeyBasic.lean` and under uniform item values. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace FavKey
open Fav Derive

/-! ## The points -/

/-- The inputs of the three 64-byte functions of the KEY: the words (PBKDF2), a 64-byte seed
    (the root's HMAC) and a 64-byte root with an item (the item's HMAC). -/
abbrev In64 (Mn Y J : Type) := Mn ⊕ (Y × Y) ⊕ ((Y × Y) × J)

/-- Equality of inputs is decidable (one instance for the whole sum keeps instance terms
    small, as for `Pt`). -/
instance {Mn Y J : Type} [DecidableEq Mn] [DecidableEq Y] [DecidableEq J] :
    DecidableEq (In64 Mn Y J) :=
  inferInstanceAs (DecidableEq (Mn ⊕ (Y × Y) ⊕ ((Y × Y) × J)))

instance {Mn Y J : Type} [Fintype Mn] [Fintype Y] [Fintype J] : Fintype (In64 Mn Y J) :=
  inferInstanceAs (Fintype (Mn ⊕ (Y × Y) ⊕ ((Y × Y) × J)))

/-- The halves of the values of the 64-byte functions: half `b` of the value at the input. -/
abbrev Kdf64 (Mn Y J : Type) := In64 Mn Y J × Bool

instance {Mn Y J : Type} [DecidableEq Mn] [DecidableEq Y] [DecidableEq J] :
    DecidableEq (Kdf64 Mn Y J) :=
  inferInstanceAs (DecidableEq (In64 Mn Y J × Bool))

instance {Mn Y J : Type} [Fintype Mn] [Fintype Y] [Fintype J] : Fintype (Kdf64 Mn Y J) :=
  inferInstanceAs (Fintype (In64 Mn Y J × Bool))

/-- The points of the oracle: those of `Pt`, with the halves `Kdf64` in the place of the
    words. -/
abbrev Pt64 (D Mn Y J : Type) := Pt D (Kdf64 Mn Y J) Y J

/-- The inputs of the interface of the code: the chain points and the inputs of the 64-byte
    functions. -/
abbrev CodePt64 (D Mn Y J : Type) := D ⊕ In64 Mn Y J

section points
variable {D Mn Y J B : Type} {E : ℕ}

/-- Half `b` of the value at the input `x` of a 64-byte function. -/
def half (x : In64 Mn Y J) (b : Bool) : Pt64 D Mn Y J := seedPt (x, b)

/-- Half `b` of the BIP-39 seed of the words `m`: `PBKDF2(words, passphrase)`, as one call. -/
def seedPt64 (m : Mn) (b : Bool) : Pt64 D Mn Y J := half (.inl m) b

/-- Half `b` of the root of the 64-byte seed `s`: `HMAC-SHA512("Favilla PQSB lock v1", s)`. -/
def rootPt64 (s : Y × Y) (b : Bool) : Pt64 D Mn Y J := half (.inr (.inl s)) b

/-- The item `j` under the 64-byte root `r`: the first 32 bytes of
    `HMAC-SHA512(r, tag | index | level | item | ctr)`. -/
def itemPt64 (r : Y × Y) (j : J) : Pt64 D Mn Y J := half (.inr (.inr (r, j))) false

/-- The value that a query at a point reads: the two halves of a 64-byte value read the same
    value; any other point is its own value. -/
def whole : Pt64 D Mn Y J → Pt64 D Mn Y J :=
  Sum.map id (Sum.map (fun p => (p.1, false)) id)

/-- The two points of the model that a query of the interface reads: a chain point twice, or
    the two halves of the value at an input of a 64-byte function. -/
def halves : CodePt64 D Mn Y J → Pt64 D Mn Y J × Pt64 D Mn Y J
  | .inl c => (.inl c, .inl c)
  | .inr x => (half x false, half x true)

theorem whole_halves (r : CodePt64 D Mn Y J) : whole (halves r).2 = whole (halves r).1 := by
  cases r <;> rfl

/-- A point of the model is a half of at most one input of the interface. -/
theorem halves_mem {r r' : CodePt64 D Mn Y J} {y : Pt64 D Mn Y J}
    (h : (halves r).1 = y ∨ (halves r).2 = y) (h' : (halves r').1 = y ∨ (halves r').2 = y) :
    r = r' := by
  rcases r with c | x <;> rcases r' with c' | x' <;>
    rcases h with rfl | rfl <;> rcases h' with h' | h' <;> cases h' <;> rfl

/-- The two halves of a 64-byte value are two points. -/
theorem halves_ne (x : In64 Mn Y J) :
    (halves (.inr x : CodePt64 D Mn Y J)).1 ≠ (halves (.inr x)).2 := nofun

theorem seedPt64_injective (m : Mn) : Function.Injective (seedPt64 m : Bool → Pt64 D Mn Y J) :=
  fun _ _ h => by cases h; rfl

theorem rootPt64_injective (s : Y × Y) :
    Function.Injective (rootPt64 s : Bool → Pt64 D Mn Y J) :=
  fun _ _ h => by cases h; rfl

theorem itemPt64_injective (r : Y × Y) : Function.Injective (itemPt64 r : J → Pt64 D Mn Y J) :=
  fun _ _ h => by cases h; rfl

/-- The value of a half of the seed determines the words. -/
theorem seedPt64_whole (m : Mn) (b : Bool) (m' : Mn) (b' : Bool)
    (h : whole (seedPt64 m b : Pt64 D Mn Y J) = whole (seedPt64 m' b')) : m = m' := by
  cases h; rfl

/-- The value of a half of the root determines the seed. -/
theorem rootPt64_whole (s : Y × Y) (b : Bool) (s' : Y × Y) (b' : Bool)
    (h : whole (rootPt64 s b : Pt64 D Mn Y J) = whole (rootPt64 s' b')) : s = s' := by
  cases h; rfl

/-- The value of an item determines the root. -/
theorem itemPt64_whole (r : Y × Y) (j : J) (r' : Y × Y) (j' : J)
    (h : whole (itemPt64 r j : Pt64 D Mn Y J) = whole (itemPt64 r' j')) : r = r' := by
  cases h; rfl

variable (enc : Fin E → ℕ → B → D)

theorem seedPt64_ne (m : Mn) (b : Bool) (e : Fin E) (k : ℕ) (x : B) :
    (seedPt64 m b : Pt64 D Mn Y J) ≠ chainPt enc e k x := nofun

theorem rootPt64_ne (s : Y × Y) (b : Bool) (e : Fin E) (k : ℕ) (x : B) :
    (rootPt64 s b : Pt64 D Mn Y J) ≠ chainPt enc e k x := nofun

theorem itemPt64_ne (r : Y × Y) (j : J) (e : Fin E) (k : ℕ) (x : B) :
    (itemPt64 r j : Pt64 D Mn Y J) ≠ chainPt enc e k x := nofun

end points

/-! ## The KEY -/

section vault
variable {Mn I R B D Y : Type} {E C : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (decode : Y → Option R) (sec : (I → Y) → Fin E → R → B)
  (okc : (I → Y) → Prop) [Inhabited R]

/-- The vault under the 64-byte root `r`: the item values are the answers at its item
    points. -/
def vaultRoot64 (r : Y × Y) (H : Pt64 D Mn Y (Item I E C) → Y) : Vault E B (I → Y) :=
  vaultOf len enc dec decode sec okc (fun j => H (itemPt64 r j)) H

/-- The vault under the 64-byte seed `s`: the root is the pair of the answers at its two root
    points. -/
def vaultSeed64 (s : Y × Y) (H : Pt64 D Mn Y (Item I E C) → Y) : Vault E B (I → Y) :=
  vaultRoot64 len enc dec decode sec okc (H (rootPt64 s false), H (rootPt64 s true)) H

/-- The KEY with 64-byte values: the words `m ← mnemonic`, the seed (the pair of the answers at
    its two seed points), the root, the item values, and the vault of the item values. -/
def keyGen64 (mnemonic : ProbComp Mn) (H : Pt64 D Mn Y (Item I E C) → Y) :
    ProbComp (Vault E B (I → Y)) := do
  let m ← mnemonic
  return vaultSeed64 len enc dec decode sec okc (H (seedPt64 m false), H (seedPt64 m true)) H

theorem keyGen64_eq (mnemonic : ProbComp Mn) :
    (keyGen64 len enc dec decode sec okc mnemonic : (Pt64 D Mn Y (Item I E C) → Y) → _) =
      realGen mnemonic (seedPt64 : Mn → Bool → Pt64 D Mn Y (Item I E C))
        fun u => vaultSeed64 len enc dec decode sec okc (u false, u true) := rfl

/-- The first ideal key generation is the second real one. -/
theorem idealGen_seed64 [SampleableType Y] :
    idealGen (fun u : Bool → Y =>
        (vaultSeed64 len enc dec decode sec okc (u false, u true) :
          (Pt64 D Mn Y (Item I E C) → Y) → _)) =
      realGen pairDraw (rootPt64 : Y × Y → Bool → Pt64 D Mn Y (Item I E C))
        fun u => vaultRoot64 len enc dec decode sec okc (u false, u true) := by
  funext H
  simp [idealGen, realGen, pairDraw, vaultSeed64]

/-- The second ideal key generation is the third real one. -/
theorem idealGen_root64 [SampleableType Y] :
    idealGen (fun u : Bool → Y =>
        (vaultRoot64 len enc dec decode sec okc (u false, u true) :
          (Pt64 D Mn Y (Item I E C) → Y) → _)) =
      realGen pairDraw (itemPt64 : Y × Y → Item I E C → Pt64 D Mn Y (Item I E C))
        (vaultOf len enc dec decode sec okc) := by
  funext H
  simp [idealGen, realGen, pairDraw, vaultRoot64]

theorem readsOff_vaultOf64 (v : Item I E C → Y) :
    ReadsOff (itemPt64 : Y × Y → Item I E C → Pt64 D Mn Y (Item I E C))
      (vaultOf len enc dec decode sec okc v) :=
  fun _ _ h => vaultOf_congr len enc dec decode sec okc v fun e k b =>
    h _ fun s j => itemPt64_ne enc s j e k b

theorem readsOff_vaultRoot64 (u : Bool → Y) :
    ReadsOff (rootPt64 : Y × Y → Bool → Pt64 D Mn Y (Item I E C))
      (vaultRoot64 len enc dec decode sec okc (u false, u true)) := by
  intro H H' h
  have hi : (fun j => H (itemPt64 (u false, u true) j)) =
      fun j => H' (itemPt64 (u false, u true) j) :=
    funext fun j => h _ fun _ _ h => by cases h
  simp only [vaultRoot64, hi]
  exact vaultOf_congr len enc dec decode sec okc _ fun e k b => h _ fun _ _ h => by cases h

theorem readsOff_vaultSeed64 (u : Bool → Y) :
    ReadsOff (seedPt64 : Mn → Bool → Pt64 D Mn Y (Item I E C))
      (vaultSeed64 len enc dec decode sec okc (u false, u true)) := by
  intro H H' h
  have hr : ∀ b, H (rootPt64 (u false, u true) b) = H' (rootPt64 (u false, u true) b) :=
    fun b => h _ fun _ _ h => by cases h
  have hi : ∀ r, (fun j => H (itemPt64 r j)) = fun j => H' (itemPt64 r j) :=
    fun r => funext fun j => h _ fun _ _ h => by cases h
  simp only [vaultSeed64, vaultRoot64, hr, hi]
  exact vaultOf_congr len enc dec decode sec okc _ fun e k b => h _ fun _ _ h => by cases h

variable [Fintype D] [DecidableEq D] [Fintype Mn] [DecidableEq Mn] [Fintype Y] [DecidableEq Y]
  [SampleableType Y] [Fintype I] [DecidableEq I]

/-- An event of the vault has the same probability under the KEY with 64-byte values as under
    uniform item values: three KDF steps (`Derive.keyEvent_eq`). -/
theorem keyEvent_keyGen64 (mnemonic : ProbComp Mn) (P : Vault E B (I → Y) → Prop) :
    Pr{let H ← $ᵗ (Pt64 D Mn Y (Item I E C) → Y);
        let v ← keyGen64 len enc dec decode sec okc mnemonic H}[P v] =
      Pr{let H ← $ᵗ (Pt64 D Mn Y (Item I E C) → Y);
          let v ← idealGen (vaultOf len enc dec decode sec okc) H}[P v] := by
  rw [keyGen64_eq, keyEvent_eq mnemonic _ seedPt64_injective _
      (readsOff_vaultSeed64 len enc dec decode sec okc) P, idealGen_seed64,
    keyEvent_eq pairDraw _ rootPt64_injective _
      (readsOff_vaultRoot64 len enc dec decode sec okc) P, idealGen_root64,
    keyEvent_eq pairDraw _ itemPt64_injective _
      (readsOff_vaultOf64 len enc dec decode sec okc) P]

/-- An event of the vault has the same probability under the KEY of `Chain/FavKeyBasic.lean`
    (32-byte seed and root) as under uniform item values. -/
theorem keyEvent_keyGen (mnemonic : ProbComp Mn) (P : Vault E B (I → Y) → Prop) :
    Pr{let H ← $ᵗ (Pt D Mn Y (Item I E C) → Y);
        let v ← keyGen len enc dec decode sec okc mnemonic H}[P v] =
      Pr{let H ← $ᵗ (Pt D Mn Y (Item I E C) → Y);
          let v ← idealGen (vaultOf len enc dec decode sec okc) H}[P v] := by
  rw [keyGen_eq, keyEvent_eq mnemonic _ (fun _ _ _ _ => rfl) _
      (readsOff_vaultSeed len enc dec decode sec okc) P, idealGen_seed,
    keyEvent_eq unitDraw _ (fun _ _ _ _ => rfl) _
      (readsOff_vaultRoot len enc dec decode sec okc) P, idealGen_root,
    keyEvent_eq unitDraw itemPt
      (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
      _ (readsOff_vaultOf len enc dec decode sec okc) P]

end vault

/-! ## The games of an adversary of the interface -/

section pairGames
variable {B D Y W Λ R : Type} {E t : ℕ} [Fintype D] [SampleableType Y]

/-- The joint advantage of an adversary of the interface: the oracle, the vault, the
    adversary's tree from the commitments and `leak` of the vault; the tree wins
    (`Derive.winsPair`) and the KEY returns the vault. -/
noncomputable def advantageMadePair (sch : Scheme D Y (Vault E B W) (Fin E → B) (Sel E) B t)
    (leak : Vault E B W → Λ) (pts : R → D × D)
    (adv : (Fin E → B) × Λ → ProbComp (Tree R (Y × Y) (Sel E) B t)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (D → Y); let v ← sch.keygen H; let a ← adv (sch.pk v, leak v)}[
    winsPair sch pts H v a ∧ v.made]

/-- `Pr[win | made]` for an adversary of the interface. -/
noncomputable def advantageGivenMadePair
    (sch : Scheme D Y (Vault E B W) (Fin E → B) (Sel E) B t) (leak : Vault E B W → Λ)
    (pts : R → D × D) (adv : (Fin E → B) × Λ → ProbComp (Tree R (Y × Y) (Sel E) B t)) :
    ℝ≥0∞ :=
  advantageMadePair sch leak pts adv / madeProb sch

/-- The game of an adversary of the interface is the game of its trees of the model. -/
theorem advantageMadePair_eq (sch : Scheme D Y (Vault E B W) (Fin E → B) (Sel E) B t)
    (leak : Vault E B W → Λ) (pts : R → D × D)
    (adv : (Fin E → B) × Λ → ProbComp (Tree R (Y × Y) (Sel E) B t)) :
    advantageMadePair sch leak pts adv =
      advantageMade sch leak (fun p => pairTree pts <$> adv p) := by
  simp only [advantageMadePair, advantageMade, experimentLeak, prEvent_norm, winsPair_iff]

theorem advantageGivenMadePair_eq (sch : Scheme D Y (Vault E B W) (Fin E → B) (Sel E) B t)
    (leak : Vault E B W → Λ) (pts : R → D × D)
    (adv : (Fin E → B) × Λ → ProbComp (Tree R (Y × Y) (Sel E) B t)) :
    advantageGivenMadePair sch leak pts adv =
      advantageGivenMade sch leak (fun p => pairTree pts <$> adv p) := by
  rw [advantageGivenMadePair, advantageMadePair_eq, advantageGivenMade]

end pairGames

end FavKey

end Introspection.Malleable.Chain
