import Introspection.Malleable.Chain.FavBasic
import Introspection.Malleable.Chain.DeriveBasic

/-! The Favilla KEY as its code derives a vault (`pqv_derive` in `g0/src/pqv.c` of
    favilla-key): definitions, and the facts shared by the proof files. The earlier model
    (`Legacy/FavillaFirst/`) follows the description of issue #7 and is superseded by this
    one, which follows the code. The PQSB instance is in `PQSB/FavillaKeyBasic.lean`.

    Oracle. As in `Chain/FavBasic.lean`: one uniform oracle on tagged points `Pt D Mn Y J`, the
    chain points and the inputs of the three levels of the key derivation (`seedPt`, `rootPt`,
    `itemPt`). The items are `Item I E C`: the scalar items `(i, c)` of the vault, one for each
    entry `i` and counter `c ≤ C`, and every other item `I` (the cell order, the co-signature
    key, the items of the other vaults made from the same words).

    The KEY (`keyGen`). Draw the words `m ← mnemonic`; the seed is `H (seedPt m)`, the root
    `H (rootPt seed)`, and the value of item `j` is `H (itemPt root j)`. From the values `v`
    (`vaultOf`): the tries of entry `i` are the values of its scalar items, and `firstTry decode`
    keeps the decoded value of the first try that `decode` accepts, none when it accepts none of
    the `C + 1` (`samples`). When every entry has a value, the offsets `o`, the vault is
    `offVault w o` for the values `w` of the other items: secret `i` is `sec w i (o i)`, the
    commitments are the walks of the chain, and `ok` is `okc w` (the co-signature key was
    accepted within its tries). When an entry has none, `ok` is false. The KEY returns the vault
    when `ok` holds and the commitments are pairwise distinct (`Vault.made`), and an error
    otherwise; it never derives again.

    Games. A vault is a key of `Derive.coreScheme`: the chain scheme on its chain key
    `Vault.key`. The adversary receives the commitments and `leak v` of the vault
    (`experimentLeak`). `advantageMade` is the probability that it wins and the KEY returns the
    vault (the joint event; when the KEY returns an error the game is lost, whatever the
    adversary received); `advantageGivenMade` divides it by the probability `madeProb` that the
    KEY returns the vault: `Pr[win | made]`.

    KDF steps (`Chain/DeriveBasic.lean`, generic in the key type `Kt`). `Derive.realGen seed pt
    K` draws `s ← seed` and returns `K (fun j => H (pt s j)) H`; `Derive.idealGen K` returns
    `K u H` for independent uniform values `u`. The two games differ only when the adversary
    queries a point `pt s j` of the drawn seed (`Derive.SwapHit` in `Derive.swapGame`). The KEY
    is three such steps (`keyGen_eq`, `idealGen_seed`, `idealGen_root`); the last ideal one
    draws uniform item values (`Derive.idealGen vaultOf`). A uniform draw of the item values is
    a uniform draw of the other values and an independent uniform draw of the scalar values
    (`prEvent_draw_item`).

    Offsets (`offGen`): uniform other values `w`, independent uniform offsets `o`, and
    `offVault w o`.

    Proof plan of the main theorems (`PQSB/FavillaKey.lean`).
    * `DeriveSwap`: one KDF step (`Derive.swap_le`), and the same for an event of the key alone
      (`Derive.keyEvent_eq`). `DeriveHit`: `Pr[SwapHit] ≤ Q·κ` (`Derive.hit_le`).
    * `FavKeySample`: when the decoding is `Symmetric` (a permutation of the tries exchanges any
      two decoded values), an event of the vault that implies `ok` has, under `idealGen vaultOf`,
      at most its probability under `offGen` (`ideal_le`): given that every entry has a value,
      the values are independent and uniform (`sample_le`); the same given a view of the tries
      that permuting them does not change is in the same file (`sampleView_le`,
      `idealView_le`), of which these are the cases for the trivial view.
    * `FavKeyFail`: an entry has no value with probability at most the fraction of rejected
      tries to the power `C + 1`, so some entry has none with at most `E` times that
      (`fail_le`); `ok` fails with at most that plus the failure of `okc` (`notOk_le`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace FavKey
open Fav Derive

/-! ## The vault and the games -/

/-- What the KEY derives for one vault: the chain key `key` (the secrets and their commitments),
    the values `other` of the items other than its scalar items, and `ok`: every scalar and the
    co-signature key were accepted within their tries. -/
structure Vault (E : ℕ) (B W : Type) where
  key : (Fin E → B) × (Fin E → B)
  other : W
  ok : Prop

/-- The KEY returns the vault: every try succeeded and the commitments are pairwise distinct.
    Otherwise it returns an error and no vault. -/
def Vault.made {E : ℕ} {B W : Type} (v : Vault E B W) : Prop :=
  v.ok ∧ Function.Injective v.key.2

section games
variable {B D Y W Λ : Type} {E t : ℕ} [Fintype D] [DecidableEq D] [SampleableType Y]

/-- The joint advantage: the adversary wins and the KEY returns the vault. -/
noncomputable def advantageMade (sch : Scheme D Y (Vault E B W) (Fin E → B) (Sel E) B t)
    (leak : Vault E B W → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) : ℝ≥0∞ :=
  Pr{let w ← experimentLeak sch leak adv}[wins sch w.1 w.2.1 w.2.2 ∧ w.2.1.made]

/-- The probability that the KEY returns the vault. -/
noncomputable def madeProb (sch : Scheme D Y (Vault E B W) (Fin E → B) (Sel E) B t) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (D → Y); let v ← sch.keygen H}[v.made]

/-- `Pr[win | made]`: the joint advantage over the probability that the KEY returns the
    vault. -/
noncomputable def advantageGivenMade (sch : Scheme D Y (Vault E B W) (Fin E → B) (Sel E) B t)
    (leak : Vault E B W → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) : ℝ≥0∞ :=
  advantageMade sch leak adv / madeProb sch

end games

/-! ## The sampler -/

section sampler
variable {Y R : Type} {E C : ℕ} (decode : Y → Option R)

/-- The capped sampler of one scalar: the decoded value of the first try `w c` (`c ≤ C`) that
    `decode` accepts, none when it accepts no try (the KEY then returns an error). -/
def firstTry (w : Fin (C + 1) → Y) : Option R :=
  (List.finRange (C + 1)).findSome? fun c => decode (w c)

/-- A vector of options: the vector of values when every entry has one. -/
def allSome (g : Fin E → Option R) : Option (Fin E → R) :=
  if h : ∀ i, (g i).isSome then some fun i => (g i).get (h i) else none

theorem allSome_eq_some {g : Fin E → Option R} {r : Fin E → R} :
    allSome g = some r ↔ ∀ i, g i = some (r i) := by
  unfold allSome
  split_ifs with h
  · refine ⟨fun hr i => ?_, fun hr => congrArg some (funext fun i => ?_)⟩
    · cases hr; simp
    · simp [hr i]
  · refine ⟨nofun, fun hr => absurd (fun i => ?_) h⟩
    simp [hr i]

theorem allSome_eq_none {g : Fin E → Option R} : allSome g = none ↔ ∃ i, g i = none := by
  unfold allSome
  split_ifs with h
  · refine ⟨nofun, fun ⟨i, hi⟩ => ?_⟩
    have := h i
    simp [hi] at this
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Option.not_isSome_iff_eq_none.mp hi⟩

/-- The offsets of the vault from the values `z` of its scalar items: entry `i` tries
    `z (i, 0), ..., z (i, C)`. None when some entry accepts no try. -/
def samples (z : Fin E × Fin (C + 1) → Y) : Option (Fin E → R) :=
  allSome fun i => firstTry decode fun c => z (i, c)

/-- A permutation of the tries exchanges any two decoded values and keeps the others. -/
def Symmetric [DecidableEq R] : Prop :=
  ∀ r r' : R, ∃ σ : Equiv.Perm Y, ∀ y, decode (σ y) = (decode y).map (Equiv.swap r r')

end sampler

/-! ## The KEY -/

section vault
variable {Mn I R B D Y : Type} {E C : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (decode : Y → Option R) (sec : (I → Y) → Fin E → R → B)
  (okc : (I → Y) → Prop)

/-- The values of the items other than the vault's scalar items. -/
def otherOf (v : Item I E C → Y) : I → Y := fun k => v (.inl k)

/-- The values of the vault's scalar items. -/
def scalOf (v : Item I E C → Y) : Fin E × Fin (C + 1) → Y := fun p => v (.inr p)

/-- The vault with the offsets `o` and the other values `w`: secret `i` is `sec w i (o i)`, the
    commitments are its walks, and `ok` is `okc w`. -/
def offVault (w : I → Y) (o : Fin E → R) (H : Pt D Mn Y (Item I E C) → Y) :
    Vault E B (I → Y) where
  key := (fun i => sec w i (o i), pkOf len (chainPt enc) dec H fun i => sec w i (o i))
  other := w
  ok := okc w

/-- The vault of the item values `v`: `offVault` of the offsets when every entry accepts a try;
    otherwise `ok` is false (the chain key is then that of the default offsets, never used:
    the KEY returns an error). -/
def vaultOf [Inhabited R] (v : Item I E C → Y) (H : Pt D Mn Y (Item I E C) → Y) :
    Vault E B (I → Y) :=
  match samples decode (scalOf v) with
  | some o => offVault len enc dec sec okc (otherOf v) o H
  | none => { offVault len enc dec sec okc (otherOf v) default H with ok := False }

/-- The vault under the root `k`: the item values are the answers at the item points. -/
def vaultRoot [Inhabited R] (k : Y) (H : Pt D Mn Y (Item I E C) → Y) : Vault E B (I → Y) :=
  vaultOf len enc dec decode sec okc (fun j => H (itemPt k j)) H

/-- The vault under the seed `k`: the root is the answer at its root point. -/
def vaultSeed [Inhabited R] (k : Y) (H : Pt D Mn Y (Item I E C) → Y) : Vault E B (I → Y) :=
  vaultRoot len enc dec decode sec okc (H (rootPt k)) H

/-- The KEY: the words `m ← mnemonic`, the seed `H (seedPt m)`, the root, the item values, and
    the vault of the item values. -/
def keyGen [Inhabited R] (mnemonic : ProbComp Mn) (H : Pt D Mn Y (Item I E C) → Y) :
    ProbComp (Vault E B (I → Y)) := do
  let m ← mnemonic
  return vaultSeed len enc dec decode sec okc (H (seedPt m)) H

/-- The vault of uniform other values and independent uniform offsets. -/
noncomputable def offGen [Fintype I] [SampleableType Y] [SampleableType R]
    (H : Pt D Mn Y (Item I E C) → Y) : ProbComp (Vault E B (I → Y)) := do
  let w ← draw I Y
  let o ← $ᵗ (Fin E → R)
  return offVault len enc dec sec okc w o H

variable [Inhabited R]

theorem keyGen_eq (mnemonic : ProbComp Mn) :
    (keyGen len enc dec decode sec okc mnemonic : (Pt D Mn Y (Item I E C) → Y) → _) =
      realGen mnemonic (fun m (_ : Unit) => (seedPt m : Pt D Mn Y (Item I E C)))
        fun u => vaultSeed len enc dec decode sec okc (u ()) := rfl

/-- The first ideal key generation is the second real one. -/
theorem idealGen_seed [SampleableType Y] :
    idealGen (fun u : Unit → Y =>
        (vaultSeed len enc dec decode sec okc (u ()) : (Pt D Mn Y (Item I E C) → Y) → _)) =
      realGen unitDraw (fun k (_ : Unit) => (rootPt k : Pt D Mn Y (Item I E C)))
        fun u => vaultRoot len enc dec decode sec okc (u ()) := by
  funext H
  simp [idealGen, realGen, unitDraw, vaultSeed]

/-- The second ideal key generation is the third real one. -/
theorem idealGen_root [Fintype I] [SampleableType Y] :
    idealGen (fun u : Unit → Y =>
        (vaultRoot len enc dec decode sec okc (u ()) : (Pt D Mn Y (Item I E C) → Y) → _)) =
      realGen unitDraw (itemPt : Y → Item I E C → Pt D Mn Y (Item I E C))
        (vaultOf len enc dec decode sec okc) := by
  funext H
  simp [idealGen, realGen, unitDraw, vaultRoot]

/-- The vault reads the oracle only at chain points. -/
theorem vaultOf_congr (v : Item I E C → Y) {H H' : Pt D Mn Y (Item I E C) → Y}
    (h : ∀ e k b, H (chainPt enc e k b) = H' (chainPt enc e k b)) :
    vaultOf len enc dec decode sec okc v H = vaultOf len enc dec decode sec okc v H' := by
  have hk := pkOf_congr len dec h
  unfold vaultOf offVault
  split <;> simp only [hk]

theorem readsOff_vaultOf (v : Item I E C → Y) :
    ReadsOff (itemPt : Y → Item I E C → Pt D Mn Y (Item I E C))
      (vaultOf len enc dec decode sec okc v) :=
  fun _ _ h => vaultOf_congr len enc dec decode sec okc v fun e k b =>
    h _ fun s j => itemPt_ne enc s j e k b

theorem readsOff_vaultRoot (u : Unit → Y) :
    ReadsOff (fun k (_ : Unit) => (rootPt k : Pt D Mn Y (Item I E C)))
      (vaultRoot len enc dec decode sec okc (u ())) := by
  intro H H' h
  have hi : (fun j => H (itemPt (u ()) j)) = fun j => H' (itemPt (u ()) j) :=
    funext fun j => h _ fun _ _ h => by cases h
  simp only [vaultRoot, hi]
  exact vaultOf_congr len enc dec decode sec okc _ fun e k b => h _ fun _ _ h => by cases h

theorem readsOff_vaultSeed (u : Unit → Y) :
    ReadsOff (fun m (_ : Unit) => (seedPt m : Pt D Mn Y (Item I E C)))
      (vaultSeed len enc dec decode sec okc (u ())) := by
  intro H H' h
  have hr : H (rootPt (u ())) = H' (rootPt (u ())) := h _ fun _ _ h => by cases h
  have hi : ∀ r, (fun j => H (itemPt r j)) = fun j => H' (itemPt r j) :=
    fun r => funext fun j => h _ fun _ _ h => by cases h
  simp only [vaultSeed, vaultRoot, hr, hi]
  exact vaultOf_congr len enc dec decode sec okc _ fun e k b => h _ fun _ _ h => by cases h

/-- The vault of item values whose scalar values give the offsets `o`. -/
theorem vaultOf_of_samples {v : Item I E C → Y} {o : Fin E → R}
    (h : samples decode (scalOf v) = some o) (H : Pt D Mn Y (Item I E C) → Y) :
    vaultOf len enc dec decode sec okc v H = offVault len enc dec sec okc (otherOf v) o H := by
  unfold vaultOf
  rw [h]

/-- The vault of item values whose scalar values give no offsets is not `ok`. -/
theorem not_ok_vaultOf {v : Item I E C → Y} (h : samples decode (scalOf v) = none)
    (H : Pt D Mn Y (Item I E C) → Y) : ¬ (vaultOf len enc dec decode sec okc v H).ok := by
  unfold vaultOf
  rw [h]
  exact id

end vault

/-! ## Uniform item values -/

/-- Uniform values of the items are uniform values of the other items and independent uniform
    values of the scalar items. -/
theorem prEvent_draw_item {I Y : Type} {E C : ℕ} [Fintype I] [DecidableEq I] [Fintype Y]
    [SampleableType Y] (f : (Item I E C → Y) → ProbComp Prop) :
    prEvent (draw (Item I E C) Y >>= f) =
      prEvent (draw I Y >>= fun w => draw (Fin E × Fin (C + 1)) Y >>= fun z =>
        f (Sum.elim w z)) := by
  let e := Equiv.sumArrowEquivProdArrow I (Fin E × Fin (C + 1)) Y
  have he : ∀ u, Sum.elim (e u).1 (e u).2 = u := fun u => funext fun x => by cases x <;> rfl
  have hl : draw (Item I E C) Y >>= f =
      ($ᵗ (Item I E C → Y) >>= fun u => (fun p => f (Sum.elim p.1 p.2)) (e u)) := by
    simp only [draw, he]
  have hr : prEvent (draw I Y >>= fun w => draw (Fin E × Fin (C + 1)) Y >>= fun z =>
      f (Sum.elim w z)) =
      prEvent ($ᵗ ((I → Y) × (Fin E × Fin (C + 1) → Y)) >>= fun p => f (Sum.elim p.1 p.2)) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [draw, bind_assoc, pure_bind]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun w =>
      prEvent_uniformSample_bind_congr _ _ fun z => f (Sum.elim w z)
  rw [hl, hr, prEvent_def, prEvent_def]
  let : MeasurableSpace (Item I E C → Y) := ⊤
  let : MeasurableSpace ((I → Y) × (Fin E × Fin (C + 1) → Y)) := ⊤
  rw [evalDist_bind_bijective_uniform_cross ($ᵗ (Item I E C → Y))
    ($ᵗ ((I → Y) × (Fin E × Fin (C + 1) → Y))) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample e e.bijective fun p => f (Sum.elim p.1 p.2)]

end FavKey

end Introspection.Malleable.Chain
