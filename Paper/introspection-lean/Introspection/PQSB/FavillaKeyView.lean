import Introspection.PQSB.FavillaKey

/-! The Favilla KEY when the adversary observes the run of its scalar sampler: the machinery
    that `PQSB/FavillaKeyTiming.lean` (the accepted counters) and `PQSB/FavillaKeyCmp.lean` (the
    counters and the comparison of every try with `spread`) share. Nothing here fixes what the
    adversary observes: a view `Φ` of the values `z (i, c)` of the scalar tries, held in the
    vault among its other values.

    * `withView`, `viewLeak`, `viewOf`, `viewRoot`, `viewSeed`, `viewGen`, `favillaKeyView`: the
      vault of the KEY (`vaultOf`) with the view `Φ` of its scalar values among its other values,
      and the KEY with that vault; the adversary of `viewLeak` receives, beside the commitments,
      `s >> 204` of every scalar and the other values of the vault: the values of the other
      items, and the view. `madeProb_view`: the view does not change `Pr[made]`;
      `advantageMade_view_forget`: an adversary that ignores the view has the advantage that it
      has against `favillaKey` (`keyLeak`).
    * `firstCtr`, `ctrsOf`: the accepted counter of every scalar, the first view.
    * `SymmetricFix`, `ViewInv`, `viewSamples_const`, `viewSamples_factor`, `sampleView_le`: for
      a view `ψ` of the tries that permutations of the tries of each scalar which exchange two
      accepted offsets and fix the rejected tries do not change, the offsets are uniform and
      independent of `ψ` given that every scalar accepts a try (the factorization). They are
      with `withView`, `viewOf` and `idealView_le` in `Chain/FavKeySample.lean`, of which
      `sample_le` and `ideal_le` are the cases for the trivial view. `viewInv_ctrsOf`: the
      counters are such a view. `symmetricFix_of_symmetric`, `keyTry_symmetricFix`: the masked
      sampler of the KEY is such a decoding.
    * `idealView_le`: an event of the vault with a view that fails when the vault is not `ok`
      has, under uniform item values, at most its probability under uniform other values and
      offsets and a view of tries of its own.
    * `favilla_view_kdf_le`: the three KDF steps (`Derive.swap_le`, `Derive.hit_le`) for the
      vault with a view, as for the vault of the KEY: the adversary's joint win is at most its
      joint win on uniform item values, plus `Q·(κ + 2^-255)`.

    Proof plan.
    * `favilla_view_kdf_le`: `Derive.swap_le` three times and `Derive.hit_le` three times, as in
      `PQSB/FavillaKey.lean`, with `viewSeed`, `viewRoot`, `viewOf` in place of `vaultSeed`,
      `vaultRoot`, `vaultOf` (`idealGen_viewSeed`, `idealGen_viewRoot`, `readsOff_view*`).

    Not covered: what the two files that use it do not cover; see them. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-- What the adversary receives beside the commitments: `s >> 204` of every scalar, read from
    its opening, and the other values of the vault (`keyLeak` for a vault whose other values
    are those of the items). -/
noncomputable def viewLeak {E : ℕ} {W : Type} (v : Vault E Bytes W) :
    (Fin E → Fin (2 ^ 52)) × W :=
  (fun i => leakOf (v.key.1 i), v.other)

/-! ## The accepted counters -/

section sampler
variable {Y R : Type} {E C : ℕ} (decode : Y → Option R)

/-- The counter at which the sampler of one scalar stops: the first `c ≤ C` whose try `decode`
    accepts, none when it accepts no try. -/
def firstCtr (w : Fin (C + 1) → Y) : Option (Fin (C + 1)) :=
  (List.finRange (C + 1)).find? fun c => (decode (w c)).isSome

/-- The accepted counter of every scalar of the vault, from the values `z (i, c)` of its tries. -/
def ctrsOf (z : Fin E × Fin (C + 1) → Y) : Fin E → Option (Fin (C + 1)) :=
  fun i => firstCtr decode fun c => z (i, c)

/-- A permutation of the tries that keeps the acceptance of every try keeps the accepted
    counter. -/
theorem firstCtr_perm {σ : Y → Y} (h : ∀ y, (decode (σ y)).isSome = (decode y).isSome)
    (w : Fin (C + 1) → Y) : firstCtr decode (fun c => σ (w c)) = firstCtr decode w := by
  simp only [firstCtr, h]

/-- A counter is accepted exactly when a try is. -/
theorem isSome_firstCtr (w : Fin (C + 1) → Y) :
    (firstCtr decode w).isSome = (firstTry decode w).isSome := by
  rw [Bool.eq_iff_iff, firstCtr, firstTry, List.find?_isSome, List.findSome?_isSome_iff]

/-- The accepted offset is the value of the try at the accepted counter. -/
theorem firstTry_eq_bind (w : Fin (C + 1) → Y) :
    firstTry decode w = (firstCtr decode w).bind fun c => decode (w c) := by
  unfold firstTry firstCtr
  generalize List.finRange (C + 1) = l
  induction l with
  | nil => rfl
  | cons a l ih => cases hd : decode (w a) <;> simp [hd, ih]

/-- Every scalar accepts a try exactly when every scalar has an accepted counter. -/
theorem isSome_samples (z : Fin E × Fin (C + 1) → Y) :
    (samples decode z).isSome ↔ ∀ i, (ctrsOf decode z i).isSome := by
  rw [Option.isSome_iff_ne_none, samples, Ne, allSome_eq_none]
  push Not
  refine forall_congr' fun i => ?_
  rw [Option.ne_none_iff_isSome, ctrsOf, isSome_firstCtr]

/-- The counters are such a view. -/
theorem viewInv_ctrsOf : ViewInv decode (ctrsOf (E := E) (C := C) decode) :=
  fun _ _ h _ => funext fun i => firstCtr_perm decode (h i) _

end sampler

/-! ## The sampler of the KEY -/

/-- The masked sampler is a symmetric decoding in the sense of `SymmetricFix`. -/
theorem keyTry_symmetricFix {k m : ℕ} (hk : k ≤ 256) (hm : m ≤ 2 ^ k) :
    SymmetricFix (keyTry k m) :=
  symmetricFix_of_symmetric (keyTry_symmetric hk hm)

/-! ## The vault with a view -/

section viewvault
variable {Mn I R B D Y Θ : Type} {E C : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (decode : Y → Option R) (sec : (I → Y) → Fin E → R → B)
  (okc : (I → Y) → Prop) [Inhabited R] (Φ : (Fin E × Fin (C + 1) → Y) → Θ)

/-- The vault under the root `k`. -/
def viewRoot (k : Y) (H : Pt D Mn Y (Item I E C) → Y) : Vault E B ((I → Y) × Θ) :=
  viewOf len enc dec decode sec okc Φ (fun j => H (itemPt k j)) H

/-- The vault under the seed `k`. -/
def viewSeed (k : Y) (H : Pt D Mn Y (Item I E C) → Y) : Vault E B ((I → Y) × Θ) :=
  viewRoot len enc dec decode sec okc Φ (H (rootPt k)) H

/-- The KEY with the view in its vault (`keyGen`). -/
def viewGen (mnemonic : ProbComp Mn) (H : Pt D Mn Y (Item I E C) → Y) :
    ProbComp (Vault E B ((I → Y) × Θ)) := do
  let m ← mnemonic
  return viewSeed len enc dec decode sec okc Φ (H (seedPt m)) H

/-- The KEY with the view is key generation through the points of a seed. -/
theorem viewGen_eq (mnemonic : ProbComp Mn) :
    (viewGen len enc dec decode sec okc Φ mnemonic : (Pt D Mn Y (Item I E C) → Y) → _) =
      realGen mnemonic (fun m (_ : Unit) => (seedPt m : Pt D Mn Y (Item I E C)))
        fun u => viewSeed len enc dec decode sec okc Φ (u ()) := rfl

/-- The first ideal key generation is the second real one (`idealGen_seed`, with the view). -/
theorem idealGen_viewSeed [Fintype I] [SampleableType Y] :
    idealGen (fun u : Unit → Y =>
        (viewSeed len enc dec decode sec okc Φ (u ()) : (Pt D Mn Y (Item I E C) → Y) → _)) =
      realGen unitDraw (fun k (_ : Unit) => (rootPt k : Pt D Mn Y (Item I E C)))
        fun u => viewRoot len enc dec decode sec okc Φ (u ()) := by
  funext H
  simp [idealGen, realGen, unitDraw, viewSeed]

/-- The second ideal key generation is the third real one (`idealGen_root`, with the view). -/
theorem idealGen_viewRoot [Fintype I] [SampleableType Y] :
    idealGen (fun u : Unit → Y =>
        (viewRoot len enc dec decode sec okc Φ (u ()) : (Pt D Mn Y (Item I E C) → Y) → _)) =
      realGen unitDraw (itemPt : Y → Item I E C → Pt D Mn Y (Item I E C))
        (viewOf len enc dec decode sec okc Φ) := by
  funext H
  simp [idealGen, realGen, unitDraw, viewRoot]

/-- The vault with the view reads the oracle only off the item points. -/
theorem readsOff_viewOf (v : Item I E C → Y) :
    ReadsOff (itemPt : Y → Item I E C → Pt D Mn Y (Item I E C))
      (viewOf len enc dec decode sec okc Φ v) :=
  fun H H' h => by
    unfold viewOf
    rw [readsOff_vaultOf len enc dec decode sec okc v H H' h]

/-- The same under the root. -/
theorem readsOff_viewRoot (u : Unit → Y) :
    ReadsOff (fun k (_ : Unit) => (rootPt k : Pt D Mn Y (Item I E C)))
      (viewRoot len enc dec decode sec okc Φ (u ())) := by
  intro H H' h
  have hi : (fun j => H (itemPt (u ()) j)) = fun j => H' (itemPt (u ()) j) :=
    funext fun j => h _ fun _ _ h => by cases h
  have hv := readsOff_vaultRoot len enc dec decode sec okc u H H' h
  unfold vaultRoot at hv
  unfold viewRoot viewOf
  rw [hv, hi]

/-- The same under the seed. -/
theorem readsOff_viewSeed (u : Unit → Y) :
    ReadsOff (fun m (_ : Unit) => (seedPt m : Pt D Mn Y (Item I E C)))
      (viewSeed len enc dec decode sec okc Φ (u ())) := by
  intro H H' h
  have hr : H (rootPt (u ())) = H' (rootPt (u ())) := h _ fun _ _ h => by cases h
  have hi : ∀ r, (fun j => H (itemPt r j)) = fun j => H' (itemPt r j) :=
    fun r => funext fun j => h _ fun _ _ h => by cases h
  have hv := readsOff_vaultSeed len enc dec decode sec okc u H H' h
  unfold vaultSeed vaultRoot at hv
  unfold viewSeed viewRoot viewOf
  rw [hv, hr, hi]

end viewvault

/-! ## The KEY with a view -/

section scheme
variable {Mn I Θ : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The Favilla KEY (`favillaKey`) whose vault also holds the view `Φ` of the values of its
    scalar tries. -/
noncomputable def favillaKeyView (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I E C) Answer (Vault E Bytes ((I → Answer) × Θ)) (Fin E → Bytes)
      (Sel E) Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (viewGen segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
      (keySec Lw cells) (ckeyOk ck) Φ mnemonic)

/-- The adversary's joint win against the KEY with a view on uniform item values (the last
    ideal key generation of the KDF steps). -/
noncomputable def idealViewAdv (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × Θ))) (Sel E) Bytes t) : ℝ≥0∞ :=
  Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key
      (idealGen (viewOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)))
      viewLeak adv}[
    wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key
      (idealGen (viewOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)))
      w.1 w.2.1 w.2.2 ∧ w.2.1.made]

/-- The KDF steps for the KEY with a view: the adversary's joint win is at most its joint win on
    uniform item values, plus `Q·(κ + 2^-255)` (the seed, the root and the items are queried
    with that probability). -/
theorem favilla_view_kdf_le (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × Θ))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) viewLeak adv ≤
      idealViewAdv Lw cells ck Φ allowed adm ht adv + (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) := by
  have e1 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun m _ e k b => seedPt_ne (enc segwitTag) m e k b)
    (fun u => viewSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    (readsOff_viewSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Vault.made
  have e2 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun r _ e k b => rootPt_ne (enc segwitTag) r e k b)
    (fun u => viewRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    (readsOff_viewRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Vault.made
  have e3 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (itemPt : Answer → Item I E C → FavPoint Mn I E C)
    allowed adm ht
    (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
    (fun r j e k b => itemPt_ne (enc segwitTag) r j e k b)
    (viewOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    (readsOff_viewOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Vault.made
  rw [idealGen_viewSeed] at e1
  rw [idealGen_viewRoot] at e2
  have h1 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    allowed adm ht seedPt_injective κ hκ
    (fun u => viewSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    Vault.key viewLeak adv Q hQ
  have h2 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    allowed adm ht rootPt_injective _ (fun c => (prEvent_unitDraw c).le)
    (fun u => viewRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ (u ()))
    Vault.key viewLeak adv Q hQ
  have h3 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (itemPt : Answer → Item I E C → FavPoint Mn I E C)
    allowed adm ht itemPt_injective _ (fun c => (prEvent_unitDraw c).le)
    (viewOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) Φ)
    Vault.key viewLeak adv Q hQ
  calc advantageMade (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) viewLeak adv
      ≤ idealViewAdv Lw cells ck Φ allowed adm ht adv +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add le_rfl h3)) h2)) h1)
    _ = idealViewAdv Lw cells ck Φ allowed adm ht adv +
          (Q : ℝ≥0∞) * (κ + ((2 ^ 256)⁻¹ + (2 ^ 256)⁻¹)) := by
        rw [card_answer, Nat.cast_pow, Nat.cast_ofNat]
        ring
    _ = _ := by rw [inv_two_pow_add]

omit [DecidableEq Mn] [DecidableEq I] in
/-- The KEY with a view returns the vault with the probability of the KEY. -/
theorem madeProb_view (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    madeProb (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) =
      madeProb (favillaKey Lw cells ck mnemonic allowed adm ht) := by
  unfold madeProb
  simp only [favillaKeyView, favillaKey, coreScheme_keygen, viewGen, keyGen, prEvent_norm]
  rfl

omit [DecidableEq Mn] [DecidableEq I] in
/-- An adversary that ignores the view plays the game of `favilla_key_at_rest_joint` with the
    same advantage: the game with the view extends it. -/
theorem advantageMade_view_forget (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    advantageMade (favillaKeyView Lw cells ck mnemonic Φ allowed adm ht) viewLeak
        (fun p => adv (p.1, (p.2.1, p.2.2.1))) =
      advantageMade (favillaKey Lw cells ck mnemonic allowed adm ht) keyLeak adv := by
  have hw : ∀ {W : Type} (kg : (FavPoint Mn I E C → Answer) → ProbComp (Vault E Bytes W)) H k a,
      wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
        allowed adm ht Vault.key kg) H k a ↔
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) H k.key a :=
    fun kg => wins_coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key kg (keySecrets Lw cells)
  simp only [advantageMade, experimentLeak, prEvent_norm, favillaKeyView, favillaKey,
    coreScheme_keygen, coreScheme_pk, viewGen, keyGen, hw]
  rfl

end scheme

end Introspection.PQSB
