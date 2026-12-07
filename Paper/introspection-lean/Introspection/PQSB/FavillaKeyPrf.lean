import Introspection.Malleable.Chain.DerivePrf
import Introspection.PQSB.FavillaKey

/-! Security at rest of a PQSB-segwit vault of the Favilla KEY with the item values from a
    pseudorandom function (PRF) in place of a random oracle: the PRF route of issue #7. The KEY
    is `favillaKey` (`PQSB/FavillaKeyBasic.lean`, `pqv_derive` in `g0/src/pqv.c` of favilla-key)
    with one change, the item values: the value of item `j` is `F root j` for a keyed function
    `F` (`HMAC-SHA512(root, ·)`), and `F` is assumed to be a PRF. The vault is then derived
    from the item values as in `favillaKey` (the cells, the sampler with `C + 1` tries, the
    openings, the co-signature key, the refusal of equal commitments). The commitments
    `HASH160` stay a random oracle: the uniform oracle on `FavPoint` at the chain points.

    Two models of the root.
    * `favillaKeyPrfRo`, the KEY as built under the assumption of issue #7: the words
      `m ← mnemonic`, the seed `H (seedPt m)` (PBKDF2) and the root `H (rootPt seed)`
      (`HMAC-SHA512(label, seed)`) are answers of the random oracle, as in `favillaKey`; only
      the root-keyed HMAC is a PRF. The item points of the oracle are not read.
    * `favillaKeyPrf`, the PRF step alone: a root `s ← root` of any finite type `S` with any
      law. It reads the oracle at the chain points only.
    In both, the points that the KEY does not read are independent of the vault, so an
    adversary that never queries them is one of the adversaries of the theorems.

    PRF game (`Chain/DerivePrf.lean`). Real world: `F s` for a uniform `s`; ideal world: a
    uniform function of the items; `prfAdvantage F D = |Pr[real] - Pr[ideal]|`. The
    distinguisher `keyPrfDist` (`D_A`) of an adversary `A` queries every item
    (`Fintype.card I + E·(C + 1)` queries of `F`, `keyPrfDist_within`), draws the whole oracle
    itself (it answers `A` at every point, the seed and root points included), derives the
    vault from the answers, runs `A` on the commitments and the view `keyLeak`, and accepts
    when `A` wins and the KEY returns the vault. With a uniform root, the game is its real
    world and the game with uniform item values its ideal world (`Derive.game_uniform`,
    `Derive.game_idealGen`). The same `D_A` serves both theorems.

    * `favilla_key_at_rest_prf_ro`: for `E ≤ 110`, free parts of at least `2^200` scalars, any
      cell order, any `C`, words that take each value with probability at most `κ`, any `F`,
      and every adversary that makes at most `Q` queries,
      `Pr[win ∧ made] ≤ Q·(κ + 2^-256) + Adv_PRF(D_A) + (Q + 1)·2^-152`. Proof: the seed step
      of `favilla_key_at_rest_joint` (`Derive.swap_le`, `Derive.hit_le`: `Q·κ`) and the root
      step (`Q·2^-256`) make the root a uniform answer independent of the oracle
      (`idealGen_seedRo`, `idealGen_rootRo`); the game is then that of `favillaKeyPrf` with a
      uniform root (`Derive.rootDist_unitDraw`), and `Derive.prf_le` with the bound of the
      ideal world. There is no item step, so the `2^-255` of the random-oracle model is
      `2^-256` here.
    * `favilla_key_at_rest_prf`: for any root law, `Pr[win ∧ made] ≤ (Q + 1)·2^-152 +
      Adv_PRF(D_A) + δ_root`, where `δ_root = rootDist root` is the statistical distance of the
      root from a uniform root (`0` for a uniform root, `Derive.rootDist_uniform`). The ideal
      world is bounded by `favillaKey_ideal_le`, `offGen_le` and `favilla_num`.

    Departures from `pqv.c`.
    * Line 205 (the root `HMAC-SHA512("Favilla PQSB lock v1", seed)`) and the BIP-39 seed (the
      `seed[64]` of line 199, PBKDF2 of the words): random oracles in `favillaKeyPrfRo`, as in
      `PQSB/FavillaKey.lean`, with the seed and the root of 32 bytes (64 in the code; that this
      only makes them easier to guess is argued there, not proved). In `favillaKeyPrf` the
      root has any law and the bound pays `δ_root`; the key of line 205 is the public label,
      so no PRF assumption makes the root uniform.
    * Lines 185 to 195 (`draw`): a try is the first 32 bytes (line 193) of `HMAC-SHA512(root,
      tag | index | level | item | ctr)` (line 192). The model has `F root j` for the items
      `j : Item I E C`, which stand for these 17-byte messages (read by hand). The assumption
      is that `F` is a PRF; that this follows from HMAC-SHA512 being a PRF under the root (an
      injective encoding of the items, a truncation to 32 bytes) is the standard argument, not
      checked in Lean.
    * As in `PQSB/FavillaKey.lean`: the cells are any function of the other values (lines 221
      to 227), the sampler (228 to 237), the refusal of equal commitments (243 to 245) and the
      co-signature key (247 to 251) are those of `favillaKey`, and `HASH160` (line 241) is a
      random oracle.

    Not covered. In `favilla_key_at_rest_prf`, that the root is uniform: `δ_root` is a term of
    the bound, not an assumption; for a root that is a function of the words,
    `δ_root ≥ Pr[root ∈ T] - |T|/|S|` for the set `T` of their roots (`Derive.rootDist_ge`),
    near `1`, which is why the KEY as built is `favilla_key_at_rest_prf_ro`. A standard-model
    argument for the commitments, the seed and the root (they stay a random oracle). The rest
    of the list of `PQSB/FavillaKey.lean` (quantum queries, spends, side channels, one vault at
    a time, the lock script).

    Further files. `keyPrfDist` and `keyMadeDist` draw the oracle as a whole table: the lazy
    versions with the same advantage and their query counts are in `PQSB/FavillaKeyLazy.lean`.
    `Pr[made]` and `Pr[win | made]` of the mixed model are in `PQSB/FavillaKeyPrfMade.lean`. The
    bounds with the PRF advantage of HMAC-SHA512 itself (the 17-byte messages of `draw`, the
    truncation to 32 bytes) are in `PQSB/FavillaKeyHmac.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

variable {Mn I S : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The Favilla KEY on PQSB-segwit with the item values of a keyed function: the root
    `s ← root`, the value `F s j` of each item `j`, then the vault as in `favillaKey`. -/
noncomputable def favillaKeyPrf (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (root : ProbComp S)
    (F : S → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I E C) Answer (Vault E Bytes (I → Answer)) (Fin E → Bytes) (Sel E)
      Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (prfGen root F (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)))

/-- The distinguisher `D_A` of the adversary against the KEY: it queries every item, draws the
    hash oracle, derives the vault, runs the adversary on the commitments and `keyLeak`, and
    accepts when the adversary wins and the KEY returns the vault. -/
noncomputable def keyPrfDist (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    ProbComp (OTree (Item I E C) Answer (ProbComp Prop)) :=
  prfDist segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed adm
    ht (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made

omit [DecidableEq Mn] in
/-- `D_A` makes `|I| + E·(C + 1)` queries: one per item. -/
theorem keyPrfDist_within (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    ∀ T ∈ support (keyPrfDist Lw cells ck allowed adm ht adv),
      T.Within (Fintype.card I + E * (C + 1)) := by
  have h := prfDist_within segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) allowed adm ht (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  simpa [keyPrfDist, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h

/-- The distinguisher `D_made` of the event that the KEY returns no vault: it queries every item,
    draws the hash oracle, derives the vault, and accepts when it is not made. The oracle points
    `FavPoint Mn I E C` are named by `Mn`. -/
noncomputable def keyMadeDist (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) :
    ProbComp (OTree (Item I E C) Answer (ProbComp Prop)) :=
  keyDist (D := FavPoint Mn I E C) (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
    (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) fun v => ¬ v.made

omit [DecidableEq Mn] in
/-- `D_made` makes `|I| + E·(C + 1)` queries: one per item. -/
theorem keyMadeDist_within (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) :
    ∀ T ∈ support (keyMadeDist (Mn := Mn) Lw cells ck),
      T.Within (Fintype.card I + E * (C + 1)) := by
  have h := keyDist_within (D := FavPoint Mn I E C) (vaultOf segwitLen (enc segwitTag)
    (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    fun v => ¬ v.made
  simpa [keyMadeDist, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h

/-- The Favilla KEY on PQSB-segwit at rest with the item values of a keyed function `F`, joint
    form: the adversary wins and the KEY returns the vault with probability at most
    `(Q + 1)·2^-152 + Adv_PRF(D_A) + δ_root`.

    For `E ≤ 110` entries, free parts of at least `2^200` scalars, any cell order, any number
    `C + 1` of tries, any co-signature key items `ck`, any root `root` of a finite type `S` and
    any `F`, any `allowed` and `adm`, and every adversary that receives the commitments,
    `s >> 204` of every scalar and the values of all the items other than the vault's scalar
    items, and makes at most `Q` queries. `Adv_PRF(D_A)` is the PRF advantage of `keyPrfDist`
    against `F` and `δ_root = rootDist root` the statistical distance of the root from a uniform
    root. -/
theorem favilla_key_at_rest_prf (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) [Fintype S] [SampleableType S] (root : ProbComp S)
    (F : S → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyPrf Lw cells ck root F allowed adm ht) keyLeak adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        prfAdvantage F (keyPrfDist Lw cells ck allowed adm ht adv) + rootDist root := by
  refine (prf_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
    allowed adm ht root F (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact (favillaKey_ideal_le Lw cells ck allowed adm ht adv).trans
    ((offGen_le hE Lw hm cells (ckeyOk ck) allowed adm ht adv Q hQ).trans (favilla_num hE Q))

/-! ## The KEY as built: random-oracle seed and root, PRF items -/

/-- The vault of the mixed model under the seed `k`: the root is the answer `H (rootPt k)`, and
    the value of item `j` is `F root j`. -/
noncomputable def vaultSeedRo (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (F : Answer → Item I E C → Answer) (k : Answer) (H : FavPoint Mn I E C → Answer) :
    Vault E Bytes (I → Answer) :=
  vaultOf segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
    (keySec Lw cells) (ckeyOk ck) (F (H (rootPt k))) H

/-- The Favilla KEY on PQSB-segwit of the mixed model: the words `m ← mnemonic`, the seed
    `H (seedPt m)` and the root `H (rootPt seed)` (random-oracle answers), the value `F root j`
    of each item `j`, then the vault as in `favillaKey` (`favillaKeyPrfRo_keygen`). -/
noncomputable def favillaKeyPrfRo (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (F : Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I E C) Answer (Vault E Bytes (I → Answer)) (Fin E → Bytes) (Sel E)
      Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (realGen mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
      fun u => vaultSeedRo Lw cells ck F (u ()))

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
theorem favillaKeyPrfRo_keygen (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (F : Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (H : FavPoint Mn I E C → Answer) :
    (favillaKeyPrfRo Lw cells ck mnemonic F allowed adm ht).keygen H = do
      let m ← mnemonic
      return vaultOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)
        (F (H (rootPt (H (seedPt m))))) H := rfl

section mixed
variable (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
  (ck : Fin (C + 1) → I) (F : Answer → Item I E C → Answer)

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
theorem readsOff_vaultSeedRo (u : Unit → Answer) :
    ReadsOff (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
      (vaultSeedRo Lw cells ck F (u ())) := by
  intro H H' h
  have hr : H (rootPt (u ())) = H' (rootPt (u ())) := h _ fun _ _ h => by cases h
  simp only [vaultSeedRo, hr]
  exact vaultOf_congr segwitLen (enc segwitTag) (dec segwitTag) _ _ _ _ fun e k b =>
    h _ fun _ _ h => by cases h

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
theorem readsOff_vaultRootRo (u : Unit → Answer) :
    ReadsOff (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
      (vaultOf segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
        (keySec Lw cells) (ckeyOk ck) (F (u ()))) :=
  fun _ _ h => vaultOf_congr segwitLen (enc segwitTag) (dec segwitTag) _ _ _ _ fun e k b =>
    h _ fun _ _ h => by cases h

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
/-- After the seed step, the root is the answer at the root point of a uniform seed. -/
theorem idealGen_seedRo :
    idealGen (fun u : Unit → Answer =>
        (vaultSeedRo Lw cells ck F (u ()) : (FavPoint Mn I E C → Answer) → _)) =
      realGen unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
        fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
          (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (F (u ())) := by
  funext H
  simp [idealGen, realGen, unitDraw, vaultSeedRo]

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
/-- After the root step, the root is uniform and independent of the oracle: the KEY is
    `favillaKeyPrf` with the root `unitDraw`. -/
theorem idealGen_rootRo :
    idealGen (fun u : Unit → Answer =>
        (vaultOf segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
          (keySec Lw cells) (ckeyOk ck) (F (u ())) : (FavPoint Mn I E C → Answer) → _)) =
      prfGen unitDraw F (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) := by
  funext H
  simp [idealGen, prfGen, unitDraw]

end mixed

/-- The Favilla KEY on PQSB-segwit at rest, with PBKDF2 and `HMAC-SHA512(label, ·)` random
    oracles and the root-keyed HMAC a PRF `F`, joint form: the adversary wins and the KEY
    returns the vault with probability at most `Q·(κ + 2^-256) + Adv_PRF(D_A) + (Q + 1)·2^-152`.

    For `E ≤ 110` entries, free parts of at least `2^200` scalars, any cell order, any number
    `C + 1` of tries, any co-signature key items `ck`, words that take each value with
    probability at most `κ`, any `F`, any `allowed` and `adm`, and every adversary that
    receives the commitments, `s >> 204` of every scalar and the values of all the items other
    than the vault's scalar items, and makes at most `Q` queries. `Adv_PRF(D_A)` is the PRF
    advantage of `keyPrfDist` against `F`. -/
theorem favilla_key_at_rest_prf_ro (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyPrfRo Lw cells ck mnemonic F allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 256)⁻¹) +
        prfAdvantage F (keyPrfDist Lw cells ck allowed adm ht adv) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have e1 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun m _ e k b => seedPt_ne (enc segwitTag) m e k b)
    (fun u => vaultSeedRo Lw cells ck F (u ())) (readsOff_vaultSeedRo Lw cells ck F)
    Vault.key keyLeak adv Vault.made
  have e2 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun r _ e k b => rootPt_ne (enc segwitTag) r e k b)
    (fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (F (u ())))
    (readsOff_vaultRootRo Lw cells ck F) Vault.key keyLeak adv Vault.made
  rw [idealGen_seedRo] at e1
  rw [idealGen_rootRo] at e2
  have e3 := prf_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
    allowed adm ht unitDraw F (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  rw [rootDist_unitDraw, add_zero] at e3
  have h1 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    allowed adm ht seedPt_injective κ hκ (fun u => vaultSeedRo Lw cells ck F (u ()))
    Vault.key keyLeak adv Q hQ
  have h2 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    allowed adm ht rootPt_injective _ (fun c => (prEvent_unitDraw c).le)
    (fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (F (u ())))
    Vault.key keyLeak adv Q hQ
  have h4 := (favillaKey_ideal_le Lw cells ck allowed adm ht adv).trans
    ((offGen_le hE Lw hm cells (ckeyOk ck) allowed adm ht adv Q hQ).trans (favilla_num hE Q))
  calc advantageMade (favillaKeyPrfRo Lw cells ck mnemonic F allowed adm ht) keyLeak adv
      ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
          prfAdvantage F (keyPrfDist Lw cells ck allowed adm ht adv) +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add h4 le_rfl)) h2)) h1)
    _ = _ := by
        rw [card_answer, Nat.cast_pow, Nat.cast_ofNat]
        ring

end Introspection.PQSB
