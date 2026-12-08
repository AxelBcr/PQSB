import Introspection.PQSB.FavillaKey64
import Introspection.PQSB.FavillaKeyPrfMade

/-! The Favilla KEY with the seed and the root of 64 bytes of its code (`PQSB/FavillaKey64.lean`)
    in the mixed model of `PQSB/FavillaKeyPrf.lean`: PBKDF2 and `HMAC-SHA512(label, ·)` are
    random oracles, and the item values are a keyed function `F` of the whole 64-byte root.

    Model (`favillaKey64PrfRo`). The oracle and the points are those of `PQSB/FavillaKey64.lean`
    (`FavPoint64`: answers of 32 bytes, a 64-byte value the pair of the answers at its two
    halves).
    * The BIP-39 seed `s = PBKDF2(words, "mnemonic" | passphrase, 2048, 64)` (`g0/src/main.c:1552`,
      passed as `seed[64]` to `pqv_derive`, `pqv.c:199`): `(H (seedPt64 m false),
      H (seedPt64 m true))` for the words `m ← mnemonic`.
    * The root `r = HMAC-SHA512("Favilla PQSB lock v1", s)` (`pqv.c:205`):
      `(H (rootPt64 s false), H (rootPt64 s true))`, its first and its last 32 bytes.
    * The try of item `j`, the first 32 bytes of `HMAC-SHA512(r, tag | index | level | item |
      ctr)` (`pqv.c:185-193`): `F r j`, for any `F : Answer × Answer → Item I E C → Answer` (the
      64-byte key `r`). `PQSB/FavillaKey64Hmac.lean` takes `F` the first 32 bytes of HMAC-SHA512
      keyed by the 64 bytes of `r` on the 17-byte messages of `draw`.
    Departures from `pqv.c`: PBKDF2 is one call of the oracle (its 2048 iterations are not
    modelled), and PBKDF2 and the root's HMAC are random oracles (as in `PQSB/FavillaKey64.lean`).
    The oracle also has points that the KEY never reads (`rootPt`, `itemPt`, `itemPt64`: the
    item values come from `F`, not from the oracle).

    * `favilla_key64_at_rest_prf_ro`: for `E ≤ 110`, free parts of at least `2^200` scalars, any
      cell order, any `C`, words that take each value with probability at most `κ`, any `F`, and
      every adversary of the model that reads at most `Q` values and makes at most `2·Q` queries,
      `Pr[win ∧ made] ≤ Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152`, where `D_A` is
      `keyPrfDist`, the distinguisher of `PQSB/FavillaKeyPrf.lean` on the points of this oracle
      (`|I| + E·(C + 1)` queries to `F`, `keyPrfDist_within`).
      `favilla_key64_code_at_rest_prf_ro`: the same for every adversary of the code (one query
      returns both halves of a 64-byte value, `CodePt64`) that makes at most `Q` queries, with
      `D_A` the distinguisher of its trees of the model (`Derive.pairTree halves`).
    * `favilla_key64_made_prf_ro`: `Pr[made] ≥ 1 - (E·ρ^(C + 1) + 2^-127 + 2^-147 +
      Adv_PRF(D_made))`, with `D_made = keyMadeDist`; `favilla_key64_made_prf_ro_key`: the KEY as
      built (79 commitments, 66 tries), `Pr[made] ≥ 1 - (2^-82 + Adv_PRF(D_made))`.
    * `favilla_key64_at_rest_prf_ro_key`, `favilla_key64_code_at_rest_prf_ro_key`: the KEY as
      built, `Pr[win | made] ≤ (Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152) /
      (1 - (2^-82 + Adv_PRF(D_made)))`, for adversaries of the model and of the code as above.

    Proof. Two KDF steps of `PQSB/FavillaKey64.lean` (`Derive.swap_le`): the seed (items the
    halves `Bool`, `idealGen_seedRo64`) and the root (`idealGen_rootRo64`: after it the root is
    `Derive.pairDraw`, a uniform 64-byte value independent of the oracle). A query at a point of
    the seed is counted by value (`Derive.hitReads_le`): `Q·κ` for the words and `Q·2^-512` for
    the root. Then the PRF step `Derive.prf_le` with the root `pairDraw`, at distance `0` from a
    uniform root (`Derive.rootDist_pairDraw`), and the ideal game of `PQSB/FavillaKey.lean`
    (`favillaKey_ideal_le`, `offGen_le` for `2·Q` queries, `favilla_num64`). `Pr[made]`: an event
    of the vault keeps its probability through the two KDF steps (`Derive.keyEvent_eq`), the PRF
    step for an event of the key (`Derive.keyEvent_prf_le`) costs `Adv_PRF(D_made)`, and
    `favilla_key_not_made_ideal` bounds it under uniform item values.

    The setting: PBKDF2, the root's HMAC and the commitments are random oracles; that `F` is a
    PRF is the assumption (`Adv_PRF` is a term of the bounds); classical queries; no side
    channel. These bounds are for one vault, at rest, against the base scheme: no form for a
    spend, for several vaults or against the lock script is stated for this model. -/

namespace Introspection.Malleable.Chain.Derive
open OracleComp OracleSpec
open scoped ENNReal

/-- A uniform 64-byte value (`pairDraw`) is a uniform root. -/
theorem rootDist_pairDraw {Y : Type} [Fintype Y] [SampleableType Y] :
    rootDist (pairDraw : ProbComp (Y × Y)) = 0 := by
  simp [rootDist, prEvent_pairDraw, Fintype.card_prod, sq]

end Introspection.Malleable.Chain.Derive

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The vault of the mixed model under the 64-byte seed `s`: the root is the pair of the answers
    at its two root points, and the value of item `j` is `F root j`. -/
noncomputable def vaultSeedRo64 (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (F : Answer × Answer → Item I E C → Answer) (s : Answer × Answer)
    (H : FavPoint64 Mn I E C → Answer) : Vault E Bytes (I → Answer) :=
  vaultOf segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
    (keySec Lw cells) (ckeyOk ck) (F (H (rootPt64 s false), H (rootPt64 s true))) H

/-- The Favilla KEY on PQSB-segwit of the mixed model with the seed and the root of 64 bytes: the
    words `m ← mnemonic`, the seed and the root (pairs of random-oracle answers), the value
    `F root j` of each item `j`, then the vault as in `favillaKey` (`favillaKey64PrfRo_keygen`). -/
noncomputable def favillaKey64PrfRo (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (F : Answer × Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint64 Mn I E C) Answer (Vault E Bytes (I → Answer)) (Fin E → Bytes) (Sel E)
      Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (realGen mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
      fun u => vaultSeedRo64 Lw cells ck F (u false, u true))

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
theorem favillaKey64PrfRo_keygen (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (F : Answer × Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (H : FavPoint64 Mn I E C → Answer) :
    (favillaKey64PrfRo Lw cells ck mnemonic F allowed adm ht).keygen H = do
      let m ← mnemonic
      let s := (H (seedPt64 m false), H (seedPt64 m true))
      return vaultOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)
        (F (H (rootPt64 s false), H (rootPt64 s true))) H := rfl

section mixed
variable (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
  (ck : Fin (C + 1) → I) (F : Answer × Answer → Item I E C → Answer)

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
theorem readsOff_vaultSeedRo64 (u : Bool → Answer) :
    ReadsOff (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
      (vaultSeedRo64 Lw cells ck F (u false, u true)) := by
  intro H H' h
  have hr : ∀ b, H (rootPt64 (u false, u true) b) = H' (rootPt64 (u false, u true) b) :=
    fun b => h _ fun _ _ h => by cases h
  simp only [vaultSeedRo64, hr]
  exact vaultOf_congr segwitLen (enc segwitTag) (dec segwitTag) _ _ _ _ fun e k b =>
    h _ fun _ _ h => by cases h

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
theorem readsOff_vaultRootRo64 (u : Bool → Answer) :
    ReadsOff (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
      (vaultOf segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
        (keySec Lw cells) (ckeyOk ck) (F (u false, u true))) :=
  fun _ _ h => vaultOf_congr segwitLen (enc segwitTag) (dec segwitTag) _ _ _ _ fun e k b =>
    h _ fun _ _ h => by cases h

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
/-- After the seed step, the root is the pair of the answers at the root points of a uniform
    64-byte seed. -/
theorem idealGen_seedRo64 :
    idealGen (fun u : Bool → Answer =>
        (vaultSeedRo64 Lw cells ck F (u false, u true) : (FavPoint64 Mn I E C → Answer) → _)) =
      realGen pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
        fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
          (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)
          (F (u false, u true)) := by
  funext H
  simp [idealGen, realGen, pairDraw, vaultSeedRo64]

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
/-- After the root step, the root is a uniform 64-byte value independent of the oracle: the KEY
    is `prfGen` with the root `pairDraw`. -/
theorem idealGen_rootRo64 :
    idealGen (fun u : Bool → Answer =>
        (vaultOf segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
          (keySec Lw cells) (ckeyOk ck) (F (u false, u true)) :
          (FavPoint64 Mn I E C → Answer) → _)) =
      prfGen pairDraw F (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) := by
  funext H
  simp [idealGen, prfGen, pairDraw]

end mixed

/-- The Favilla KEY with the seed and the root of 64 bytes on PQSB-segwit at rest, with PBKDF2
    and `HMAC-SHA512(label, ·)` random oracles and the item values a keyed function `F` of the
    64-byte root, joint form: the adversary wins and the KEY returns the vault with probability
    at most `Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152`.

    For `E ≤ 110` entries, free parts of at least `2^200` scalars, any cell order, any number
    `C + 1` of tries, any co-signature key items `ck`, words that take each value with
    probability at most `κ`, any `F`, any `allowed` and `adm`, and every adversary that receives
    the commitments, `s >> 204` of every scalar and the values of all the items other than the
    vault's scalar items, reads at most `Q` values (both halves of a 64-byte value are one value)
    and makes at most `2·Q` queries. `Adv_PRF(D_A)` is the PRF advantage of `keyPrfDist`
    against `F`. -/
theorem favilla_key64_at_rest_prf_ro (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer × Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageMade (favillaKey64PrfRo Lw cells ck mnemonic F allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
        prfAdvantage F
          (keyPrfDist (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck allowed adm ht adv) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have e1 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
    allowed adm ht seedPt64_injective (fun m b e k x => seedPt64_ne (enc segwitTag) m b e k x)
    (fun u => vaultSeedRo64 Lw cells ck F (u false, u true))
    (readsOff_vaultSeedRo64 Lw cells ck F) Vault.key keyLeak adv Vault.made
  have e2 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
    allowed adm ht rootPt64_injective (fun s b e k x => rootPt64_ne (enc segwitTag) s b e k x)
    (fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (F (u false, u true)))
    (readsOff_vaultRootRo64 Lw cells ck F) Vault.key keyLeak adv Vault.made
  rw [idealGen_seedRo64] at e1
  rw [idealGen_rootRo64] at e2
  have e3 := prf_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
    allowed adm ht pairDraw F (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  rw [rootDist_pairDraw, add_zero] at e3
  have h1 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
    allowed adm ht whole seedPt64_whole κ hκ
    (fun u => vaultSeedRo64 Lw cells ck F (u false, u true)) Vault.key keyLeak adv Q hR
  have h2 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
    allowed adm ht whole rootPt64_whole _ (fun c => (prEvent_pairDraw c).le)
    (fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (F (u false, u true)))
    Vault.key keyLeak adv Q hR
  have h4 := (favillaKey_ideal_le (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck allowed adm ht
    adv).trans (offGen_le hE Lw hm cells (ckeyOk ck) allowed adm ht adv (2 * Q) hQ)
  calc advantageMade (favillaKey64PrfRo Lw cells ck mnemonic F allowed adm ht) keyLeak adv
      ≤ favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹ +
          prfAdvantage F
            (keyPrfDist (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck allowed adm ht adv) +
          (Q : ℝ≥0∞) * ((Fintype.card Answer : ℝ≥0∞) ^ 2)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add h4 le_rfl)) h2)) h1)
    _ = (Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          prfAdvantage F
            (keyPrfDist (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck allowed adm ht adv) +
          (favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹) := by
        rw [inv_card_answer_sq]
        ring
    _ ≤ _ := by
        gcongr
        exact favilla_num64 hE Q

/-- The Favilla KEY with the seed and the root of 64 bytes of the mixed model returns the vault
    with probability at least `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147 + Adv_PRF(D_made))`, for the
    fraction `ρ = (2^k - m)/2^k` of the tries that the sampler rejects, any words, any `F`, and
    the distinguisher `D_made = keyMadeDist` of `F`. -/
theorem favilla_key64_made_prf_ro (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (F : Answer × Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    1 - ((E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ +
        prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck)) ≤
      madeProb (favillaKey64PrfRo Lw cells ck mnemonic F allowed adm ht) := by
  have k1 := Derive.keyEvent_eq mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
    seedPt64_injective (fun u => vaultSeedRo64 Lw cells ck F (u false, u true))
    (readsOff_vaultSeedRo64 Lw cells ck F) fun v => ¬ v.made
  have k2 := Derive.keyEvent_eq pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
    rootPt64_injective
    (fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (F (u false, u true)))
    (readsOff_vaultRootRo64 Lw cells ck F) fun v => ¬ v.made
  rw [idealGen_seedRo64] at k1
  rw [idealGen_rootRo64] at k2
  have k3 := keyEvent_prf_le (D := FavPoint64 Mn I E C) pairDraw F
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) fun v => ¬ v.made
  rw [rootDist_pairDraw, add_zero] at k3
  have hnot :
      Pr{let H ← $ᵗ (FavPoint64 Mn I E C → Answer);
          let v ← (favillaKey64PrfRo Lw cells ck mnemonic F allowed adm ht).keygen H}[¬ v.made] ≤
      (E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ +
        prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck) := by
    simp only [favillaKey64PrfRo, coreScheme_keygen]
    rw [k1, k2]
    exact k3.trans (add_le_add
      (favilla_key_not_made_ideal (Mn := Kdf64 Mn Answer (Item I E C)) hE Lw hm cells ck
        ((fun m => ((.inl m, false) : Kdf64 Mn Answer (Item I E C))) <$> mnemonic) allowed adm
        ht) le_rfl)
  unfold madeProb
  rw [prEvent_two] at hnot ⊢
  have h := prEvent_not_eq_one_sub
    ($ᵗ (FavPoint64 Mn I E C → Answer) >>= (favillaKey64PrfRo Lw cells ck mnemonic F allowed adm
      ht).keygen) fun v => ¬ v.made
  simp only [not_not] at h
  rw [h]
  exact tsub_le_tsub_left hnot 1

/-- The joint form for adversaries of the code: every adversary that queries the code's
    functions (`CodePt64`: one query returns both halves of a 64-byte value) at most `Q` times,
    with the other hypotheses of `favilla_key64_at_rest_prf_ro`, wins and the KEY returns the
    vault with probability at most `Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152`, where `D_A`
    is the distinguisher of the adversary's trees of the model. -/
theorem favilla_key64_code_at_rest_prf_ro (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer × Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I E C)) (Answer × Answer) (Sel E) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMadePair (favillaKey64PrfRo Lw cells ck mnemonic F allowed adm ht) keyLeak halves
        adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
        prfAdvantage F (keyPrfDist (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck allowed adm ht
          fun p => pairTree halves <$> adv p) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageMadePair_eq]
  exact favilla_key64_at_rest_prf_ro hE Lw hm cells ck mnemonic κ hκ F allowed adm ht _ Q h2 hR

end main

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- The KEY as built (79 commitments, 66 tries) with the seed and the root of 64 bytes, of the
    mixed model, returns the vault with probability at least `1 - (2^-82 + Adv_PRF(D_made))`. -/
theorem favilla_key64_made_prf_ro_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (F : Answer × Answer → Item I 79 65 → Answer)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ +
        prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I 79 65)) (2 ^ 247 - 1) cells
          ck)) ≤
      madeProb (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht) :=
  le_trans (tsub_le_tsub_left (add_le_add key_num le_rfl) 1)
    (favilla_key64_made_prf_ro (by norm_num) _ hm_key cells ck mnemonic F allowed adm ht)

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries) with the seed and the
    root of 64 bytes, of the mixed model, at rest, given that it returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152) /
    (1 - (2^-82 + Adv_PRF(D_made)))`, for every adversary of the model that reads at most `Q`
    values and makes at most `2·Q` queries. -/
theorem favilla_key64_at_rest_prf_ro_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer × Answer → Item I 79 65 → Answer)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I 79 65) Answer
      ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageGivenMade (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht)
        keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          prfAdvantage F (keyPrfDist (Mn := Kdf64 Mn Answer (Item I 79 65)) (2 ^ 247 - 1) cells
            ck allowed adm ht adv) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ +
          prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I 79 65)) (2 ^ 247 - 1)
            cells ck))) :=
  ENNReal.div_le_div
    (favilla_key64_at_rest_prf_ro (by norm_num) _ hm_key cells ck mnemonic κ hκ F allowed adm ht
      adv Q hQ hR)
    (favilla_key64_made_prf_ro_key cells ck mnemonic F allowed adm ht)

/-- The Favilla KEY as built with the seed and the root of 64 bytes, of the mixed model, at rest,
    given that it returns the vault, for every adversary of the code that makes at most `Q`
    queries: the bound of `favilla_key64_at_rest_prf_ro_key`, with `D_A` the distinguisher of
    the adversary's trees of the model. -/
theorem favilla_key64_code_at_rest_prf_ro_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer × Answer → Item I 79 65 → Answer)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : (Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I 79 65)) (Answer × Answer) (Sel 79) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadePair (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht)
        keyLeak halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          prfAdvantage F (keyPrfDist (Mn := Kdf64 Mn Answer (Item I 79 65)) (2 ^ 247 - 1) cells
            ck allowed adm ht fun p => pairTree halves <$> adv p) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ +
          prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I 79 65)) (2 ^ 247 - 1)
            cells ck))) := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageGivenMadePair_eq]
  exact favilla_key64_at_rest_prf_ro_key cells ck mnemonic κ hκ F allowed adm ht _ Q h2 hR

end key

end Introspection.PQSB
