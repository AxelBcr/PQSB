import Introspection.Malleable.Chain.Derive64
import Introspection.Malleable.Chain.FavKey64Basic
import Introspection.PQSB.FavillaKey

/-! Security at rest of a PQSB-segwit vault that the Favilla KEY derives, with the seed and the
    root of 64 bytes of its code (`pqv_derive` in `g0/src/pqv.c` of favilla-key, commit
    `09174b0`). `PQSB/FavillaKey.lean` models both as 32-byte answers; this file models them as
    the code has them. The vault, the sampler, the cells, the co-signature key and the view of
    the adversary are those of `PQSB/FavillaKey.lean` (`vaultOf`, `keyTry`, `keySec`, `ckeyOk`,
    `keyLeak`); only the derivation of the item values changes (`Chain/FavKey64Basic.lean`).

    Model: the random-oracle model, classical queries, one uniform oracle with answers of
    32 bytes (`FavPoint64`). A value of 64 bytes is the pair of the answers at two tagged points
    of the same input, its first and its last 32 bytes (halves `false` and `true`); a uniform
    64-byte value is two independent uniform halves, so this is exact in the random-oracle model.
    * The BIP-39 seed `s = PBKDF2(words, "mnemonic" | passphrase, 2048, 64)` (computed in
      `g0/src/main.c:1552` and passed as `seed[64]` to `pqv_derive`, `pqv.c:199`):
      `(H (seedPt64 m false), H (seedPt64 m true))` for the words `m ← mnemonic`. Departure:
      PBKDF2 is one call of the oracle, its 2048 iterations are not modelled (as in
      `PQSB/FavillaKey.lean`).
    * The root `r = HMAC-SHA512("Favilla PQSB lock v1", s)` (`pqv.c:205`, `root[64]` at
      `pqv.c:184`): `(H (rootPt64 s false), H (rootPt64 s true))`, a function of the whole seed.
    * The try of item `j`: the first 32 bytes of `HMAC-SHA512(r, tag | index | level | item |
      ctr)` (`pqv.c:185-193`): `H (itemPt64 r j)`, a function of the whole root. The last
      32 bytes of that HMAC, which the code discards (`memcpy(out, h, 32)`, `pqv.c:193`), are
      the other half of the same input, a point that the KEY never reads.
    Departure, as in `PQSB/FavillaKey.lean`: both HMAC levels and PBKDF2 are random oracles;
    this is not a PRF argument. The oracle also has the points `rootPt` and `itemPt` of
    `PQSB/FavillaKey.lean` (a seed and a root of 32 bytes), which the KEY never reads, which
    stand for nothing in `pqv.c` and which the adversary of the code cannot query.

    Queries. The adversary of the code (`favilla_key64_code_at_rest_joint`,
    `favilla_key64_code_at_rest`) is a tree on the inputs of the code's functions
    (`CodePt64`: the chain points, the words, a 64-byte seed, a 64-byte root with an item); one
    query returns the pair of the two halves of the value (`Derive.pairOracle halves`), the
    32-byte answer twice at a chain point. It makes at most `Q` queries (`Tree.Within Q`). Its
    game is the game of its trees of the model (`Derive.pairTree halves`, two consecutive queries
    per query, `advantageMadePair_eq`), which read at most `Q` values and make at most `2·Q`
    queries (`Derive.pairTree_map`). The theorems for adversaries of the model state these two
    hypotheses: `Derive.Reads whole ∅ Q` (`whole` maps both halves of a 64-byte value to one
    value; a chain point is its own value; reading a value again is free) and
    `Tree.Within (2 * Q)`.

    * `favilla_key64_at_rest_joint`: for `E ≤ 110`, free parts of at least `2^200` scalars, any
      cell order, any `C`, and every adversary of the model that reads at most `Q` values and
      makes at most `2·Q` queries, `Pr[win ∧ made] ≤ Q·(κ + 2^-511) + (Q + 1)·2^-152`: the bound
      of `favilla_key_at_rest_joint` with `2^-255` replaced by `2^-511`.
      `favilla_key64_code_at_rest_joint`: the same bound for every adversary of the code that
      makes at most `Q` queries.
    * `favilla_key64_made`, `favilla_key64_made_key`: the KEY returns the vault with the
      probability of the 32-byte model (`madeProb_favillaKey64`): at least
      `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147)`, and at least `1 - 2^-82` as built.
    * `favilla_key64_at_rest`, `favilla_key64_code_at_rest`: the KEY as built (79 commitments,
      `L = 2^247 - 1`, 66 tries), `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-81)`,
      for adversaries of the model and of the code as above.

    Proof. The three KDF steps of `PQSB/FavillaKey.lean` (`Derive.swap_le`), with the halves as
    the items of the seed and of the root (`keyGen64_eq`, `idealGen_seed64`, `idealGen_root64`),
    then the same ideal game (`favillaKey_ideal_le`, `offGen_le` for `2·Q` queries). A query at
    a point of the seed is counted by value (`Derive.hitReads_le`): `Q·κ` for the words, and
    `Q·2^-512` for each of the seed and the root, uniform 64-byte values (`prEvent_pairDraw`).
    `favilla_num64`: the terms of the ideal game for `2·Q` queries are at most `(Q + 1)·2^-152`.
    `Pr[made]`: an event of the vault has the probability that it has under uniform item values,
    for both KEYs (`keyEvent_keyGen64`, `keyEvent_keyGen`), so `favilla_key_made` applies.

    The setting, as in `PQSB/FavillaKey.lean`: classical queries; PBKDF2 and HMAC-SHA512 random
    oracles (HMAC-SHA512 as a PRF: `PQSB/FavillaKey64Hmac.lean`); no side channel. Read from
    source: that the code is this model (`pqv.c`; `scripts/pqv_conformance.py` compares the two
    on test vaults). One vault, at rest: the lock script is `PQSB/FavillaKey64Lock.lean`; a
    spend and the union over the vaults of the same words are stated for the 32-byte model
    (`Compose/SegwitFlight.lean`, `PQSB/FavillaKeyMultiPerVault.lean`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-- The points of the oracle of the KEY with the seed and the root of 64 bytes. -/
abbrev FavPoint64 (Mn I : Type) (E C : ℕ) := Pt64 Point Mn Answer (Item I E C)

/-! ## Numbers -/

/-- The terms of the leak game for `2·Q` queries: at most `(Q + 1)·2^-152` for `E ≤ 110`. -/
theorem favilla_num64 {E : ℕ} (hE : E ≤ 110) (Q : ℕ) :
    favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨hW, hA, hE', hC, -⟩ := favilla_sums hE
  unfold favC0 favC1
  rw [card_answer]
  calc _ ≤ ((2 * Q : ℕ) : ℝ≥0∞) * ((110 * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((2 * Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((2 * Q + 1 : ℕ) : ℝ≥0∞) * (((110 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((110 : ℕ) : ℝ≥0∞) * ((220 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((2 * Q + 1 : ℕ) : ℝ≥0∞) * 110 + ((5995 : ℕ) : ℝ≥0∞)) * (2 ^ 190)⁻¹ := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by toReal_le

/-- A uniform value of 64 bytes takes each value with probability `2^-512`. -/
theorem inv_card_answer_sq : ((Fintype.card Answer : ℝ≥0∞) ^ 2)⁻¹ = (2 ^ 512)⁻¹ := by
  rw [card_answer, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]

theorem inv_two_pow_add512 : (2 ^ 512 : ℝ≥0∞)⁻¹ + (2 ^ 512)⁻¹ = (2 ^ 511)⁻¹ := by
  rw [pow_succ, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two,
    mul_one]

/-! ## The KEY -/

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The Favilla KEY on PQSB-segwit with the seed and the root of 64 bytes: the words
    `m ← mnemonic`, the seed, the root, the values of the items, then the vault of
    `favillaKey`. -/
noncomputable def favillaKey64 (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint64 Mn I E C) Answer (Vault E Bytes (I → Answer)) (Fin E → Bytes) (Sel E)
      Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (keyGen64 segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
      (keySec Lw cells) (ckeyOk ck) mnemonic)

/-- The KEY with 64-byte values returns the vault with the probability that the KEY of
    `PQSB/FavillaKey.lean` has on the same oracle, for any words `mnemonic'` of the latter. -/
theorem madeProb_favillaKey64 (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (mnemonic' : ProbComp (Kdf64 Mn Answer (Item I E C))) :
    madeProb (favillaKey64 Lw cells ck mnemonic allowed adm ht) =
      madeProb (favillaKey Lw cells ck mnemonic' allowed adm ht) := by
  unfold madeProb
  simp only [favillaKey64, favillaKey, coreScheme_keygen]
  rw [keyEvent_keyGen64 (P := Vault.made), keyEvent_keyGen (P := Vault.made)]

/-- The Favilla KEY with the seed and the root of 64 bytes on PQSB-segwit at rest, joint form:
    the adversary wins and the KEY returns the vault with probability at most
    `Q·(κ + 2^-511) + (Q + 1)·2^-152`.

    For `E ≤ 110` entries, free parts of at least `2^200` scalars, any cell order (`cells`, any
    function of the other item values), any number `C + 1` of tries, any co-signature key items
    `ck`, words that take each value with probability at most `κ`, any `allowed` and `adm`, and
    every adversary that receives the commitments, `s >> 204` of every scalar and the values of
    all the items other than the vault's scalar items, reads at most `Q` values (both halves of
    a 64-byte value are one value) and makes at most `2·Q` queries. -/
theorem favilla_key64_at_rest_joint (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageMade (favillaKey64 Lw cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have e1 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
    allowed adm ht seedPt64_injective (fun m b e k x => seedPt64_ne (enc segwitTag) m b e k x)
    (fun u => vaultSeed64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    (readsOff_vaultSeed64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  have e2 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
    allowed adm ht rootPt64_injective (fun s b e k x => rootPt64_ne (enc segwitTag) s b e k x)
    (fun u => vaultRoot64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    (readsOff_vaultRoot64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  have e3 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw
    (itemPt64 : Answer × Answer → Item I E C → FavPoint64 Mn I E C)
    allowed adm ht itemPt64_injective (fun r j e k x => itemPt64_ne (enc segwitTag) r j e k x)
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    (readsOff_vaultOf64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Vault.made
  rw [idealGen_seed64] at e1
  rw [idealGen_root64] at e2
  have h1 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (seedPt64 : Mn → Bool → FavPoint64 Mn I E C)
    allowed adm ht whole seedPt64_whole κ hκ
    (fun u => vaultSeed64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    Vault.key keyLeak adv Q hR
  have h2 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw (rootPt64 : Answer × Answer → Bool → FavPoint64 Mn I E C)
    allowed adm ht whole rootPt64_whole _ (fun c => (prEvent_pairDraw c).le)
    (fun u => vaultRoot64 segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u false, u true))
    Vault.key keyLeak adv Q hR
  have h3 := hitReads_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) pairDraw
    (itemPt64 : Answer × Answer → Item I E C → FavPoint64 Mn I E C)
    allowed adm ht whole itemPt64_whole _ (fun c => (prEvent_pairDraw c).le)
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    Vault.key keyLeak adv Q hR
  have h4 := (favillaKey_ideal_le (Mn := Kdf64 Mn Answer (Item I E C)) Lw cells ck allowed adm ht
    adv).trans (offGen_le hE Lw hm cells (ckeyOk ck) allowed adm ht adv (2 * Q) hQ)
  calc advantageMade (favillaKey64 Lw cells ck mnemonic allowed adm ht) keyLeak adv
      ≤ favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹ +
          (Q : ℝ≥0∞) * ((Fintype.card Answer : ℝ≥0∞) ^ 2)⁻¹ +
          (Q : ℝ≥0∞) * ((Fintype.card Answer : ℝ≥0∞) ^ 2)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add h4 h3)) h2)) h1)
    _ = (Q : ℝ≥0∞) * (κ + ((2 ^ 512)⁻¹ + (2 ^ 512)⁻¹)) +
          (favC0 E (2 * Q) + favC1 E (2 * Q) * (2 ^ 190)⁻¹) := by
        rw [inv_card_answer_sq]
        ring
    _ ≤ _ := by
        rw [inv_two_pow_add512]
        gcongr
        exact favilla_num64 hE Q

/-- The Favilla KEY with the seed and the root of 64 bytes returns the vault with probability at
    least `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147)`, the bound of `favilla_key_made`. -/
theorem favilla_key64_made (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    1 - ((E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹) ≤
      madeProb (favillaKey64 Lw cells ck mnemonic allowed adm ht) := by
  rw [madeProb_favillaKey64 Lw cells ck mnemonic allowed adm ht
    ((fun m => ((.inl m, false) : Kdf64 Mn Answer (Item I E C))) <$> mnemonic)]
  exact favilla_key_made hE Lw hm cells ck _ allowed adm ht

/-- The joint form for adversaries of the code: every adversary that queries the code's
    functions (`CodePt64`: one query returns both halves of a 64-byte value) at most `Q` times,
    with the other hypotheses of `favilla_key64_at_rest_joint`, wins and the KEY returns the vault
    with probability at most `Q·(κ + 2^-511) + (Q + 1)·2^-152`. -/
theorem favilla_key64_code_at_rest_joint (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I E C)) (Answer × Answer) (Sel E) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMadePair (favillaKey64 Lw cells ck mnemonic allowed adm ht) keyLeak halves adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageMadePair_eq]
  exact favilla_key64_at_rest_joint hE Lw hm cells ck mnemonic κ hκ allowed adm ht _ Q h2 hR

end main

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- The KEY as built, with the seed and the root of 64 bytes, returns the vault with probability
    at least `1 - 2^-82`. -/
theorem favilla_key64_made_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - (2 ^ 82 : ℝ≥0∞)⁻¹ ≤
      madeProb (favillaKey64 (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) :=
  le_trans (tsub_le_tsub_left key_num 1)
    (favilla_key64_made (by norm_num) _ hm_key cells ck mnemonic allowed adm ht)

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key), with the seed and the root of 64 bytes, at rest, given that it returns
    the vault: `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-81)`, for every
    adversary that reads at most `Q` values and makes at most `2·Q` queries. -/
theorem favilla_key64_at_rest (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I 79 65) Answer
      ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageGivenMade (favillaKey64 (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) keyLeak
        adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 82 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key64_at_rest_joint (by norm_num) _ hm_key cells ck mnemonic
          κ hκ allowed adm ht adv Q hQ hR)
          (favilla_key64_made_key cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key

/-- The Favilla KEY as built, with the seed and the root of 64 bytes, at rest, given that it
    returns the vault, for every adversary of the code that makes at most `Q` queries (one query
    returns both halves of a 64-byte value):
    `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-81)`. -/
theorem favilla_key64_code_at_rest (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : (Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I 79 65)) (Answer × Answer) (Sel 79) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadePair (favillaKey64 (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) keyLeak
        halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageGivenMadePair_eq]
  exact favilla_key64_at_rest cells ck mnemonic κ hκ allowed adm ht _ Q h2 hR

end key

end Introspection.PQSB
