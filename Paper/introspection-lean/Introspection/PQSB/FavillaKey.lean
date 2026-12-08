import Introspection.Malleable.Chain.DeriveSwap
import Introspection.Malleable.Chain.DeriveHit
import Introspection.Malleable.Chain.FavKeySample
import Introspection.Malleable.Chain.FavKeyFail
import Introspection.PQSB.FavillaKeyMask
import Introspection.PQSB.FavillaKeyBlock
import Introspection.PQSB.Numeric

/-! Security at rest of a PQSB-segwit vault that the Favilla KEY derives, as its code does it
    (`pqv_derive`, `pqv_coarse`, `pqv_export` in `g0/src/pqv.c` of favilla-key). The first
    model, `Legacy/FavillaFirst/AtRest.lean`, follows the description of issue #7 and is
    superseded by this one, which follows the code.

    Model: the random-oracle model, classical queries. One uniform oracle on tagged points
    (`FavPoint`): the links of the chains (SHA256, RIPEMD160) and the three levels of the key
    derivation, each with a tag of its own: the BIP-39 seed `PBKDF2(words, passphrase)` (one
    call; one query of the adversary is one full evaluation), the root
    `HMAC-SHA512("Favilla PQSB lock v1", seed)`, and the value of each item
    `HMAC-SHA512(root, tag | index | level | item | ctr)`, its first 32 bytes. Both HMAC levels
    and PBKDF2 are random oracles: this is not a PRF argument. The seed and the root have
    64 bytes in the code and 32 in the model, so the code is not literally an instance of the
    theorem; that this only makes them easier to guess is argued, not proved. The words
    `m ← mnemonic` take each value with probability at most `κ`; `κ` must cover the words and
    the passphrase.

    The KEY (`favillaKey`, `PQSB/FavillaKeyBasic.lean`). The items are the vault's scalar
    items `("scal", j, ctr)` for `j < E` and `ctr ≤ C`, and every other item `I`: the cell order
    `"perm"`, the co-signature key `"ckey"`, and the items of every other vault and level made
    from the same words. A try is read big-endian, masked to its low `keyBits` bits
    (`u_bitlen(spread)`), and accepted below `spread = freeWidth` (`keyTry`); scalar `j` is
    `lo + width·cell_j + x` for the first accepted try `x`; its secret is its opening
    `DER(RX, s) | 0x01` and its commitment `HASH160` of it. The cells are any function of the
    other values (the code's Fisher-Yates order of the `"perm"` items is one). The KEY returns
    the vault (`Vault.made`) when every scalar accepts one of its `C + 1` tries, the
    commitments are pairwise distinct, and one of the `C + 1` tries of the co-signature key is a
    secret key (`0 < key < n`); otherwise it returns an error and derives nothing more. The code
    has `C = 65`: 66 tries. Its other errors (an unknown level, `sbits <= 200`, `build_script`)
    cannot happen for a given build.

    Attacker view (`keyLeak`), at rest, for one vault: the commitments, `s >> 204` of every
    scalar (`pqv_coarse`, read here from the openings), and the values of all the items other
    than the vault's scalar items. Any function of these values is covered, since the
    adversary can compute it: the co-signature public and secret keys and every co-signature,
    the cell order, the export (`FVPL`, version, level, index, program, public key, `N`, the
    commitments, the top bits), and everything about the other vaults of the same words, their
    exports and the openings of the spent ones included. A view that also needs the hash
    chains (the commitments of another vault) is computed by the adversary with queries,
    counted in `Q`. The program `SHA256(witness script)` of this vault is a function of its
    commitments and public key, but the script is longer than 520 bytes, so it is no point
    of the model and is not counted in `Q`: it is a public function, independent of the
    oracle, that the adversary computes itself.

    * `favilla_key_at_rest_joint`: for `E ≤ 110`, free parts of at least `2^200` scalars, any
      cell order, any `C`, and every adversary that makes at most `Q` queries,
      `Pr[win ∧ made] ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152`: the bound of
      `favilla_at_rest_distinct`, with the code's sampler and a larger view.
    * `favilla_key_made`: `Pr[made] ≥ 1 - (E·ρ^(C + 1) + 2^-127 + 2^-147)`, for the fraction
      `ρ = (2^k - spread)/2^k` of the tries that the sampler rejects; `ρ ≤ 1/2`.
    * `favilla_key_at_rest`: the KEY as built (79 commitments, `PQV_N` in `pqv.h`;
      `L = 2^247 - 1`, which `pqv_layout` sets for
      every level it accepts; 66 tries): `ρ ≈ 0.392`, `Pr[made] ≥ 1 - 2^-82`
      (`favilla_key_made_key`), and
      `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`. Equal commitments are
      refused, so the `2^-147` of `favilla_at_rest` is not in this bound.

    Proof. Three KDF steps (`Derive.swap_le`, `Derive.hit_le`), as in
    `Legacy/FavillaFirst/AtRest.lean`, for a key that carries the other values: the item
    values become uniform at a cost of `Q·(κ + 2^-256 + 2^-256)`. Given that every scalar
    accepts a try, its accepted value is
    uniform below `spread` and independent of everything else, the other values included
    (`ideal_le`, from the symmetry `keyTry_symmetric`), so the game is at most the game with
    uniform offsets (`offGen`). There, for fixed other values the cells are fixed, and the
    argument of `favilla_at_rest_distinct` (blocks of the top bits and the cell, average
    guessing probability `2^-190`) gives `offGen_le`. `Pr[made]`: the same KDF steps for an
    event of the vault (`Derive.keyEvent_eq`), `fail_le` and `keyTry_reject` for the sampler,
    `ckey_le` for the co-signature key, `offGen_not_injective` for equal commitments.
    `favillaKey_ideal_le`, `offGen_le` and `offGen_not_injective` are the cases `N = E` of
    `favillaKeyMulti_ideal_le`, `offGenMulti_le` and `offGenMulti_not_injective`, stated for `N`
    entries in `E` cells: `V` vaults of the same words (`PQSB/FavillaKeyMulti.lean`).

    Not modelled. Quantum queries. Spends of this vault: its openings, the `SHA256` tags of
    its pins and the KEY's answers to the phone for it (at rest only). The dry run
    (`reveal = 0`) reads the scalars only through `pqv_coarse`, so it is a function of the
    top bits and the request; this is read by hand from `pqv.c`, not checked in Lean. Side
    channels (`pqv_stage`, timing, faults). That the KEY's code is this model (read by hand
    from `pqv.c`). The lock script: `PQSB/FavillaKeyLock.lean` composes this model with the
    opening that an accepting execution of the KEY's lock holds at its first pinned position
    (`Script.segwit_opening`), in `favilla_key_lock_at_rest`; the pool rule at every position
    is `Script.segwit_pool`, which that bound does not need. One vault at a time: the bound
    holds for each vault, given all the others; the union over the vaults of the same words,
    with the seed term paid once, is `PQSB/FavillaKeyMulti.lean`. One opening is enough: the
    bounds hold for `t = 1`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N E C t : ℕ}

/-- An event of two draws is an event of their composition. -/
theorem prEvent_two {α β : Type} (A : ProbComp α) (B : α → ProbComp β) (p : β → Prop) :
    Pr{let a ← A; let b ← B a}[p b] = Pr{let b ← A >>= B}[p b] :=
  congrArg prEvent (map_bind _ _ _).symm

/-- `1 - b ≤ Pr[p]` when `Pr[¬p] ≤ b`. -/
theorem one_sub_le_prEvent {α : Type} (mx : ProbComp α) (p : α → Prop) (b : ℝ≥0∞)
    (h : Pr{let x ← mx}[¬ p x] ≤ b) : 1 - b ≤ Pr{let x ← mx}[p x] := by
  have e := prEvent_not_eq_one_sub mx fun x => ¬ p x
  simp only [not_not] at e
  rw [e]
  exact tsub_le_tsub_left h 1

omit [DecidableEq Mn] in
/-- The KEY on uniform item values is at most the game with uniform other values and uniform
    offsets, for `N` entries in `E₀` cells (`favillaKey_ideal_le` is the case `N = E₀`). -/
theorem favillaKeyMulti_ideal_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (okc : (I → Answer) → Prop)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I N C) Answer
      ((Fin N → Bytes) × ((Fin N → Fin (2 ^ 52)) × (I → Answer))) (Sel N) Bytes t) :
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (idealGen (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
          (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc))) keyLeak
        adv}[
      wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (idealGen (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
          (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc)))
        w.1 w.2.1 w.2.2 ∧ w.2.1.made] ≤
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc))
        keyLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] := by
  have hw : ∀ (kg : (FavPoint Mn I N C → Answer) → ProbComp (Vault N Bytes (I → Answer))) H k a,
      wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key kg) H k a ↔
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) H k.key a :=
    fun kg => wins_coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key kg (keySecrets Lw cells)
  simp only [experimentLeak, prEvent_norm, coreScheme_keygen, coreScheme_pk, hw]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine (ideal_le (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) segwitLen (enc segwitTag)
    (dec segwitTag) (keySec Lw cells) okc
    (keyTry_symmetric (keyBits_le Lw E₀) (freeWidth_lt_keyBits Lw E₀).le) H _
    fun v hv => ?_).trans ?_
  · simp [Vault.made, hv]
  · exact CommitReveal.prEvent_bind_mono _ _ _ fun v _ =>
      prEvent_mono _ _ _ fun a h => ⟨h.1, h.2.2⟩

omit [DecidableEq Mn] in
/-- The KEY on uniform item values is at most the game with uniform other values and uniform
    offsets. -/
theorem favillaKey_ideal_le (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (idealGen (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
          (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)))) keyLeak adv}[
      wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (idealGen (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
          (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))))
        w.1 w.2.1 w.2.2 ∧ w.2.1.made] ≤
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) (ckeyOk ck)))
        keyLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] :=
  favillaKeyMulti_ideal_le Lw E cells (ckeyOk ck) allowed adm ht adv

/-- The three KDF steps (the seed, the root and the item values) for `N` entries in `E₀` cells
    and any acceptance `okc` of the other values: the forger's joint win against the KEY is at
    most `Q·(κ + 2^-255)` plus its win in the game with uniform other values and offsets, which
    `B` bounds (`offGen_le`, `offGenMulti_le`). It is the proof of `favilla_key_at_rest_joint`,
    for one vault, and of `favillaKeyMulti_distinct_le`, for several. -/
theorem favillaGen_joint_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (okc : (I → Answer) → Prop)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I N C) Answer
      ((Fin N → Bytes) × ((Fin N → Fin (2 ^ 52)) × (I → Answer))) (Sel N) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (B : ℝ≥0∞)
    (hB : Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag))
        (dec segwitTag) (keySecrets Lw cells) allowed adm ht Vault.key
        (offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc)) keyLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] ≤ B) :
    advantageMade (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key
      (keyGen segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc mnemonic)) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + B := by
  have e1 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I N C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun m _ e k b => seedPt_ne (enc segwitTag) m e k b)
    (fun u => vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc (u ()))
    (readsOff_vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc)
    Vault.key keyLeak adv Vault.made
  have e2 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I N C))
    allowed adm ht (fun _ _ _ _ => rfl) (fun r _ e k b => rootPt_ne (enc segwitTag) r e k b)
    (fun u => vaultRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc (u ()))
    (readsOff_vaultRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc)
    Vault.key keyLeak adv Vault.made
  have e3 := Derive.swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (itemPt : Answer → Item I N C → FavPoint Mn I N C)
    allowed adm ht
    (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
    (fun r j e k b => itemPt_ne (enc segwitTag) r j e k b)
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc)
    (readsOff_vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc)
    Vault.key keyLeak adv Vault.made
  rw [idealGen_seed] at e1
  rw [idealGen_root] at e2
  have h1 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I N C))
    allowed adm ht seedPt_injective κ hκ
    (fun u => vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc (u ()))
    Vault.key keyLeak adv Q hQ
  have h2 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I N C))
    allowed adm ht rootPt_injective _ (fun c => (prEvent_unitDraw c).le)
    (fun u => vaultRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc (u ()))
    Vault.key keyLeak adv Q hQ
  have h3 := Derive.hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecrets Lw cells) unitDraw (itemPt : Answer → Item I N C → FavPoint Mn I N C)
    allowed adm ht itemPt_injective _ (fun c => (prEvent_unitDraw c).le)
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc)
    Vault.key keyLeak adv Q hQ
  have h4 := (favillaKeyMulti_ideal_le Lw E₀ cells okc allowed adm ht adv).trans hB
  calc _ ≤ B + (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add h4 h3)) h2)) h1)
    _ = (Q : ℝ≥0∞) * (κ + ((2 ^ 256)⁻¹ + (2 ^ 256)⁻¹)) + B := by
        rw [card_answer, Nat.cast_pow, Nat.cast_ofNat]
        ring
    _ = _ := by rw [inv_two_pow_add]

/-- An event of the vault has the same probability under the KEY and under uniform item values
    (the three KDF steps, `Derive.keyEvent_eq`), for `N` entries in `E₀` cells and any
    acceptance `okc` of the other values. -/
theorem favillaGen_keyEvent (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (okc : (I → Answer) → Prop)
    (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (R : Vault N Bytes (I → Answer) → Prop) :
    Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
        let v ← (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          (keySecrets Lw cells) allowed adm ht Vault.key
          (keyGen segwitLen (enc segwitTag) (dec segwitTag)
            (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc mnemonic)).keygen
          H}[R v] =
      Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
          let v ← idealGen (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
            (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc) H}[R v] := by
  have k1 := Derive.keyEvent_eq mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I N C))
    (fun _ _ _ _ => rfl)
    (fun u => vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc (u ()))
    (readsOff_vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc) R
  have k2 := Derive.keyEvent_eq unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I N C))
    (fun _ _ _ _ => rfl)
    (fun u => vaultRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc (u ()))
    (readsOff_vaultRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc) R
  have k3 := Derive.keyEvent_eq unitDraw (itemPt : Answer → Item I N C → FavPoint Mn I N C)
    (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc)
    (readsOff_vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc) R
  rw [idealGen_seed] at k1
  rw [idealGen_root] at k2
  simp only [coreScheme_keygen, keyGen_eq]
  rw [k1, k2, k3]

/-- The KEY fails to derive its vaults: a scalar accepts none of its tries (the fraction `ρ` of
    the tries is rejected), or the acceptance `okc` of the other values fails (`εc`). -/
theorem favillaGen_notOk_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (okc : (I → Answer) → Prop)
    (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t) (εc : ℝ≥0∞)
    (hok : Pr{let w ← draw I Answer}[¬ okc w] ≤ εc) :
    Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
        let v ← (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          (keySecrets Lw cells) allowed adm ht Vault.key
          (keyGen segwitLen (enc segwitTag) (dec segwitTag)
            (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc mnemonic)).keygen
          H}[¬ v.ok] ≤
      εc + (N : ℝ≥0∞) *
        (((2 ^ keyBits Lw E₀ - freeWidth Lw E₀ : ℕ) : ℝ≥0∞) / 2 ^ keyBits Lw E₀) ^ (C + 1) := by
  rw [favillaGen_keyEvent Lw E₀ cells okc mnemonic allowed adm ht (fun v => ¬ v.ok)]
  refine CommitReveal.prEvent_bind_le _ _ fun H _ => ?_
  refine (notOk_le (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) segwitLen (enc segwitTag)
    (dec segwitTag) (keySec Lw cells) okc H _ hok).trans (add_le_add le_rfl ?_)
  refine (fail_le (C := C) (keyTry (keyBits Lw E₀) (freeWidth Lw E₀))).trans (le_of_eq ?_)
  rw [keyTry_reject (keyBits_le Lw E₀) (freeWidth_lt_keyBits Lw E₀).le]

/-- The KEY derives its vaults but two commitments are equal: at most `εi`, a bound on two equal
    commitments in the game with uniform other values and offsets (`offGen_not_injective`,
    `offGenMulti_not_injective`). -/
theorem favillaGen_okNotInj_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (okc : (I → Answer) → Prop)
    (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t) (εi : ℝ≥0∞)
    (hinj :
      Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
          let v ← offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells)
            okc H}[¬ Function.Injective v.key.2] ≤ εi) :
    Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
        let v ← (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          (keySecrets Lw cells) allowed adm ht Vault.key
          (keyGen segwitLen (enc segwitTag) (dec segwitTag)
            (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) okc mnemonic)).keygen
          H}[v.ok ∧ ¬ Function.Injective v.key.2] ≤ εi := by
  rw [favillaGen_keyEvent Lw E₀ cells okc mnemonic allowed adm ht
    (fun v => v.ok ∧ ¬ Function.Injective v.key.2)]
  refine le_trans ?_ hinj
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  refine (ideal_le (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) segwitLen (enc segwitTag)
    (dec segwitTag) (keySec Lw cells) okc
    (keyTry_symmetric (keyBits_le Lw E₀) (freeWidth_lt_keyBits Lw E₀).le) H _
    fun v hv => ?_).trans ?_
  · simp [hv]
  · exact CommitReveal.prEvent_bind_mono _ _ _ fun v _ => prEvent_pure_mono And.right

/-- The Favilla KEY on PQSB-segwit at rest, joint form: the adversary wins and the KEY returns
    the vault with probability at most `Q·(κ + 2^-255) + (Q + 1)·2^-152`.

    For `E ≤ 110` entries, free parts of at least `2^200` scalars, any cell order (`cells`, any
    function of the other item values), any number `C + 1` of tries, any co-signature key items
    `ck`, words that take each value with probability at most `κ`, any `allowed` and `adm`, and
    every adversary that receives the commitments, `s >> 204` of every scalar and the values of
    all the items other than the vault's scalar items, and makes at most `Q` queries. -/
theorem favilla_key_at_rest_joint (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKey Lw cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (favillaGen_joint_le Lw E cells (ckeyOk ck) mnemonic κ hκ allowed adm ht adv Q hQ _
    (offGen_le hE Lw hm cells (ckeyOk ck) allowed adm ht adv Q hQ)).trans ?_
  gcongr
  exact favilla_num hE Q

/-- The Favilla KEY on PQSB-segwit returns the vault with probability at least
    `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147)`, for the fraction `ρ = (2^k - m)/2^k` of the tries that
    the sampler rejects (`k = keyBits`, `m = freeWidth`): a scalar accepts none of its `C + 1`
    tries, the co-signature key fails its first try (`2^-127`), or two commitments are equal
    (`2^-147`). -/
theorem favilla_key_made (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    1 - ((E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹) ≤
      madeProb (favillaKey Lw cells ck mnemonic allowed adm ht) := by
  unfold madeProb
  rw [prEvent_two]
  refine one_sub_le_prEvent _ _ _ ?_
  refine (prEvent_mono _ _ (fun v => ¬ v.ok ∨ (v.ok ∧ ¬ Function.Injective v.key.2))
    fun v h => ?_).trans ((prEvent_or_le _ _ _).trans ?_)
  · by_cases hv : v.ok
    exacts [Or.inr ⟨hv, fun hi => h ⟨hv, hi⟩⟩, Or.inl hv]
  · rw [← prEvent_two, ← prEvent_two]
    calc _ ≤ ((2 ^ 127)⁻¹ + (E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
            2 ^ keyBits Lw E) ^ (C + 1)) + (2 ^ 147)⁻¹ :=
          add_le_add (favillaGen_notOk_le Lw E cells (ckeyOk ck) mnemonic allowed adm ht _
            (ckey_le ck))
            (favillaGen_okNotInj_le Lw E cells (ckeyOk ck) mnemonic allowed adm ht _
              (offGen_not_injective (Mn := Mn) (C := C) hE Lw hm cells (ckeyOk ck)))
      _ = _ := by ring

end main

/-! ## The KEY as built: 79 commitments -/

/-- The free width of the KEY's cells: `L = 2^247 - 1` (a 59-byte position) and 79 cells. -/
theorem freeWidth_key :
    freeWidth (2 ^ 247 - 1) 79 =
      274822996607554261290121008723151680028758378880060454797115019851724401705 := by
  norm_num [freeWidth, width, hi, lo, curveOrder]

instance : NeZero (freeWidth (2 ^ 247 - 1) 79) := ⟨by rw [freeWidth_key]; norm_num⟩

theorem hm_key : 2 ^ 200 ≤ freeWidth (2 ^ 247 - 1) 79 := by
  rw [freeWidth_key]; norm_num

/-- The KEY keeps 248 bits of each try. -/
theorem keyBits_key : keyBits (2 ^ 247 - 1) 79 = 248 := by
  unfold keyBits
  rw [freeWidth_key]
  refine le_antisymm (Nat.size_le.mpr (by norm_num)) (Nat.lt_size.mpr (by norm_num))

/-- The fraction of the tries that the KEY's sampler rejects is at most `157/400`. -/
theorem key_rho :
    (((2 ^ keyBits (2 ^ 247 - 1) 79 - freeWidth (2 ^ 247 - 1) 79 : ℕ) : ℝ≥0∞) /
        2 ^ keyBits (2 ^ 247 - 1) 79) ≤ 157 / 400 := by
  rw [keyBits_key, freeWidth_key]
  norm_num
  toReal_le

/-- With 66 tries per scalar, the KEY returns an error with probability at most `2^-82`. -/
theorem key_num :
    (79 : ℝ≥0∞) * (((2 ^ keyBits (2 ^ 247 - 1) 79 - freeWidth (2 ^ 247 - 1) 79 : ℕ) : ℝ≥0∞) /
        2 ^ keyBits (2 ^ 247 - 1) 79) ^ (65 + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ ≤ (2 ^ 82)⁻¹ := by
  have hρ := key_rho
  calc _ ≤ (79 : ℝ≥0∞) * (157 / 400) ^ (65 + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ := by gcongr
    _ ≤ _ := by toReal_le

/-- `(1 - 2^-82)^-1 ≤ 1 + 2^-81`. -/
theorem inv_one_sub_key : (1 - (2 ^ 82 : ℝ≥0∞)⁻¹)⁻¹ ≤ 1 + (2 ^ 81)⁻¹ := by
  have hr : (2 ^ 82 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ one_le_two)
  have hr' : (2 ^ 82 : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by norm_num) : 1 < 2 ^ 82))
  have h0 : (1 - (2 ^ 82 : ℝ≥0∞)⁻¹) ≠ 0 := (tsub_pos_of_lt hr').ne'
  refine (ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr h0) (by simp)).mp ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hr ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top (by simp)]
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- The KEY as built returns the vault with probability at least `1 - 2^-82`. -/
theorem favilla_key_made_key (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn) (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - (2 ^ 82 : ℝ≥0∞)⁻¹ ≤ madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) :=
  le_trans (tsub_le_tsub_left key_num 1)
    (favilla_key_made (by norm_num) _ hm_key cells ck mnemonic allowed adm ht)

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest, given that it returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`. -/
theorem favilla_key_at_rest (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 79 65) Answer
      ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKey (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 82 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key_at_rest_joint (by norm_num) _ hm_key cells ck mnemonic κ
          hκ allowed adm ht adv Q hQ) (favilla_key_made_key cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key

end key

end Introspection.PQSB
