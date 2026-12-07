import Introspection.PQSB.FavillaKeyPrf

/-! The Favilla KEY of the mixed model (`favillaKeyPrfRo`, `PQSB/FavillaKeyPrf.lean`: PBKDF2 and
    `HMAC-SHA512(label, ·)` random oracles, the root-keyed HMAC a PRF `F`) returns the vault with
    high probability, and the bound at rest given that it does.

    * `favilla_key_made_prf_ro`: `Pr[made] ≥ 1 - (E·ρ^(C + 1) + 2^-127 + 2^-147 +
      Adv_PRF(D_made))`, for the fraction `ρ` of the tries that the sampler rejects; `D_made` is
      `keyMadeDist`, the distinguisher of the event that the KEY returns no vault (it queries
      every item, `keyMadeDist_within`, draws the oracle, derives the vault and accepts when it
      is not made).
    * `favilla_key_made_prf_ro_key`: the KEY as built (79 commitments, 66 tries),
      `Pr[made] ≥ 1 - (2^-82 + Adv_PRF(D_made))`.
    * `favilla_key_at_rest_prf_ro_key`: the KEY as built, `Pr[win | made] ≤
      (Q·(κ + 2^-256) + Adv_PRF(D_A) + (Q + 1)·2^-152) / (1 - (2^-82 + Adv_PRF(D_made)))`.

    Proof of `favilla_key_made_prf_ro`. An event of the key alone has the same probability before
    and after a KDF step (`Derive.keyEvent_eq`, no cost): after the seed and the root steps the
    root is uniform (`idealGen_seedRo`, `idealGen_rootRo`), and the PRF step for an event of the
    key (`Derive.keyEvent_prf_le`) leads to uniform item values at the cost of
    `Adv_PRF(D_made)`. With uniform item values the event has the probability it has in the
    random-oracle model after its three KDF steps, which `favilla_key_made` bounds. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- With uniform item values the KEY returns no vault with probability at most
    `E·ρ^(C + 1) + 2^-127 + 2^-147`: the bound of `favilla_key_made`, carried back through the
    three KDF steps of the random-oracle model. -/
theorem favilla_key_not_made_ideal (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Pr{let H ← $ᵗ (FavPoint Mn I E C → Answer);
        let v ← idealGen (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
          (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) H}[¬ v.made] ≤
      (E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ := by
  have k1 := Derive.keyEvent_eq mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    (fun _ _ _ _ => rfl)
    (fun u => vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u ()))
    (readsOff_vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    fun v => ¬ v.made
  have k2 := Derive.keyEvent_eq unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    (fun _ _ _ _ => rfl)
    (fun u => vaultRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (u ()))
    (readsOff_vaultRoot segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    fun v => ¬ v.made
  have k3 := Derive.keyEvent_eq unitDraw (itemPt : Answer → Item I E C → FavPoint Mn I E C)
    (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    (readsOff_vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    fun v => ¬ v.made
  rw [idealGen_seed] at k1
  rw [idealGen_root] at k2
  have hm0 := favilla_key_made hE Lw hm cells ck mnemonic allowed adm ht
  have heq :
      Pr{let H ← $ᵗ (FavPoint Mn I E C → Answer);
          let v ← (favillaKey Lw cells ck mnemonic allowed adm ht).keygen H}[¬ v.made] =
        Pr{let H ← $ᵗ (FavPoint Mn I E C → Answer);
            let v ← idealGen (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
              (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) H}[
          ¬ v.made] := by
    simp only [favillaKey, coreScheme_keygen, keyGen_eq]
    rw [k1, k2, k3]
  rw [← heq]
  unfold madeProb at hm0
  rw [prEvent_two] at hm0 ⊢
  rw [prEvent_not_eq_one_sub]
  exact (tsub_le_tsub_left hm0 1).trans (tsub_le_iff_right.mpr le_add_tsub)

/-- The Favilla KEY of the mixed model returns the vault with probability at least
    `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147 + Adv_PRF(D_made))`, for the fraction
    `ρ = (2^k - m)/2^k` of the tries that the sampler rejects (`k = keyBits`, `m = freeWidth`),
    any words, any `F`, and the distinguisher `D_made = keyMadeDist` of `F`. -/
theorem favilla_key_made_prf_ro (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (F : Answer → Item I E C → Answer)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    1 - ((E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ +
        prfAdvantage F (keyMadeDist (Mn := Mn) Lw cells ck)) ≤
      madeProb (favillaKeyPrfRo Lw cells ck mnemonic F allowed adm ht) := by
  have k1 := Derive.keyEvent_eq mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    (fun _ _ _ _ => rfl) (fun u => vaultSeedRo Lw cells ck F (u ()))
    (readsOff_vaultSeedRo Lw cells ck F) fun v => ¬ v.made
  have k2 := Derive.keyEvent_eq unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    (fun _ _ _ _ => rfl)
    (fun u => vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (F (u ())))
    (readsOff_vaultRootRo Lw cells ck F) fun v => ¬ v.made
  rw [idealGen_seedRo] at k1
  rw [idealGen_rootRo] at k2
  have k3 := keyEvent_prf_le (D := FavPoint Mn I E C) unitDraw F
    (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) fun v => ¬ v.made
  rw [rootDist_unitDraw, add_zero] at k3
  have hnot :
      Pr{let H ← $ᵗ (FavPoint Mn I E C → Answer);
          let v ← (favillaKeyPrfRo Lw cells ck mnemonic F allowed adm ht).keygen H}[¬ v.made] ≤
      (E : ℝ≥0∞) * (((2 ^ keyBits Lw E - freeWidth Lw E : ℕ) : ℝ≥0∞) /
        2 ^ keyBits Lw E) ^ (C + 1) + (2 ^ 127)⁻¹ + (2 ^ 147)⁻¹ +
        prfAdvantage F (keyMadeDist (Mn := Mn) Lw cells ck) := by
    simp only [favillaKeyPrfRo, coreScheme_keygen]
    rw [k1, k2]
    exact k3.trans (add_le_add
      (favilla_key_not_made_ideal hE Lw hm cells ck mnemonic allowed adm ht) le_rfl)
  unfold madeProb
  rw [prEvent_two] at hnot ⊢
  have h := prEvent_not_eq_one_sub
    ($ᵗ (FavPoint Mn I E C → Answer) >>= (favillaKeyPrfRo Lw cells ck mnemonic F allowed adm
      ht).keygen) fun v => ¬ v.made
  simp only [not_not] at h
  rw [h]
  exact tsub_le_tsub_left hnot 1

/-- The KEY as built (79 commitments, 66 tries) of the mixed model returns the vault with
    probability at least `1 - (2^-82 + Adv_PRF(D_made))`. -/
theorem favilla_key_made_prf_ro_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (F : Answer → Item I 79 65 → Answer)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ + prfAdvantage F (keyMadeDist (Mn := Mn) (2 ^ 247 - 1) cells ck)) ≤
      madeProb (favillaKeyPrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht) :=
  le_trans (tsub_le_tsub_left (add_le_add key_num le_rfl) 1)
    (favilla_key_made_prf_ro (by norm_num) _ hm_key cells ck mnemonic F allowed adm ht)

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries) of the mixed model at
    rest, given that it returns the vault: `Pr[win | made] ≤ (Q·(κ + 2^-256) + Adv_PRF(D_A) +
    (Q + 1)·2^-152) / (1 - (2^-82 + Adv_PRF(D_made)))`. -/
theorem favilla_key_at_rest_prf_ro_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer → Item I 79 65 → Answer)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 79 65) Answer
      ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKeyPrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht)
        keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 256)⁻¹) +
          prfAdvantage F (keyPrfDist (2 ^ 247 - 1) cells ck allowed adm ht adv) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ +
          prfAdvantage F (keyMadeDist (Mn := Mn) (2 ^ 247 - 1) cells ck))) :=
  ENNReal.div_le_div
    (favilla_key_at_rest_prf_ro (by norm_num) _ hm_key cells ck mnemonic κ hκ F allowed adm ht
      adv Q hQ)
    (favilla_key_made_prf_ro_key cells ck mnemonic F allowed adm ht)

end Introspection.PQSB
