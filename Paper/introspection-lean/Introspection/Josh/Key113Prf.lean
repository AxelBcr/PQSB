import Introspection.Josh.Key113x64
import Introspection.PQSB.FavillaKey64Hmac

/-! The Favilla KEY at 113 commitments with the seed and the root of 64 bytes, PRF route: the
    mixed model of `PQSB/FavillaKey64Prf.lean` (PBKDF2 and `HMAC-SHA512(label, ·)` random
    oracles, the item values a keyed function `F` of the 64-byte root) and its form with the
    item values of HMAC-SHA512 (`PQSB/FavillaKey64Hmac.lean`), for `E ≤ 125` and at `E = 113`.
    The proofs are those of the files above with `offGen_le_126`, `favilla_num64_125` and
    `favilla_key_made_126` (`Josh/Key113.lean`, `Josh/Key113x64.lean`); the old statements are
    untouched.

    * `favilla_key_not_made_ideal_126`, `favilla_key64_at_rest_prf_ro_125`,
      `favilla_key64_made_prf_ro_125`, `favilla_key64_code_at_rest_prf_ro_125`: for `E ≤ 125`
      (`E ≤ 126` for the first).
    * `favilla_key64_made_prf_ro_key_113`, `favilla_key64_at_rest_prf_ro_key_113`,
      `favilla_key64_code_at_rest_prf_ro_key_113`: the KEY at 113 commitments, `L = 2^247 - 1`,
      66 tries: `Pr[made] ≥ 1 - (2^-126 + Adv_PRF(D_made))` and `Pr[win | made] ≤
      (Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152) / (1 - (2^-126 + Adv_PRF(D_made)))`.
    * `favilla_key64_at_rest_hmac_125`, `favilla_key64_code_at_rest_hmac_125`,
      `favilla_key64_made_hmac_key_113`, `favilla_key64_at_rest_hmac_key_113`,
      `favilla_key64_code_at_rest_hmac_key_113`: the same with `F` the first 32 bytes of
      HMAC-SHA512 keyed by the whole root on the messages of `draw`, and `Adv_PRF^HMAC` for the
      PRF advantage of HMAC-SHA512 with 64-byte keys.

    The scope is that of `PQSB/FavillaKey64Prf.lean` and `PQSB/FavillaKey64Hmac.lean`: one vault,
    at rest, against the base scheme; that HMAC-SHA512 is a PRF is the assumption. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- `favilla_key_not_made_ideal` for `E ≤ 126`: with uniform item values the KEY returns no vault
    with probability at most `E·ρ^(C + 1) + 2^-127 + 2^-147`. -/
theorem favilla_key_not_made_ideal_126 (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
  have hm0 := favilla_key_made_126 hE Lw hm cells ck mnemonic allowed adm ht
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

/-- `favilla_key64_at_rest_prf_ro` for `E ≤ 125`: the adversary wins and the KEY returns the
    vault with probability at most `Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152`. -/
theorem favilla_key64_at_rest_prf_ro_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
    adv).trans (offGen_le_126 (hE.trans (by norm_num)) Lw hm cells (ckeyOk ck) allowed adm ht adv
      (2 * Q) hQ)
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
        exact favilla_num64_125 hE Q

/-- `favilla_key64_made_prf_ro` for `E ≤ 125`: the KEY of the mixed model returns the vault with
    probability at least `1 - (E·ρ^(C + 1) + 2^-127 + 2^-147 + Adv_PRF(D_made))`. -/
theorem favilla_key64_made_prf_ro_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
      (favilla_key_not_made_ideal_126 (Mn := Kdf64 Mn Answer (Item I E C)) (hE.trans (by norm_num))
        Lw hm cells ck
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

/-- `favilla_key64_code_at_rest_prf_ro` for `E ≤ 125`: every adversary of the code that makes at
    most `Q` queries wins and the KEY returns the vault with probability at most
    `Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152`. -/
theorem favilla_key64_code_at_rest_prf_ro_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
  exact favilla_key64_at_rest_prf_ro_125 hE Lw hm cells ck mnemonic κ hκ F allowed adm ht _ Q h2 hR

/-- `favilla_key64_at_rest_hmac` for `E ≤ 125`: `Pr[win ∧ made] ≤ Q·(κ + 2^-512) +
    Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152`, for the item values of HMAC-SHA512 keyed by the
    64-byte root. -/
theorem favilla_key64_at_rest_hmac_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hC : C + 1 ≤ 2 ^ 32)
    (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin E) (c : Fin (C + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageMade (favillaKey64PrfRo Lw cells ck mnemonic (hmacItem64 hmac index level msgI)
        allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
        PRFScheme.prfAdvantage (hmacPrf hmac) (hmacAdvA (Mn := Kdf64 Mn Answer (Item I E C))
          index level msgI Lw cells ck allowed adm adv) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  rw [hmacAdvA, ← prfAdvantage_hmacItem64 hmac (hE.trans (by norm_num)) hC hI hsep,
    prfAdvantage_keyPrfDistLazy Lw cells ck allowed adm adv _ ht]
  exact favilla_key64_at_rest_prf_ro_125 hE Lw hm cells ck mnemonic κ hκ _ allowed adm ht adv Q hQ
    hR

/-- `favilla_key64_code_at_rest_hmac` for `E ≤ 125`: the bound of
    `favilla_key64_at_rest_hmac_125` for every adversary of the code that makes at most `Q`
    queries. -/
theorem favilla_key64_code_at_rest_hmac_125 (hE : E ≤ 125) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hC : C + 1 ≤ 2 ^ 32)
    (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin E) (c : Fin (C + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I E C)) (Answer × Answer) (Sel E) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMadePair (favillaKey64PrfRo Lw cells ck mnemonic (hmacItem64 hmac index level msgI)
        allowed adm ht) keyLeak halves adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
        PRFScheme.prfAdvantage (hmacPrf hmac) (hmacAdvA (Mn := Kdf64 Mn Answer (Item I E C))
          index level msgI Lw cells ck allowed adm fun p => pairTree halves <$> adv p) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  rw [hmacAdvA, ← prfAdvantage_hmacItem64 hmac (hE.trans (by norm_num)) hC hI hsep,
    prfAdvantage_keyPrfDistLazy Lw cells ck allowed adm _ _ ht]
  exact favilla_key64_code_at_rest_prf_ro_125 hE Lw hm cells ck mnemonic κ hκ _ allowed adm ht adv
    Q hQ

end main

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- The KEY at 113 commitments (66 tries) with the seed and the root of 64 bytes, of the mixed
    model, returns the vault with probability at least `1 - (2^-126 + Adv_PRF(D_made))`. -/
theorem favilla_key64_made_prf_ro_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (F : Answer × Answer → Item I 113 65 → Answer)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t) :
    1 - ((2 ^ 126 : ℝ≥0∞)⁻¹ +
        prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I 113 65)) (2 ^ 247 - 1) cells
          ck)) ≤
      madeProb (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht) :=
  le_trans (tsub_le_tsub_left (add_le_add key_num_113 le_rfl) 1)
    (favilla_key64_made_prf_ro_125 (by norm_num) _ hm_tags_113 cells ck mnemonic F allowed adm ht)

/-- The Favilla KEY at 113 commitments (`L = 2^247 - 1`, 66 tries) with the seed and the root of
    64 bytes, of the mixed model, at rest, given that it returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-512) + Adv_PRF(D_A) + (Q + 1)·2^-152) /
    (1 - (2^-126 + Adv_PRF(D_made)))`, for every adversary of the model that reads at most `Q`
    values and makes at most `2·Q` queries. -/
theorem favilla_key64_at_rest_prf_ro_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer × Answer → Item I 113 65 → Answer)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I 113 65) Answer
      ((Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer))) (Sel 113) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageGivenMade (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht)
        keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          prfAdvantage F (keyPrfDist (Mn := Kdf64 Mn Answer (Item I 113 65)) (2 ^ 247 - 1) cells
            ck allowed adm ht adv) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 126 : ℝ≥0∞)⁻¹ +
          prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I 113 65)) (2 ^ 247 - 1)
            cells ck))) :=
  ENNReal.div_le_div
    (favilla_key64_at_rest_prf_ro_125 (by norm_num) _ hm_tags_113 cells ck mnemonic κ hκ F allowed
      adm ht adv Q hQ hR)
    (favilla_key64_made_prf_ro_key_113 cells ck mnemonic F allowed adm ht)

/-- The Favilla KEY at 113 commitments with the seed and the root of 64 bytes, of the mixed model,
    at rest, given that it returns the vault, for every adversary of the code that makes at most
    `Q` queries: the bound of `favilla_key64_at_rest_prf_ro_key_113`. -/
theorem favilla_key64_code_at_rest_prf_ro_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (F : Answer × Answer → Item I 113 65 → Answer)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : (Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I 113 65)) (Answer × Answer) (Sel 113) Bytes
        t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadePair (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic F allowed adm ht)
        keyLeak halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          prfAdvantage F (keyPrfDist (Mn := Kdf64 Mn Answer (Item I 113 65)) (2 ^ 247 - 1) cells
            ck allowed adm ht fun p => pairTree halves <$> adv p) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 126 : ℝ≥0∞)⁻¹ +
          prfAdvantage F (keyMadeDist (Mn := Kdf64 Mn Answer (Item I 113 65)) (2 ^ 247 - 1)
            cells ck))) := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageGivenMadePair_eq]
  exact favilla_key64_at_rest_prf_ro_key_113 cells ck mnemonic κ hκ F allowed adm ht _ Q h2 hR

/-- The KEY at 113 commitments (66 tries) with the seed and the root of 64 bytes and the item
    values of HMAC-SHA512 keyed by the root returns the vault with probability at least
    `1 - (2^-126 + Adv_PRF^HMAC(D_made))`. -/
theorem favilla_key64_made_hmac_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 113) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t) :
    1 - ((2 ^ 126 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
        (hmacAdvMade (Mn := Kdf64 Mn Answer (Item I 113 65)) index level msgI (2 ^ 247 - 1)
          cells ck)) ≤
      madeProb (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic
        (hmacItem64 hmac index level msgI) allowed adm ht) := by
  rw [hmacAdvMade, ← prfAdvantage_hmacItem64 hmac (by norm_num) (by norm_num) hI hsep,
    prfAdvantage_keyMadeDistLazy]
  exact favilla_key64_made_prf_ro_key_113 cells ck mnemonic _ allowed adm ht

/-- The Favilla KEY at 113 commitments (`L = 2^247 - 1`, 66 tries) with the seed and the root of
    64 bytes and the item values of HMAC-SHA512 keyed by the root, at rest, given that it returns
    the vault: `Pr[win | made] ≤ (Q·(κ + 2^-512) + Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152) /
    (1 - (2^-126 + Adv_PRF^HMAC(D_made)))`, for every adversary of the model that reads at most
    `Q` values and makes at most `2·Q` queries. -/
theorem favilla_key64_at_rest_hmac_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 113) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I 113 65) Answer
      ((Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer))) (Sel 113) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageGivenMade (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic
        (hmacItem64 hmac index level msgI) allowed adm ht) keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          PRFScheme.prfAdvantage (hmacPrf hmac)
            (hmacAdvA (Mn := Kdf64 Mn Answer (Item I 113 65)) index level msgI (2 ^ 247 - 1)
              cells ck allowed adm adv) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 126 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
          (hmacAdvMade (Mn := Kdf64 Mn Answer (Item I 113 65)) index level msgI (2 ^ 247 - 1)
            cells ck))) :=
  ENNReal.div_le_div
    (favilla_key64_at_rest_hmac_125 (by norm_num) _ hm_tags_113 cells ck mnemonic κ hκ hmac index
      level msgI (by norm_num) hI hsep allowed adm ht adv Q hQ hR)
    (favilla_key64_made_hmac_key_113 cells ck mnemonic hmac index level msgI hI hsep allowed adm
      ht)

/-- The Favilla KEY at 113 commitments with the seed and the root of 64 bytes and the item
    values of HMAC-SHA512 keyed by the root, at rest, given that it returns the vault, for every
    adversary of the code that makes at most `Q` queries: the bound of
    `favilla_key64_at_rest_hmac_key_113`. -/
theorem favilla_key64_code_at_rest_hmac_key_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 113) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 113)) → Fin t → Sel 113 → Bool)
    (adm : (Fin t → Sel 113) → Bool) (ht : 0 < t)
    (adv : (Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I 113 65)) (Answer × Answer) (Sel 113) Bytes
        t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadePair (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic
        (hmacItem64 hmac index level msgI) allowed adm ht) keyLeak halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          PRFScheme.prfAdvantage (hmacPrf hmac)
            (hmacAdvA (Mn := Kdf64 Mn Answer (Item I 113 65)) index level msgI (2 ^ 247 - 1)
              cells ck allowed adm fun p => pairTree halves <$> adv p) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 126 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
          (hmacAdvMade (Mn := Kdf64 Mn Answer (Item I 113 65)) index level msgI (2 ^ 247 - 1)
            cells ck))) := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageGivenMadePair_eq]
  exact favilla_key64_at_rest_hmac_key_113 cells ck mnemonic κ hκ hmac index level msgI hI hsep
    allowed adm ht _ Q h2 hR

end key

end Introspection.PQSB
