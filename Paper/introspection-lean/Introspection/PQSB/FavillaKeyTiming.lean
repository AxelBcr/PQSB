import Introspection.PQSB.FavillaKeyView

/-! Security at rest of a PQSB-segwit vault that the Favilla KEY derives, when the adversary
    also learns how many tries the sampler of each scalar ran. This removes the try-count part
    of the side-channel limit of `PQSB/FavillaKey.lean`; `PQSB/FavillaKeyCmp.lean` adds what
    the comparison of every try with `spread` shows. The machinery that both share (views of
    the tries, the sampler lemmas, the KDF steps) is in `Chain/FavKeySample.lean` and
    `PQSB/FavillaKeyView.lean`.

    The channel. The sampler of scalar `j` in `pqv_derive` (`g0/src/pqv.c` of favilla-key, commit
    09174b0, lines 228-237) draws the try `HMAC-SHA512(root, "scal" | index | level | j | ctr)`
    (`draw`, line 231) for `ctr = 0, 1, ...`, keeps its low `sbits` bits (lines 232-234) and
    stops at the first try below `spread` (`u_cmp`, line 235); after the try of counter `65` it
    fails with `PQV_E_INTERNAL` (line 236). The running time of `pqv_derive`, or its power,
    shows `ctr + 1` evaluations for each scalar: the accepted counter. The loop of the
    co-signature key (lines 247-251) has the same shape; the cell order draws each `"perm"`
    item once (line 224), so its number of evaluations is fixed. `pqv_derive` has no randomness
    besides the seed, so a repeated measurement shows the same counters (read from `pqv.c`, not
    checked in Lean).

    Model. That of `PQSB/FavillaKey.lean` (the KEY, the oracle, the three KDF steps, the cells,
    `keyTry`, `ckeyOk`), with one change: the adversary receives, besides the commitments and
    `keyLeak`, the accepted counter of every scalar (`ctrsOf`: for scalar `i`, the first `c ≤ C`
    whose try `keyTry` accepts; `none` when there is none, and then the KEY returns an error and
    the game is lost, whatever the adversary received). The vault that the KEY derives holds the
    counters among its other values (`viewOf`, `withView`), so `viewLeak` hands them over with
    those, and `favillaKeyTiming` is the KEY with that vault. The counters are exact and given
    for each scalar, which is more than the total time shows. The accepted counter of the
    co-signature key is a function of the values of its tries `w (ck c)`, which `keyLeak` already
    gives in full: nothing is added for it. Likewise for every other vault and level of the same
    words, whose items are among the other values.

    * `keyTry_factor`, from `viewSamples_factor`: for the masked sampler `keyTry k m` (the KEY
      has `k = keyBits Lw E` and `m = freeWidth Lw E = spread`), every vector `κ` of accepted
      counters and every vector `o` of offsets,
      `Pr[counters = κ ∧ offsets = o] = Pr[counters = κ] · m^-E`. Given the counters, whatever
      they are, the offsets are uniform on `[0, spread)^E`: they are independent of the counters.
      `E = 1` is one scalar. The law of the counters is not needed and not computed.
    * `favilla_key_timing_joint`: for `E ≤ 110`, free parts of at least `2^200` scalars, any
      cell order, any `C`, and every adversary that receives the commitments, `s >> 204` of every
      scalar, the values of the other items and the accepted counters, and makes at most `Q`
      queries, `Pr[win ∧ made] ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152`: the bound of
      `favilla_key_at_rest_joint`.
    * `favilla_key_timing_made_key`, `favilla_key_timing`: the KEY with the counters returns the
      vault with the probability of the KEY (`madeProb_view`), so for the KEY as built (79
      commitments, 66 tries) `Pr[made] ≥ 1 - 2^-82` and
      `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`: the bound of
      `favilla_key_at_rest`.

    Proof. The three KDF steps are those of `favilla_key_at_rest_joint` (`Derive.swap_le`,
    `Derive.hit_le`), for the vault with any view of the tries (`favilla_view_kdf_le`): the view
    is a function of the item values, so the swap to uniform item values costs
    `Q·(κ + 2^-256 + 2^-256)` as before. On uniform item values, `idealView_le` replaces the
    offsets by uniform offsets and the counters by counters of tries of the adversary's own
    (`favillaKeyTiming_ideal_le`): a permutation of the tries of each scalar that exchanges two
    accepted offsets and fixes the rejected tries keeps the counters (`keyTry_symmetricFix`,
    `firstCtr_perm`), so the probability of an offset vector with given counters does not depend
    on the vector (`viewSamples_const`). The game is then that of `favilla_key_at_rest_joint`
    against `countersSim adv`, which draws the counters itself and makes the queries of `adv`
    only, and `offGen_le` bounds it. The counters do not enter `Vault.made`, so `madeProb_view`
    is an equality.

    Not modelled. Only the number of tries leaks. The other side channels stay out: whatever in
    the duration of the comparison of each try with `spread` (`u_cmp` is `memcmp`, line 19; see
    `PQSB/FavillaKeyCmp.lean`), of the arithmetic of lines 238-241 (`u_mul_small`, `u_add`,
    `der_sig`, `hash160`) and of the division of the Fisher-Yates step (`u_div_small`,
    lines 223-227) depends on the values; cache behaviour; power and electromagnetic traces of
    the arithmetic and of the HMAC computations; `pqv_stage` (line 197); faults. The measurement
    is exact and without noise. The lock theorems of `PQSB/FavillaKeyLock.lean` are about the
    KEY without counters; `PQSB/FavillaKeyViewLock.lean` has them for `favillaKeyTiming`. The
    other limits of `PQSB/FavillaKey.lean` stand (quantum queries, spends of the vault, a PRF or
    standard-model argument, a union over the vaults of the same words, the 64-byte seed and
    root modelled as 32 bytes, that the code is this model, read by hand from `pqv.c`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## The factorization on the sampler of the KEY -/

/-- The factorization on the masked sampler `keyTry k m` (the KEY takes `k = keyBits Lw E` and
    `m = freeWidth Lw E = spread`: `keyBits_le`, `freeWidth_lt_keyBits`): for every vector `κ`
    of counters (every scalar accepts a try, at its counter) and every vector `o` of offsets,
    `Pr[counters = κ ∧ offsets = o] = Pr[counters = κ]·m^-E`. So, given the counters, whatever
    they are, the offsets are uniform on `[0, m)^E`: they are independent of the counters. -/
theorem keyTry_factor {E C k m : ℕ} (hk : k ≤ 256) (hm : m ≤ 2 ^ k)
    (κ : Fin E → Fin (C + 1)) (o : Fin E → Fin m) :
    Pr{let z ← draw (Fin E × Fin (C + 1)) Answer}[
        ctrsOf (keyTry k m) z = (fun i => some (κ i)) ∧ samples (keyTry k m) z = some o] =
      Pr{let z ← draw (Fin E × Fin (C + 1)) Answer}[
        ctrsOf (keyTry k m) z = fun i => some (κ i)] * ((m ^ E : ℕ) : ℝ≥0∞)⁻¹ := by
  refine (viewSamples_factor (keyTry k m) (keyTry_symmetricFix hk hm)
    (viewInv_ctrsOf (keyTry k m)) (fun θ => θ = fun i => some (κ i)) o).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  congr 1
  exact prEvent_congr _ _ _ fun z => ⟨And.left, fun h =>
    ⟨h, (isSome_samples (keyTry k m) z).mpr fun i => by simp [h]⟩⟩

/-! ## The KEY with the counters -/

section scheme
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The Favilla KEY (`favillaKey`) whose vault also holds the accepted counters. -/
noncomputable abbrev favillaKeyTiming (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :=
  favillaKeyView Lw cells ck mnemonic (ctrsOf (keyTry (keyBits Lw E) (freeWidth Lw E))) allowed
    adm ht

/-- The adversary that draws the counters itself, from tries of its own, in place of receiving
    them. -/
noncomputable def countersSim (Lw : ℕ)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × (Fin E → Option (Fin (C + 1)))))) (Sel E) Bytes t) :
    Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t :=
  fun p => draw (Fin E × Fin (C + 1)) Answer >>= fun z =>
    adv (p.1, (p.2.1, (p.2.2, ctrsOf (keyTry (keyBits Lw E) (freeWidth Lw E)) z)))

omit [DecidableEq Mn] in
/-- The KEY on uniform item values, with the counters, is at most the game with uniform other
    values and uniform offsets, against the adversary that draws the counters itself. -/
theorem favillaKeyTiming_ideal_le (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × (Fin E → Option (Fin (C + 1)))))) (Sel E) Bytes t) :
    idealViewAdv Lw cells ck (ctrsOf (keyTry (keyBits Lw E) (freeWidth Lw E))) allowed adm ht
        adv ≤
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) (ckeyOk ck)))
        keyLeak (countersSim Lw adv)}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] := by
  have hw : ∀ {W : Type}
      (kg : (FavPoint Mn I E C → Answer) → ProbComp (Vault E Bytes W)) H k a,
      wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
        allowed adm ht Vault.key kg) H k a ↔
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) H k.key a :=
    fun kg => wins_coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key kg (keySecrets Lw cells)
  unfold idealViewAdv
  simp only [experimentLeak, prEvent_norm, coreScheme_keygen, coreScheme_pk, hw, countersSim]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine (idealView_le (keyTry (keyBits Lw E) (freeWidth Lw E)) segwitLen (enc segwitTag)
    (dec segwitTag) (keySec Lw cells) (ckeyOk ck)
    (keyTry_symmetricFix (keyBits_le Lw E) (freeWidth_lt_keyBits Lw E).le)
    (viewInv_ctrsOf _) (fun κ _ => κ) _ (fun _ _ _ => rfl) H _ fun v hv => ?_).trans ?_
  · simp [Vault.made, hv]
  · simp only [offGen, bind_assoc, pure_bind]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun w _ =>
      CommitReveal.prEvent_bind_mono _ _ _ fun o _ =>
        CommitReveal.prEvent_bind_mono _ _ _ fun z _ => ?_
    exact prEvent_mono _ _ _ fun a h => ⟨h.1, h.2.2⟩

/-- The Favilla KEY on PQSB-segwit at rest, with the accepted counter of every scalar among what
    the adversary receives (joint form of `favilla_key_at_rest_joint`): the adversary wins and
    the KEY returns the vault with probability at most
    `Q·(κ + 2^-255) + (Q + 1)·2^-152`, the same bound. -/
theorem favilla_key_timing_joint (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × (Fin E → Option (Fin (C + 1)))))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyTiming Lw cells ck mnemonic allowed adm ht) viewLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have hQ' : ∀ p, ∀ a ∈ support (countersSim Lw adv p), a.Within Q := by
    intro p a ha
    simp only [countersSim, mem_support_bind_iff] at ha
    obtain ⟨z, _, ha⟩ := ha
    exact hQ _ a ha
  have h4 := (favillaKeyTiming_ideal_le Lw cells ck allowed adm ht adv).trans
    (offGen_le hE Lw hm cells (ckeyOk ck) allowed adm ht (countersSim Lw adv) Q hQ')
  refine (favilla_view_kdf_le Lw cells ck mnemonic κ hκ allowed adm ht _ adv Q hQ).trans ?_
  rw [add_comm]
  gcongr
  exact h4.trans (favilla_num hE Q)

omit [DecidableEq Mn] [DecidableEq I] in
/-- The KEY with the counters returns the vault with the probability of the KEY. -/
theorem madeProb_timing (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    madeProb (favillaKeyTiming Lw cells ck mnemonic allowed adm ht) =
      madeProb (favillaKey Lw cells ck mnemonic allowed adm ht) :=
  madeProb_view Lw cells ck mnemonic _ allowed adm ht

omit [DecidableEq Mn] [DecidableEq I] in
/-- An adversary that ignores the counters plays the game of `favilla_key_at_rest_joint` with
    the same advantage: the game with the counters extends it. -/
theorem advantageMade_timing_forget (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    advantageMade (favillaKeyTiming Lw cells ck mnemonic allowed adm ht) viewLeak
        (fun p => adv (p.1, (p.2.1, p.2.2.1))) =
      advantageMade (favillaKey Lw cells ck mnemonic allowed adm ht) keyLeak adv :=
  advantageMade_view_forget Lw cells ck mnemonic _ allowed adm ht adv

end scheme

/-! ## The KEY as built -/

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- With the counters in its vault, the KEY as built returns it with probability at least
    `1 - 2^-82`. -/
theorem favilla_key_timing_made_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - (2 ^ 82 : ℝ≥0∞)⁻¹ ≤
      madeProb (favillaKeyTiming (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) := by
  rw [madeProb_timing]
  exact favilla_key_made_key cells ck mnemonic allowed adm ht

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest, when the adversary also receives the accepted counter of every
    scalar, given that the KEY returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`, the bound of
    `favilla_key_at_rest`. -/
theorem favilla_key_timing (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 79 65) Answer ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) ×
      ((I → Answer) × (Fin 79 → Option (Fin (65 + 1)))))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKeyTiming (2 ^ 247 - 1) cells ck mnemonic allowed adm ht)
        viewLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 82 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key_timing_joint (by norm_num) _ hm_key cells ck mnemonic κ
          hκ allowed adm ht adv Q hQ) (favilla_key_timing_made_key cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key

end key

end Introspection.PQSB
