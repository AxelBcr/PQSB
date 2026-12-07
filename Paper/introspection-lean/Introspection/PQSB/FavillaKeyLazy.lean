import Introspection.Malleable.Chain.DerivePrfLazy
import Introspection.PQSB.FavillaKeyPrf

/-! The lazy distinguishers of the PRF route of the Favilla KEY (issue #7).

    `keyPrfDist` and `keyMadeDist` (`PQSB/FavillaKeyPrf.lean`) draw the whole hash table in their
    verdict. `keyPrfDistLazy` and `keyMadeDistLazy` sample the hash oracle lazily instead: the
    instance of `Chain/DerivePrfLazy.lean` for the KEY on PQSB-segwit.

    * `keySecOf`, `keyBuild`: the secrets of the vault of the item values `v` do not depend on
      the oracle, only its commitments do. `vaultOf v H` is `keyBuild v p` for the commitments
      `p` of the secrets `keySecOf v` under `H` (`vaultOf_eq_keyBuild`), and the chain key of
      `keyBuild v p` is `(keySecOf v, p)` (`keyBuild_key`).
    * `prfAdvantage_keyPrfDistLazy`, `prfAdvantage_keyMadeDistLazy`: for every `F`, the PRF
      advantage of the lazy distinguisher is that of `keyPrfDist`, of `keyMadeDist`.
    * `favilla_key_at_rest_prf_lazy`, `favilla_key_at_rest_prf_ro_lazy`: the bounds of
      `favilla_key_at_rest_prf` and `favilla_key_at_rest_prf_ro` with the PRF advantage of
      `keyPrfDistLazy`.

    Cost, for PQSB-segwit (`segwitLen e = 2`). What is counted is queries; what is not (every
    local computation, here the sampler of the items, the cells, the openings, the comparisons,
    the coins and the time of the adversary, the evaluation of `F`) is listed in
    `Chain/DerivePrfLazy.lean`.
    * `keyPrfDistLazy_within`, `keyMadeDistLazy_within`: `|I| + E·(C + 1)` queries to `F`, one
      per item.
    * `keyPrfComp_isQueryBoundP`: when the adversary makes at most `Q` hash queries, every path
      of `keyPrfComp` makes at most `2E + Q + 4t + 2t²` queries to the hash oracle: `2E` for the
      commitments, `Q` for the adversary, `4t + 2t²` for the signatures of its at most `t`
      requests and the verification. The adversary runs once (`lazyComp_eq`).
      `keyPrfComp_enncard_le`: the lazily sampled oracle ends with at most that many entries.
    * `keyMadeComp_isQueryBoundP`, `keyMadeComp_enncard_le`: `2E`, the commitments, for the
      lazy `D_made`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## The vault of the item values as a function of the commitments -/

section vault
variable {Mn I : Type} {E C : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
  (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)

/-- The offsets that the sampler reads off the values of the scalar items (the tries of entry
    `i` are the values of its scalar items): the default offsets when some entry accepts no
    try, the KEY then returns an error. -/
def keyOffsets (v : Item I E C → Answer) : Fin E → Fin (freeWidth Lw E) :=
  (samples (keyTry (keyBits Lw E) (freeWidth Lw E)) (scalOf v)).getD default

/-- The secrets of the vault of the item values `v`: they do not depend on the oracle. -/
def keySecOf (v : Item I E C → Answer) : Fin E → Bytes :=
  fun i => keySec Lw cells (otherOf v) i (keyOffsets Lw v i)

/-- The vault of the item values `v` and the commitments `p`: the key is the secrets
    `keySecOf v` and `p`. `vaultOf` is this with the commitments `pkOf` of the secrets
    (`vaultOf_eq_keyBuild`). -/
def keyBuild (v : Item I E C → Answer) (p : Fin E → Bytes) : Vault E Bytes (I → Answer) where
  key := (keySecOf Lw cells v, p)
  other := otherOf v
  ok := (samples (keyTry (keyBits Lw E) (freeWidth Lw E)) (scalOf v)).isSome = true ∧
    ckeyOk ck (otherOf v)

/-- The chain key of `keyBuild v p` is the secrets `keySecOf v` and the commitments `p`. -/
theorem keyBuild_key (v : Item I E C → Answer) (p : Fin E → Bytes) :
    (keyBuild Lw cells ck v p).key = (keySecOf Lw cells v, p) := rfl

/-- The vault of the item values `v` under the oracle `H` is `keyBuild` with the commitments of
    its secrets under `H`. -/
theorem vaultOf_eq_keyBuild (v : Item I E C → Answer) (H : FavPoint Mn I E C → Answer) :
    vaultOf segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
        (keySec Lw cells) (ckeyOk ck) v H =
      keyBuild Lw cells ck v (pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag) H
        (keySecOf Lw cells v)) := by
  unfold vaultOf
  rcases h : samples (keyTry (keyBits Lw E) (freeWidth Lw E)) (scalOf v) with _ | o
  · have hs : keySecOf Lw cells v = fun i => keySec Lw cells (otherOf v) i 0 := by
      funext i
      simp [keySecOf, keyOffsets, h]
    simp [offVault, keyBuild, hs, h]
  · have hs : keySecOf Lw cells v = fun i => keySec Lw cells (otherOf v) i (o i) := by
      funext i
      simp [keySecOf, keyOffsets, h]
    simp [offVault, keyBuild, hs, h]

end vault

/-! ## The oracle computations of the lazy distinguishers and their cost -/

section comp
variable {Mn I : Type} {E C t : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
  (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool) (adm : (Fin t → Sel E) → Bool)
  (adv : Adversary (FavPoint Mn I E C) Answer
    ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)

/-- What the lazy `D_A` of the adversary against the KEY does with the item values `f`, as a
    computation with access to the hash oracle `FavPoint Mn I E C →ₒ Answer`: the commitments
    (`2` queries per entry), one run of the adversary on the commitments and `keyLeak`, the win
    check, and the acceptance when the adversary wins and the KEY returns the vault. -/
noncomputable def keyPrfComp (f : Item I E C → Answer) :
    OracleComp (unifSpec + (FavPoint Mn I E C →ₒ Answer)) Prop :=
  lazyComp segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed adm (keySecOf Lw cells)
    (keyBuild Lw cells ck) keyLeak adv Vault.made f

/-- The hash queries of the lazy `D_A`: when the adversary makes at most `Q` queries, every path
    of `keyPrfComp` that the adversary can produce makes at most `2E + Q + 4t + 2t²` queries to
    the hash oracle: `2E` for the commitments (`segwitLen e = 2`), `Q` for the adversary, and
    `4t + 2t²` for the signatures of at most `t` requests and the verification
    (`winTree_within` with `L = 2`). The adversary is run once. -/
theorem keyPrfComp_isQueryBoundP (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (f : Item I E C → Answer) :
    IsQueryBoundP (keyPrfComp Lw cells ck allowed adm adv f) (fun i => i.isRight = true)
      (2 * E + Q + 4 * t + 2 * (t * t)) :=
  (lazyComp_isQueryBoundP segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed adm
    segwit_hL (keySecOf Lw cells) (keyBuild Lw cells ck) keyLeak adv Vault.made hQ f).mono
    (le_of_eq (by ring))

/-- The commitments and the event that the KEY returns no vault, as a computation with access
    to the hash oracle, for the item values `f`: what the lazy `D_made` does with them. -/
def keyMadeComp (f : Item I E C → Answer) :
    OracleComp (unifSpec + (FavPoint Mn I E C →ₒ Answer)) Prop :=
  lazyKeyComp segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecOf Lw cells)
    (keyBuild Lw cells ck) (fun v => ¬ v.made) f

/-- The hash queries of the lazy `D_made`: `2E`, the commitments. -/
theorem keyMadeComp_isQueryBoundP (f : Item I E C → Answer) :
    IsQueryBoundP (keyMadeComp (Mn := Mn) Lw cells ck f) (fun i => i.isRight = true)
      (2 * E) :=
  (lazyKeyComp_isQueryBoundP segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (D := FavPoint Mn I E C) (L := 2) (fun e => segwit_hL e) (keySecOf Lw cells)
    (keyBuild Lw cells ck) (fun v => ¬ v.made) f).mono (le_of_eq (Nat.mul_comm _ _))

end comp

/-! ## The lazy distinguishers -/

section dist
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}
  (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
  (ck : Fin (C + 1) → I) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool)
  (adv : Adversary (FavPoint Mn I E C) Answer
    ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)

omit [Fintype Mn] [Fintype I] in
/-- In every run of the lazy simulation of `keyPrfComp`, the lazily sampled oracle ends with at
    most `2E + Q + 4t + 2t²` entries: at most that many hash values are sampled. -/
theorem keyPrfComp_enncard_le (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (f : Item I E C → Answer) {z : Prop × (FavPoint Mn I E C →ₒ Answer).QueryCache}
    (hz : z ∈ support ((simulateQ (FavPoint Mn I E C →ₒ Answer).romImpl
      (keyPrfComp Lw cells ck allowed adm adv f)).run ∅)) :
    QueryCache.enncard z.2 ≤ ((2 * E + Q + 4 * t + 2 * (t * t) : ℕ) : ℝ≥0∞) :=
  enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle
    (keyPrfComp_isQueryBoundP Lw cells ck allowed adm adv Q hQ f) hz

omit [Fintype Mn] [Fintype I] in
/-- The same for `keyMadeComp`: the lazily sampled oracle ends with at most `2E` entries. -/
theorem keyMadeComp_enncard_le (f : Item I E C → Answer)
    {z : Prop × (FavPoint Mn I E C →ₒ Answer).QueryCache}
    (hz : z ∈ support ((simulateQ (FavPoint Mn I E C →ₒ Answer).romImpl
      (keyMadeComp (Mn := Mn) Lw cells ck f)).run ∅)) :
    QueryCache.enncard z.2 ≤ ((2 * E : ℕ) : ℝ≥0∞) :=
  enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle
    (keyMadeComp_isQueryBoundP Lw cells ck f) hz

/-- The lazy distinguisher `D_A` of the adversary against the KEY: it queries every item, then
    runs `keyPrfComp` with the hash oracle sampled lazily. It has the PRF advantage of
    `keyPrfDist` (`prfAdvantage_keyPrfDistLazy`). -/
noncomputable def keyPrfDistLazy : ProbComp (OTree (Item I E C) Answer (ProbComp Prop)) :=
  prfDistLazy segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed adm (keySecOf Lw cells)
    (keyBuild Lw cells ck) keyLeak adv Vault.made

omit [Fintype Mn] in
/-- `keyPrfDistLazy` queries every item, then runs the lazy simulation of `keyPrfComp`. -/
theorem keyPrfDistLazy_eq :
    keyPrfDistLazy Lw cells ck allowed adm adv = pure (queryAll fun f =>
      (simulateQ (FavPoint Mn I E C →ₒ Answer).romImpl
        (keyPrfComp Lw cells ck allowed adm adv f)).run' ∅) := rfl

omit [Fintype Mn] in
/-- The lazy `D_A` makes `|I| + E·(C + 1)` queries: one per item. -/
theorem keyPrfDistLazy_within :
    ∀ T ∈ support (keyPrfDistLazy Lw cells ck allowed adm adv),
      T.Within (Fintype.card I + E * (C + 1)) := by
  have h := prfDistLazy_within segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed adm
    (keySecOf Lw cells) (keyBuild Lw cells ck) keyLeak adv Vault.made
  simpa [keyPrfDistLazy, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h

/-- The lazy `D_A` has the PRF advantage of `D_A` (`keyPrfDist`), for every `F`. -/
theorem prfAdvantage_keyPrfDistLazy {S : Type} [SampleableType S]
    (F : S → Item I E C → Answer) (ht : 0 < t) :
    prfAdvantage F (keyPrfDistLazy Lw cells ck allowed adm adv) =
      prfAdvantage F (keyPrfDist Lw cells ck allowed adm ht adv) :=
  prfAdvantage_prfDistLazy segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed adm F
    (keySecrets Lw cells) ht (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck)) Vault.key
    (keySecOf Lw cells) (keyBuild Lw cells ck) (vaultOf_eq_keyBuild Lw cells ck)
    (keyBuild_key Lw cells ck) keyLeak adv Vault.made

/-- The lazy distinguisher `D_made` of the event that the KEY returns no vault: it queries
    every item, then runs `keyMadeComp` with the hash oracle sampled lazily. It has the PRF
    advantage of `keyMadeDist` (`prfAdvantage_keyMadeDistLazy`). -/
noncomputable def keyMadeDistLazy : ProbComp (OTree (Item I E C) Answer (ProbComp Prop)) :=
  keyDistLazy (D := FavPoint Mn I E C) segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (keySecOf Lw cells) (keyBuild Lw cells ck) fun v => ¬ v.made

omit [Fintype Mn] in
/-- `keyMadeDistLazy` queries every item, then runs the lazy simulation of `keyMadeComp`. -/
theorem keyMadeDistLazy_eq :
    keyMadeDistLazy (Mn := Mn) Lw cells ck = pure (queryAll fun f =>
      (simulateQ (FavPoint Mn I E C →ₒ Answer).romImpl
        (keyMadeComp (Mn := Mn) Lw cells ck f)).run' ∅) := rfl

omit [Fintype Mn] in
/-- The lazy `D_made` makes `|I| + E·(C + 1)` queries: one per item. -/
theorem keyMadeDistLazy_within :
    ∀ T ∈ support (keyMadeDistLazy (Mn := Mn) Lw cells ck),
      T.Within (Fintype.card I + E * (C + 1)) := by
  have h := keyDistLazy_within (D := FavPoint Mn I E C) segwitLen (chainPt (enc segwitTag))
    (dec segwitTag) (keySecOf Lw cells) (keyBuild Lw cells ck) fun v => ¬ v.made
  simpa [keyMadeDistLazy, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h

/-- The lazy `D_made` has the PRF advantage of `D_made` (`keyMadeDist`), for every `F`. -/
theorem prfAdvantage_keyMadeDistLazy {S : Type} [SampleableType S]
    (F : S → Item I E C → Answer) :
    prfAdvantage F (keyMadeDistLazy (Mn := Mn) Lw cells ck) =
      prfAdvantage F (keyMadeDist (Mn := Mn) Lw cells ck) :=
  prfAdvantage_keyDistLazy (D := FavPoint Mn I E C) segwitLen (chainPt (enc segwitTag))
    (dec segwitTag) F (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck))
    (keySecOf Lw cells) (keyBuild Lw cells ck) (vaultOf_eq_keyBuild Lw cells ck)
    fun v => ¬ v.made

end dist

/-! ## The main theorems with the lazy distinguisher -/

section main
variable {Mn I S : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- `favilla_key_at_rest_prf` with the PRF advantage of the lazy distinguisher
    `keyPrfDistLazy`, which makes `|I| + E·(C + 1)` queries to `F` and samples the hash oracle
    lazily (`keyPrfDistLazy_within`, `keyPrfComp_isQueryBoundP`), in place of `keyPrfDist`:
    the adversary wins and the KEY returns the vault with probability at most
    `(Q + 1)·2^-152 + Adv_PRF(D_A) + δ_root`. -/
theorem favilla_key_at_rest_prf_lazy (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
        prfAdvantage F (keyPrfDistLazy Lw cells ck allowed adm adv) + rootDist root := by
  rw [prfAdvantage_keyPrfDistLazy Lw cells ck allowed adm adv F ht]
  exact favilla_key_at_rest_prf hE Lw hm cells ck root F allowed adm ht adv Q hQ

/-- `favilla_key_at_rest_prf_ro` with the PRF advantage of the lazy distinguisher
    `keyPrfDistLazy` in place of `keyPrfDist`: the adversary wins and the KEY returns the vault
    with probability at most `Q·(κ + 2^-256) + Adv_PRF(D_A) + (Q + 1)·2^-152`. -/
theorem favilla_key_at_rest_prf_ro_lazy (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
        prfAdvantage F (keyPrfDistLazy Lw cells ck allowed adm adv) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  rw [prfAdvantage_keyPrfDistLazy Lw cells ck allowed adm adv F ht]
  exact favilla_key_at_rest_prf_ro hE Lw hm cells ck mnemonic κ hκ F allowed adm ht adv Q hQ

end main

end Introspection.PQSB
