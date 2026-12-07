import Introspection.PQSB.FavillaKeyMsg
import Introspection.Malleable.Chain.DerivePrfMap
import Introspection.PQSB.FavillaKeyLazy
import Introspection.Malleable.Chain.DerivePrfStd
import Introspection.PQSB.FavillaKeyPrfMade

/-! The Favilla KEY of the mixed model (`favillaKeyPrfRo`) with the item values of HMAC-SHA512
    keyed by the root, as `draw` in `g0/src/pqv.c` of favilla-key computes them, and the bounds
    with the PRF advantage of HMAC-SHA512 itself.

    Model. HMAC-SHA512 is any keyed function `hmac : K → Bytes → Hmac64` from byte strings of at
    most 520 bytes to 64-byte outputs, keyed by the root: `K = Answer` here (32 bytes, as in
    `PQSB/FavillaKey.lean`; 64 in the code, which `PQSB/FavillaKey64Hmac.lean` models). The try
    of an item (`draw`, lines 185 to 195) is the first 32 bytes (line 193) of `hmac root msg`
    (line 192), where `msg` is the 17-byte string `tag | index | level | item | ctr`
    (`pqvBytes` of a `PqvMsg`, `PQSB/FavillaKeyMsg.lean`). The scalar items of the vault are the
    messages `scalMsg`; the other items `I` are given by their messages `msgI` (the `"perm"` and
    `"ckey"` items of lines 224 and 248, and the items of the other vaults), which must be
    distinct and differ from the scalar messages of the vault (`itemMsg_injective`). The 17-byte
    encoding is injective (`pqvBytes_injective`), so the item values are
    `outFn hmac enc hmacSplit` for an injective `enc` (`hmacItem`), and
    `Derive.prfAdvantage_map` turns any distinguisher `D` of the item values into the
    distinguisher `hmacDist D` of `hmac` with the same coins, the same number of queries and the
    same advantage (`prfAdvantage_hmacItem`).

    PRF adversaries. `hmacAdvA` (`D_A`) and `hmacAdvMade` (`D_made`) are VCVio PRF adversaries
    of HMAC-SHA512 (`toPrfAdv`, `Chain/DerivePrfStd.lean`) made from the lazy distinguishers
    `keyPrfDistLazy`, `keyMadeDistLazy` (`PQSB/FavillaKeyLazy.lean`, same advantage as the table
    versions) through `hmacDist`. Their cost, in Lean terms:
    * queries to HMAC-SHA512: at most `|I| + E·(C + 1)` on every path (`hmacAdvA_isQueryBoundP`,
      `hmacAdvMade_isQueryBoundP`), one per item;
    * the hash oracle (SHA256, RIPEMD160) is simulated with VCVio's lazy random oracle inside
      the adversary's own coins: at most `2E + Q + 4t + 2t²` simulated hash queries for `D_A`
      (`keyPrfComp_isQueryBoundP`, the cache ends with at most that many entries,
      `keyPrfComp_enncard_le`) and `2E` for `D_made` (`keyMadeComp_isQueryBoundP`);
    * the forger `adv` runs once (`lazyComp_eq`).
    Not counted: local computation (the sampler, the cells, the openings, the comparisons of the
    win check, the cache), the coins and the time of `adv`. Running time is not a Lean notion;
    what Lean states is these counts, and the local steps are those of the KEY and of the
    verifier.

    * `favilla_key_at_rest_hmac`: `Pr[win ∧ made] ≤ Q·(κ + 2^-256) + Adv_PRF^HMAC(D_A) +
      (Q + 1)·2^-152` for `E ≤ 110`.
    * `favilla_key_made_hmac_key`, `favilla_key_at_rest_hmac_key`: the KEY as built (79
      commitments, 66 tries), `Pr[made] ≥ 1 - (2^-82 + Adv_PRF^HMAC(D_made))` and
      `Pr[win | made] ≤ (Q·(κ + 2^-256) + Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152) /
      (1 - (2^-82 + Adv_PRF^HMAC(D_made)))`.

    `Adv_PRF^HMAC(D)` is VCVio's PRF advantage `PRFScheme.prfAdvantage (hmacPrf hmac) D`
    (`VCVio.CryptoFoundations.PRF`): a uniform 32-byte key against a lazily sampled random
    function of the byte strings of at most 520 bytes. For this finite domain it is the
    advantage in the game of `Chain/DerivePrf.lean` (`Derive.prfAdvantage_eq_std`).

    Departures. The root, the key of HMAC-SHA512, has 32 bytes in the model (an answer of the
    random oracle at the root point, as in `PQSB/FavillaKey.lean`) and 64 in the code (line
    205), so `hmacPrf` is HMAC-SHA512 restricted to 32-byte keys; `PQSB/FavillaKey64Hmac.lean`
    has the 64-byte root and key. The code writes the index, the item and the counter as
    `uint32_t`, so `E` and `C + 1` are at most `2^32`. That `pqvBytes` of the items' messages
    (with `keyMsgI` for the KEY's other items) are the messages that the code hashes is checked
    on test vaults, not proved (`scripts/pqv_conformance.py`). That HMAC-SHA512 is a PRF is the
    assumption; the theorems hold for every `hmac`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## HMAC-SHA512 on the messages of `draw` -/

section items
variable {I K : Type} {E C : ℕ}

/-- The item values of HMAC-SHA512 keyed by the root `r : K`: the first 32 bytes of
    `hmac r (pqvBytes (itemMsg j))`. -/
def hmacItem (hmac : K → Bytes → Hmac64) (index : Fin (2 ^ 32)) (level : Byte)
    (msgI : I → PqvMsg) : K → Item I E C → Answer :=
  outFn hmac (fun j => pqvBytes (itemMsg index level msgI j)) hmacSplit

/-- The distinguisher of `hmac` made from a distinguisher `D` of the item values: each query
    `j` is asked at `pqvBytes (itemMsg j)`, and the answer read through its first 32 bytes. -/
noncomputable def hmacDist (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg)
    (D : ProbComp (OTree (Item I E C) Answer (ProbComp Prop))) :
    ProbComp (OTree Bytes Hmac64 (ProbComp Prop)) :=
  mapDist (fun j => pqvBytes (itemMsg index level msgI j)) (fun h => (hmacSplit h).1) D

theorem hmacDist_within (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg)
    (D : ProbComp (OTree (Item I E C) Answer (ProbComp Prop))) {q : ℕ}
    (h : ∀ T ∈ support D, T.Within q) :
    ∀ T ∈ support (hmacDist index level msgI D), T.Within q :=
  mapDist_within _ _ D h

/-- HMAC-SHA512 as a VCVio PRF (`PRFScheme`): a uniform key `K` (32 bytes, `Answer`, for the
    root of `PQSB/FavillaKey.lean`; 64 bytes, `Hmac64`, in `PQSB/FavillaKey64Hmac.lean`), the
    keyed function `hmac`. -/
noncomputable def hmacPrf [SampleableType K] (hmac : K → Bytes → Hmac64) :
    PRFScheme K Bytes Hmac64 :=
  ⟨$ᵗ K, hmac⟩

variable [Fintype I]

/-- The item values of HMAC-SHA512 have the PRF advantage of HMAC-SHA512 against `hmacDist`, in
    the PRF game of `Chain/DerivePrf.lean` and in VCVio's (`PRFScheme.prfAdvantage`, through
    `toPrfAdv`). -/
theorem prfAdvantage_hmacItem [SampleableType K] (hmac : K → Bytes → Hmac64)
    {index : Fin (2 ^ 32)}
    {level : Byte} {msgI : I → PqvMsg} (hE : E ≤ 2 ^ 32) (hC : C + 1 ≤ 2 ^ 32)
    (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin E) (c : Fin (C + 1)), msgI i ≠ scalMsg index level j c)
    (D : ProbComp (OTree (Item I E C) Answer (ProbComp Prop))) :
    prfAdvantage (hmacItem hmac index level msgI) D =
      PRFScheme.prfAdvantage (hmacPrf hmac) (toPrfAdv (hmacDist index level msgI D)) :=
  (prfAdvantage_map hmac (pqvBytes_injective.comp (itemMsg_injective hE hC hI hsep)) hmacSplit
    D).trans (prfAdvantage_eq_std hmac _)

end items

/-! ## The bounds with the PRF advantage of HMAC-SHA512 -/

variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The PRF adversary `D_A` of HMAC-SHA512 made from the forger `adv`: the lazy distinguisher
    `keyPrfDistLazy` of the item values, its queries asked at their 17-byte messages
    (`hmacDist`), as a VCVio PRF adversary (`toPrfAdv`). -/
noncomputable def hmacAdvA (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool) (adm : (Fin t → Sel E) → Bool)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    OracleComp (PRFScheme.PRFOracleSpec Bytes Hmac64) Bool :=
  toPrfAdv (hmacDist index level msgI (keyPrfDistLazy Lw cells ck allowed adm adv))

/-- The PRF adversary `D_made` of HMAC-SHA512 for the event that the KEY returns no vault:
    `keyMadeDistLazy` through `hmacDist` and `toPrfAdv`. The oracle points are named by `Mn`. -/
noncomputable def hmacAdvMade (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg)
    (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) : OracleComp (PRFScheme.PRFOracleSpec Bytes Hmac64) Bool :=
  toPrfAdv (hmacDist index level msgI (keyMadeDistLazy (Mn := Mn) Lw cells ck))

omit [Fintype Mn] in
/-- `D_A` makes at most `|I| + E·(C + 1)` queries to HMAC-SHA512 on every path. -/
theorem hmacAdvA_isQueryBoundP (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg)
    (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t) :
    IsQueryBoundP (hmacAdvA index level msgI Lw cells ck allowed adm adv)
      (fun i => i.isRight = true) (Fintype.card I + E * (C + 1)) :=
  toPrfAdv_isQueryBoundP (hmacDist_within index level msgI _
    (keyPrfDistLazy_within Lw cells ck allowed adm adv))

omit [Fintype Mn] in
/-- `D_made` makes at most `|I| + E·(C + 1)` queries to HMAC-SHA512 on every path. -/
theorem hmacAdvMade_isQueryBoundP (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg)
    (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) :
    IsQueryBoundP (hmacAdvMade (Mn := Mn) index level msgI Lw cells ck)
      (fun i => i.isRight = true) (Fintype.card I + E * (C + 1)) :=
  toPrfAdv_isQueryBoundP (hmacDist_within index level msgI _
    (keyMadeDistLazy_within (Mn := Mn) Lw cells ck))

/-- The Favilla KEY on PQSB-segwit at rest, with PBKDF2 and `HMAC-SHA512(label, ·)` random
    oracles and the item values of HMAC-SHA512 keyed by the root, joint form:
    `Pr[win ∧ made] ≤ Q·(κ + 2^-256) + Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152`, with the PRF
    adversary `D_A = hmacAdvA ..` (`|I| + E·(C + 1)` queries to HMAC-SHA512,
    `hmacAdvA_isQueryBoundP`; one run of `adv` and at most `2E + Q + 4t + 2t²` lazily simulated
    hash queries, `keyPrfComp_isQueryBoundP`). For `E ≤ 110` and the hypotheses of
    `favilla_key_at_rest_prf_ro`, and messages `msgI` of the other items that are distinct and
    differ from the scalar messages of the vault. -/
theorem favilla_key_at_rest_hmac (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Answer → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hC : C + 1 ≤ 2 ^ 32)
    (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin E) (c : Fin (C + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyPrfRo Lw cells ck mnemonic (hmacItem hmac index level msgI) allowed
        adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 256)⁻¹) +
        PRFScheme.prfAdvantage (hmacPrf hmac) (hmacAdvA index level msgI Lw cells ck allowed adm
          adv) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  rw [hmacAdvA, ← prfAdvantage_hmacItem hmac (hE.trans (by norm_num)) hC hI hsep,
    prfAdvantage_keyPrfDistLazy Lw cells ck allowed adm adv _ ht]
  exact favilla_key_at_rest_prf_ro hE Lw hm cells ck mnemonic κ hκ _ allowed adm ht adv Q hQ

/-- The KEY as built (79 commitments, 66 tries) with the item values of HMAC-SHA512 returns the
    vault with probability at least `1 - (2^-82 + Adv_PRF^HMAC(D_made))`, with the PRF
    adversary `D_made = hmacAdvMade ..` (`|I| + 79·66` queries to HMAC-SHA512,
    `hmacAdvMade_isQueryBoundP`; at most `2·79` lazily simulated hash queries,
    `keyMadeComp_isQueryBoundP`). -/
theorem favilla_key_made_hmac_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (hmac : Answer → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 79) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
        (hmacAdvMade (Mn := Mn) index level msgI (2 ^ 247 - 1) cells ck)) ≤
      madeProb (favillaKeyPrfRo (2 ^ 247 - 1) cells ck mnemonic (hmacItem hmac index level msgI)
        allowed adm ht) := by
  rw [hmacAdvMade, ← prfAdvantage_hmacItem hmac (by norm_num) (by norm_num) hI hsep,
    prfAdvantage_keyMadeDistLazy]
  exact favilla_key_made_prf_ro_key cells ck mnemonic _ allowed adm ht

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries) with the item values of
    HMAC-SHA512, at rest, given that it returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-256) + Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152) /
    (1 - (2^-82 + Adv_PRF^HMAC(D_made)))`. -/
theorem favilla_key_at_rest_hmac_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Answer → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 79) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 79 65) Answer
      ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKeyPrfRo (2 ^ 247 - 1) cells ck mnemonic
        (hmacItem hmac index level msgI) allowed adm ht) keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 256)⁻¹) +
          PRFScheme.prfAdvantage (hmacPrf hmac)
            (hmacAdvA index level msgI (2 ^ 247 - 1) cells ck allowed adm adv) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
          (hmacAdvMade (Mn := Mn) index level msgI (2 ^ 247 - 1) cells ck))) := by
  rw [hmacAdvA, hmacAdvMade, ← prfAdvantage_hmacItem hmac (by norm_num) (by norm_num) hI hsep,
    ← prfAdvantage_hmacItem hmac (by norm_num) (by norm_num) hI hsep,
    prfAdvantage_keyPrfDistLazy _ cells ck allowed adm adv _ ht, prfAdvantage_keyMadeDistLazy]
  exact favilla_key_at_rest_prf_ro_key cells ck mnemonic κ hκ _ allowed adm ht adv Q hQ

end Introspection.PQSB
