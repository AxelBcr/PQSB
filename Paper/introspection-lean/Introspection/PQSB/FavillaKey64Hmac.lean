import Introspection.PQSB.FavillaKey64Prf
import Introspection.PQSB.FavillaKeyHmac

/-! The Favilla KEY with the seed and the root of 64 bytes of its code, of the mixed model
    (`favillaKey64PrfRo`, `PQSB/FavillaKey64Prf.lean`: PBKDF2 and `HMAC-SHA512(label, ·)` random
    oracles), with the item values of HMAC-SHA512 keyed by the whole 64-byte root, as `draw` in
    `g0/src/pqv.c` of favilla-key computes them, and the bounds with the PRF advantage of
    HMAC-SHA512 with 64-byte keys.

    Model. HMAC-SHA512 with 64-byte keys is any keyed function `hmac : Hmac64 → Bytes → Hmac64`.
    The 64-byte root `r` of the model is the pair of its first and its last 32 bytes, and the key
    is its 64 bytes `hmacSplit.symm r` (`root[64]` at `pqv.c:184`, the key of `hmac_sha512` at
    line 192). The try of item `j` is the first 32 bytes of `hmac (hmacSplit.symm r) msg` for the
    17-byte message `msg = pqvBytes (itemMsg index level msgI j)` of `PQSB/FavillaKeyMsg.lean`
    (`hmacItem64`). `prfAdvantage_hmacItem64`: these item values have the PRF advantage of
    `hmac` against `hmacDist D` for every distinguisher `D` of the item values (the encoding is
    injective, `Derive.prfAdvantage_map`; a uniform pair of halves is a uniform 64-byte key,
    `Derive.prfAdvantage_key_equiv`).

    `Adv_PRF^HMAC(D)` is VCVio's `PRFScheme.prfAdvantage (hmacPrf hmac) D`: a uniform 64-byte
    key against a lazily sampled random function of the byte strings of at most 520 bytes. The
    PRF adversaries are those of `PQSB/FavillaKeyHmac.lean`, on the points of this oracle:
    `D_A = hmacAdvA ..` and `D_made = hmacAdvMade ..`, at most `|I| + E·(C + 1)` queries to
    HMAC-SHA512 (`hmacAdvA_isQueryBoundP`, `hmacAdvMade_isQueryBoundP`), one run of the forger,
    and at most `2E + 2Q + 4t + 2t²` (for an adversary of the model making at most `2·Q`
    queries, `keyPrfComp_isQueryBoundP`) and `2E` (`keyMadeComp_isQueryBoundP`) hash queries
    simulated with VCVio's lazy random oracle. Local computation is not counted.

    * `favilla_key64_at_rest_hmac`, `favilla_key64_code_at_rest_hmac`: for `E ≤ 110`,
      `Pr[win ∧ made] ≤ Q·(κ + 2^-512) + Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152`, for adversaries of
      the model (at most `Q` values read, `2·Q` queries) and of the code (at most `Q` queries,
      one query returns both halves of a 64-byte value; `D_A` runs its trees of the model).
    * `favilla_key64_made_hmac_key`: the KEY as built (79 commitments, 66 tries),
      `Pr[made] ≥ 1 - (2^-82 + Adv_PRF^HMAC(D_made))`.
    * `favilla_key64_at_rest_hmac_key`, `favilla_key64_code_at_rest_hmac_key`: the KEY as built,
      `Pr[win | made] ≤ (Q·(κ + 2^-512) + Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152) /
      (1 - (2^-82 + Adv_PRF^HMAC(D_made)))`.

    Departures from `pqv.c`: those of `PQSB/FavillaKey64Prf.lean` (PBKDF2 as one oracle call,
    PBKDF2 and the root's HMAC random oracles); the messages `msgI` of the other items are a
    parameter, required distinct and different from the scalar messages (for the KEY's own
    items, `keyMsgI` of `PQSB/FavillaKeyMsg.lean`, lines 224 and 248, satisfies this:
    `keyMsgI_injective`, `keyMsgI_ne_scalMsg`); `index` and the counters are 32-bit (`E` and
    `C + 1` at most `2^32`). That these messages are those the code hashes, keyed by the whole
    64-byte root, is checked on test vaults, not proved: `scripts/pqv_conformance.py` compares
    every call of `hmac_sha512` in `pqv_derive` with `pqvBytes` of the item messages, byte for
    byte. That HMAC-SHA512 with 64-byte keys is a PRF is the assumption; the theorems hold for
    every `hmac`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

section items
variable {I : Type} {E C : ℕ}

/-- The item values of HMAC-SHA512 keyed by the 64-byte root `r`: the first 32 bytes of
    `hmac (hmacSplit.symm r) (pqvBytes (itemMsg j))`, where `hmacSplit.symm r` is the 64 bytes
    of the root, `r.1` then `r.2`. -/
def hmacItem64 (hmac : Hmac64 → Bytes → Hmac64) (index : Fin (2 ^ 32)) (level : Byte)
    (msgI : I → PqvMsg) : Answer × Answer → Item I E C → Answer :=
  fun r => hmacItem hmac index level msgI (hmacSplit.symm r)

variable [Fintype I]

/-- The item values of HMAC-SHA512 keyed by the 64-byte root have the PRF advantage of
    HMAC-SHA512 with 64-byte keys against `hmacDist`. -/
theorem prfAdvantage_hmacItem64 (hmac : Hmac64 → Bytes → Hmac64) {index : Fin (2 ^ 32)}
    {level : Byte} {msgI : I → PqvMsg} (hE : E ≤ 2 ^ 32) (hC : C + 1 ≤ 2 ^ 32)
    (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin E) (c : Fin (C + 1)), msgI i ≠ scalMsg index level j c)
    (D : ProbComp (OTree (Item I E C) Answer (ProbComp Prop))) :
    prfAdvantage (hmacItem64 hmac index level msgI) D =
      PRFScheme.prfAdvantage (hmacPrf hmac) (toPrfAdv (hmacDist index level msgI D)) :=
  (prfAdvantage_key_equiv (hmacItem hmac index level msgI) hmacSplit.symm D).trans
    (prfAdvantage_hmacItem hmac hE hC hI hsep D)

end items

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The Favilla KEY with the seed and the root of 64 bytes on PQSB-segwit at rest, with PBKDF2
    and `HMAC-SHA512(label, ·)` random oracles and the item values of HMAC-SHA512 keyed by the
    64-byte root, joint form: `Pr[win ∧ made] ≤ Q·(κ + 2^-512) + Adv_PRF^HMAC(D_A) +
    (Q + 1)·2^-152`, for `E ≤ 110`, the hypotheses of `favilla_key64_at_rest_prf_ro`, and
    messages `msgI` of the other items that are distinct and differ from the scalar messages. -/
theorem favilla_key64_at_rest_hmac (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
  exact favilla_key64_at_rest_prf_ro hE Lw hm cells ck mnemonic κ hκ _ allowed adm ht adv Q hQ hR

/-- The joint form for adversaries of the code (one query returns both halves of a 64-byte
    value) that make at most `Q` queries: the bound of `favilla_key64_at_rest_hmac`, with `D_A`
    built from the adversary's trees of the model. -/
theorem favilla_key64_code_at_rest_hmac (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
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
  exact favilla_key64_code_at_rest_prf_ro hE Lw hm cells ck mnemonic κ hκ _ allowed adm ht adv Q
    hQ

end main

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- The KEY as built (79 commitments, 66 tries) with the seed and the root of 64 bytes and the
    item values of HMAC-SHA512 keyed by the root returns the vault with probability at least
    `1 - (2^-82 + Adv_PRF^HMAC(D_made))`. -/
theorem favilla_key64_made_hmac_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 79) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
        (hmacAdvMade (Mn := Kdf64 Mn Answer (Item I 79 65)) index level msgI (2 ^ 247 - 1)
          cells ck)) ≤
      madeProb (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic
        (hmacItem64 hmac index level msgI) allowed adm ht) := by
  rw [hmacAdvMade, ← prfAdvantage_hmacItem64 hmac (by norm_num) (by norm_num) hI hsep,
    prfAdvantage_keyMadeDistLazy]
  exact favilla_key64_made_prf_ro_key cells ck mnemonic _ allowed adm ht

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries) with the seed and the
    root of 64 bytes and the item values of HMAC-SHA512 keyed by the root, at rest, given that it
    returns the vault: `Pr[win | made] ≤ (Q·(κ + 2^-512) + Adv_PRF^HMAC(D_A) + (Q + 1)·2^-152) /
    (1 - (2^-82 + Adv_PRF^HMAC(D_made)))`, for every adversary of the model that reads at most
    `Q` values and makes at most `2·Q` queries. -/
theorem favilla_key64_at_rest_hmac_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 79) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint64 Mn I 79 65) Answer
      ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within (2 * Q))
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    advantageGivenMade (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic
        (hmacItem64 hmac index level msgI) allowed adm ht) keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          PRFScheme.prfAdvantage (hmacPrf hmac)
            (hmacAdvA (Mn := Kdf64 Mn Answer (Item I 79 65)) index level msgI (2 ^ 247 - 1)
              cells ck allowed adm adv) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
          (hmacAdvMade (Mn := Kdf64 Mn Answer (Item I 79 65)) index level msgI (2 ^ 247 - 1)
            cells ck))) :=
  ENNReal.div_le_div
    (favilla_key64_at_rest_hmac (by norm_num) _ hm_key cells ck mnemonic κ hκ hmac index level
      msgI (by norm_num) hI hsep allowed adm ht adv Q hQ hR)
    (favilla_key64_made_hmac_key cells ck mnemonic hmac index level msgI hI hsep allowed adm ht)

/-- The Favilla KEY as built with the seed and the root of 64 bytes and the item values of
    HMAC-SHA512 keyed by the root, at rest, given that it returns the vault, for every adversary
    of the code that makes at most `Q` queries (one query returns both halves of a 64-byte
    value): the bound of `favilla_key64_at_rest_hmac_key`, with `D_A` built from the adversary's
    trees of the model. -/
theorem favilla_key64_code_at_rest_hmac_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (hmac : Hmac64 → Bytes → Hmac64)
    (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin 79) (c : Fin (65 + 1)), msgI i ≠ scalMsg index level j c)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : (Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Tree (CodePt64 Point Mn Answer (Item I 79 65)) (Answer × Answer) (Sel 79) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadePair (favillaKey64PrfRo (2 ^ 247 - 1) cells ck mnemonic
        (hmacItem64 hmac index level msgI) allowed adm ht) keyLeak halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 512)⁻¹) +
          PRFScheme.prfAdvantage (hmacPrf hmac)
            (hmacAdvA (Mn := Kdf64 Mn Answer (Item I 79 65)) index level msgI (2 ^ 247 - 1)
              cells ck allowed adm fun p => pairTree halves <$> adv p) +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - ((2 ^ 82 : ℝ≥0∞)⁻¹ + PRFScheme.prfAdvantage (hmacPrf hmac)
          (hmacAdvMade (Mn := Kdf64 Mn Answer (Item I 79 65)) index level msgI (2 ^ 247 - 1)
            cells ck))) := by
  obtain ⟨h2, hR⟩ := pairTree_map whole halves whole_halves adv hQ
  rw [advantageGivenMadePair_eq]
  exact favilla_key64_at_rest_hmac_key cells ck mnemonic κ hκ hmac index level msgI hI hsep
    allowed adm ht _ Q h2 hR

end key

end Introspection.PQSB
