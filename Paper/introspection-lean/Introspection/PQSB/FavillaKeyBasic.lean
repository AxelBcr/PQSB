import Introspection.PQSB.Favilla
import Introspection.Malleable.Chain.FavKeyBasic
import Mathlib.Data.Nat.Size

/-! The Favilla KEY on PQSB-segwit, as its code derives a vault (`pqv_derive`, `pqv_coarse` and
    `pqv_export` in `g0/src/pqv.c` of favilla-key): the definitions of the instance of
    `Chain/FavKeyBasic.lean`.

    * A try (`keyTry`) is the first 32 bytes of `HMAC-SHA512(root, "scal" | index | level | j |
      ctr)`, an answer of the oracle at an item point; the KEY reads it as a big-endian integer,
      keeps its low `keyBits` bits (`keyBits = u_bitlen(spread)` for `spread = freeWidth`), and
      accepts it when the result is below `freeWidth`. The tries of entry `j` are the counters
      `0, ..., C` (`C = 65` in the code: 66 tries, then `PQV_E_INTERNAL`).
    * The secret of entry `i` with offset `o` (`keySec`) is the opening `DER(RX, s) | 0x01` of
      `s = lo + width·cell + o` (`scalar`), the cell being `cells w i` for the values `w` of the
      other items; in the code the cells are the Fisher-Yates order of the `"perm"` items, one
      such function.
    * The co-signature key is accepted (`ckeyOk`) when one of its tries `ck c` (`"ckey"`, item
      `0`, counter `c ≤ C`) is a valid secp256k1 secret key, `0 < key < n` (`keyValid`).
    * `favillaKey` is the scheme of the KEY: `keyGen` with these, on the chain of PQSB-segwit
      (`segwitLen`, commitments `HASH160` of the openings); its secrets argument `keySecrets`
      (uniform other values, uniform offsets) is never read by the game.
    * The adversary receives the commitments and `keyLeak`: `s >> 204` of every scalar, read from
      its opening (`leakOf`), and the values of all the items other than the vault's scalar
      items. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
open scoped ENNReal

/-- `u_bitlen(spread)`: the number of bits of the free width, the bits that the KEY keeps of
    each try. -/
def keyBits (Lw E : ℕ) : ℕ := Nat.size (freeWidth Lw E)

/-- One try of the sampler: the answer read as a big-endian integer and masked to its low `k`
    bits, accepted when the result is below `m`, as an offset in `Fin m`. -/
def keyTry (k m : ℕ) (y : Answer) : Option (Fin m) :=
  if h : aval y % 2 ^ k < m then some ⟨aval y % 2 ^ k, h⟩ else none

/-- `secp256k1_ec_seckey_verify`: 32 bytes, read big-endian, are a secret key when
    `0 < key < n`. -/
def keyValid (y : Answer) : Prop := 0 < aval y ∧ aval y < curveOrder

section defs
variable {Mn I : Type} {E C t : ℕ}

/-- The secret of entry `i` with the offset `o`: the opening of the scalar
    `lo + width·cell + o`, in the cell `cells w i` of the other values `w`. -/
def keySec (Lw : ℕ) (cells : (I → Answer) → Fin E → Fin E) (w : I → Answer) (i : Fin E)
    (o : Fin (freeWidth Lw E)) : Bytes :=
  opening (scalar Lw E (cells w i) o)

/-- The co-signature key is accepted within its tries `ck c`, `c ≤ C`. -/
def ckeyOk (ck : Fin (C + 1) → I) (w : I → Answer) : Prop := ∃ c, keyValid (w (ck c))

variable [Fintype I]

/-- The secrets of uniform other values and independent uniform offsets. -/
noncomputable def keySecrets (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) : ProbComp (Fin E → Bytes) :=
  Redraw.oneShot (draw I Answer) (keySec Lw cells)

variable [Fintype Mn] [DecidableEq Mn] [DecidableEq I]

/-- The Favilla KEY on PQSB-segwit: the words `m ← mnemonic`, the seed, the root, the values of
    the items, then the vault: the scalars sampled with `keyTry` within `C + 1` tries, the
    secrets `keySec`, the commitments, and the co-signature key accepted with `ckeyOk`. -/
noncomputable def favillaKey (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I E C) Answer (Vault E Bytes (I → Answer)) (Fin E → Bytes) (Sel E)
      Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (keyGen segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
      (keySec Lw cells) (ckeyOk ck) mnemonic)

end defs

/-- What the adversary receives beside the commitments: `s >> 204` of every scalar, read from
    its opening, and the values of all the items other than the vault's scalar items. -/
noncomputable def keyLeak {I : Type} {E : ℕ} (v : Vault E Bytes (I → Answer)) :
    (Fin E → Fin (2 ^ 52)) × (I → Answer) :=
  (fun i => leakOf (v.key.1 i), v.other)

end Introspection.PQSB
