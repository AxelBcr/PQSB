import Introspection.Compose.SegwitBridge
import Introspection.PQSB.LegacyImplBasic
import PQSB.PinsParams
import Introspection.PQSB.Secp256k1Prime

/-! `α` and `Γ` of Theorem 2 for PQSB-segwit from `pqsb-lean`: definitions.

    `pqsb-lean` (the Lake path dependency `../../pqsb-lean`, namespace `PQSB`, written
    `_root_.PQSB` here) proves the forgery bound of the pinned lock on indices
    (`pinned_secp`: the chained-digest bound with the arrangements of the pool rule) and
    Proposition 3 (`SimOne`). This file fixes the model that links them to the hypotheses
    `ForgerBound α` and `Simulatable sim Γ` of `segwit_lock_in_flight`; the reading of a
    witness (`segwitExtAll`), the KEY's witness (`segwitFill`) and the selection of an order of
    gate entries (`segwitOrderSel`) are those of `Compose/SegwitBridge.lean`.

    The challenge (`Digests h`). Theorem 2's `chal (m, ρ)` stands for the transaction digests
    (tex 407). A PQSB-segwit spend runs in SegWit v0 (BIP143: no `FindAndDelete`), so a
    signature check reads the digest of the script code after the last executed
    `OP_CODESEPARATOR` and of its hash-type byte: the 256-bit `w j v` for `j` separators
    (`segOf`; gate `i` of the lock has its separator at `gatePc + 14 i + 11`) and the byte `v`,
    which Core reduces modulo `q` (`digAt`). The digests are uniform on 256 bits, not modulo
    `q`: the forger's bound gains `modBias = (2^256 - q) / 2^256 < 2^-127` for each digest that
    it reads (`segwitAlpha`). With `h` gates there are `h + 1` script codes; `zOf w` are the
    `SIGHASH_ALL` digests `z_0, ..., z_h` of the paper (`sec:segwit-plain`, "Puzzle").

    The signature checks (`segwitChecks`). `OP_CHECKSIG` at `pc` is Core's ECDSA check
    (`EcdsaOk`) at the digest of its script code: the signature is strict DER, the encoding
    `derSig x t v` of `(x, t)` with the hash-type byte `v`; the key is one that `CPubKey`
    accepts and decodes to a point `A` (`key`, any decoding); `0 < x, t < q` and `ECV` of
    `pqsb-lean` (`U = t⁻¹ (y G + x A) ≠ 0`, `xcoord U = x`) in its curve model `CurveData`.
    The lock has no `OP_CHECKMULTISIG`. These checks obey Core's key rule
    (`segwitChecks_keyLen`), the hypothesis `henv` of `segwit_lock_in_flight_keys`.

    The signer (`segwitSearch`), the search of Proposition 3, case 1: the key's scalars are read
    from its openings (`scalarOf`, `opening s = (r, s)` in DER); the round at the digests `w`
    picks the order `es` of gate entries of the public rule `segwitRel` (distinct entries that
    the pool rule accepts, whose disclosure has at most `μ` arrangements) at which every
    position's challenge `d_ℓ = 2 (z_{ℓ+1} - z_ℓ)` lies in the honest acceptance set of its
    scalar at the exact length `D ℓ` (`accExact`): `segwitOrd`. It signs only with a
    well-formed key (`SegwitKeyOk`: 20-byte commitments, scalar openings, acceptance sets of
    equal size and pairwise disjoint at each position), as the builder's keys are. The
    selection is that order with the pins that the pool rule takes (`segwitOrderSel`), the
    payload the witness `segwitFill` (gate items `B`, `A`, `T` from any function `gate` of the
    public data and the openings), which `segwitExtAll` reads back (`segwitFill_read`).
    `keySearch` is that search shape in general (`publicSearch` when the selection reads only
    the public key). -/

namespace Introspection.Script
open OracleComp OracleSpec Malleable

variable {X V K P N S W G : Type} {t : ℕ}

namespace Construction

/-- The search that chooses its selection with `sel` from the key and the challenge and fills
    its payload with `fill` from the public key, the challenge, the selection and the honest
    components of the selection. -/
def keySearch (base : Malleable.Scheme X V K P N S t) (sel : K → W → Option (Fin t → N))
    (fill : P → W → (Fin t → N) → (Fin t → S) → G) : (X → V) → K → W → Option G :=
  fun H k w => (sel k w).map fun n => fill (base.pk k) w n fun i => base.sign H k i (n i)

/-- A payload of `keySearch` carries the honest base signature of its selection, when
    `baseOf` reads back what `fill` wrote for the selections that `sel` returns. -/
theorem keySearch_sign (base : Malleable.Scheme X V K P N S t)
    (sel : K → W → Option (Fin t → N)) (fill : P → W → (Fin t → N) → (Fin t → S) → G)
    (baseOf : G → (Fin t → N) × (Fin t → S))
    (hfill : ∀ k w n, sel k w = some n → ∀ s, baseOf (fill (base.pk k) w n s) = (n, s))
    (H : X → V) (k : K) (w : W) (g : G) (h : keySearch base sel fill H k w = some g) :
    (baseOf g).2 = fun i => base.sign H k i ((baseOf g).1 i) := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hfill k w n hn]

end Construction
end Introspection.Script

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

instance : NeZero qS := ⟨_root_.PQSB.secpQ_pos.ne'⟩

/-- The probability that a uniform 256-bit digest is at least `q`, the only digests whose
    residue modulo `q` has a second preimage: `(2^256 - q) / 2^256 < 2^-127`. -/
noncomputable def modBias : ℝ≥0∞ := ((2 ^ 256 - qS : ℕ) : ℝ≥0∞) / 2 ^ 256

/-! ## The digests and the signature checks -/

/-- The digests of a PQSB-segwit spend with `h` gates: `w j v` (256 bits) for the script code
    after `j` separators and the hash-type byte `v`. -/
abbrev Digests (h : ℕ) := Fin (h + 1) → Fin 256 → Fin (2 ^ 256)

/-- The digests of the script code after `j` separators, reduced modulo `q` as Core does. -/
def digAt {h : ℕ} (w : Digests h) (j : Fin (h + 1)) : Fin 256 → ZMod qS :=
  fun v => ((w j v : ℕ) : ZMod qS)

/-- The `SIGHASH_ALL` digests `z_0, ..., z_h`, modulo `q`. -/
def zOf {h : ℕ} (w : Digests h) : Fin (h + 1) → ZMod qS := fun j => digAt w j 1

/-- The challenge of position `ℓ`: `d_ℓ = 2 (z_{ℓ+1} - z_ℓ)`, `pqsb-lean`'s `dAt (zOf w) ℓ`. -/
def chalAt {h : ℕ} (w : Digests h) (ℓ : Fin h) : ZMod qS :=
  2 * (zOf w ℓ.succ - zOf w ℓ.castSucc)

/-- The number of separators of the PQSB-segwit lock before its opcode `pc`, when its gates
    start at `g`: separator `i < h` is the opcode `g + 14 i + 11`. -/
def segOf (h g pc : ℕ) : Fin (h + 1) :=
  ⟨min h ((pc + 2 - g) / 14), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- The strict DER encoding of the signature `(x, t)` with the hash-type byte `v`: `ecc.der`
    with another last byte. -/
def derSig (x t : ℕ) (v : Byte) : List Byte := (der x t).dropLast ++ [v]

section ecdsa
variable {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]

/-- Bitcoin Core's ECDSA check of the signature `sig` under the key `pub` with the digests
    `dig` (one per hash-type byte), in the curve model `C` of `pqsb-lean` (its hypothesis that
    `q` is prime is `secp256k1_order_prime`) and for the decoding `key` of public keys: `sig`
    is strict DER, `pub` is a key that `CPubKey` accepts, `sig` encodes `(x, t)` with the byte
    `v`, `0 < x, t < q`, and `ECV` holds at `dig v`. -/
def EcdsaOk (C : _root_.PQSB.CurveData qS Pt)
    (key : Bytes → Option Pt) (dig : Fin 256 → ZMod qS) (sig pub : Bytes) : Prop :=
  isStrictDer sig.val = true ∧ Script.Impl.IsPubKey pub ∧
    ∃ (A : Pt) (x t : ℕ) (v : Byte), key pub = some A ∧ sig.val = derSig x t v ∧
      0 < x ∧ x < qS ∧ 0 < t ∧ t < qS ∧
      _root_.PQSB.ECV C.G C.xc A (dig v) (x : ZMod qS) (t : ZMod qS)

/-- The signature checks of a PQSB-segwit spend with the digests `w`, its gates starting at the
    opcode `g`: `EcdsaOk` at the digests of the script code of the opcode. -/
noncomputable def segwitChecks (C : _root_.PQSB.CurveData qS Pt)
    (key : Bytes → Option Pt) (h g : ℕ) : Checks (Digests h) where
  sigOk w pc sig pub :=
    @decide (EcdsaOk C key (digAt w (segOf h g pc)) sig pub) (Classical.propDecidable _)
  msOk _ _ _ _ := false

/-- The checks obey Core's key rule. -/
theorem segwitChecks_keyLen (C : _root_.PQSB.CurveData qS Pt)
    (key : Bytes → Option Pt) (h g : ℕ) (w : Digests h) :
    Script.KeyLen ((segwitChecks C key h g).sigOk w) := by
  intro pc sig pub hs
  exact (@of_decide_eq_true _ (Classical.propDecidable _) hs).2.1.length

end ecdsa

/-! ## The signer -/

/-- The scalar `s` with `0 < s < q` whose opening `(r, s)` is `b`, if there is one. -/
noncomputable def scalarOf (b : Bytes) : Option ℕ := by
  classical
  exact if h : ∃ s, 0 < s ∧ s < qS ∧ opening s = b then some h.choose else none

/-- The scalar of an entry whose secret is the opening of one: it is that opening's. -/
theorem scalarOf_spec {b : Bytes} (hb : (scalarOf b).isSome = true) :
    ∃ s, scalarOf b = some s ∧ 0 < s ∧ s < qS ∧ opening s = b := by
  classical
  unfold scalarOf at hb ⊢
  by_cases hs : ∃ s, 0 < s ∧ s < qS ∧ opening s = b
  · simp only [hs, ↓reduceDIte]
    exact ⟨_, rfl, hs.choose_spec⟩
  · simp [hs] at hb

/-- The scalar of entry `e` of the secrets `x`, in `ZMod q` (0 if none). -/
noncomputable def segwitScalar {E : ℕ} (x : Fin E → Bytes) (e : Fin E) : ZMod qS :=
  ((scalarOf (x e)).getD 0 : ℕ)

/-- The honest acceptance set of the scalar `s` at a position whose `T` has exactly `D` bytes:
    the differences `d` with `L_{D-29} < dist(±d, s) ≤ L_{D-28}` (`pqsb-lean`,
    `card_accSet_sdiff`; `p_D - p_{D-1}` of `sec:segwit-params`). -/
def accExact (D : ℕ) (s : ZMod qS) : Finset (ZMod qS) :=
  _root_.PQSB.accSet qS (_root_.PQSB.Lmax (D - 28)) s \
    _root_.PQSB.accSet qS (_root_.PQSB.Lmax (D - 29)) s

/-- `a_D = 4 (L_{D-28} - L_{D-29})`: the size of an honest acceptance set at the exact length
    `D` (`pqsb-lean`'s `card_accSet_sdiff`; `a_i` of slot `i` of PQSB-legacy at `D = D_i`). -/
def legA (D : ℕ) : ℕ := 4 * (_root_.PQSB.Lmax (D - 28) - _root_.PQSB.Lmax (D - 29))

/-- The public rule of the signer: distinct entries at the `h` positions that the pool rule
    accepts, whose disclosure has at most `μ` arrangements (`sec:pins`, the cap `μ`). -/
noncomputable def segwitRel (E c h μ : ℕ) : Finset (Fin h → Fin E) := by
  classical
  exact Finset.univ.filter fun es => Function.Injective es ∧ ∃ ts,
    _root_.PQSB.picks E c (List.ofFn es) = some ts ∧
      _root_.PQSB.arrangementCount E c h (Finset.univ.image es) ts.toFinset ≤ μ

/-- A key that the signer uses: 20-byte commitments, every secret the opening of a scalar, and
    at each position the honest acceptance sets of the scalars of equal size (the size that
    `card_accSet_sdiff` gives) and pairwise disjoint. -/
def SegwitKeyOk {E h : ℕ} (D : Fin h → ℕ) (k : (Fin E → Bytes) × (Fin E → Bytes)) : Prop :=
  (∀ e, (k.2 e).val.length = 20) ∧ (∀ e, (scalarOf (k.1 e)).isSome) ∧
    ∀ ℓ, (∀ e, (accExact (D ℓ) (segwitScalar k.1 e)).card = legA (D ℓ)) ∧
      ∀ e e', e ≠ e' →
        Disjoint (accExact (D ℓ) (segwitScalar k.1 e)) (accExact (D ℓ) (segwitScalar k.1 e'))

/-- One round of the signer at the digests `w`: the order of gate entries of the public rule
    whose every position accepts its challenge, for a key with `SegwitKeyOk`. -/
noncomputable def segwitOrd {E : ℕ} (c h μ : ℕ) (D : Fin h → ℕ)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (w : Digests h) : Option (Fin h → Fin E) := by
  classical
  exact if hw : SegwitKeyOk D k ∧ ∃ es ∈ segwitRel E c h μ,
      ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ))
    then some hw.2.choose else none

theorem segwitOrd_some {E : ℕ} {c h μ : ℕ} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} {w : Digests h} {es : Fin h → Fin E}
    (hs : segwitOrd c h μ D k w = some es) :
    SegwitKeyOk D k ∧ es ∈ segwitRel E c h μ ∧
      ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ)) := by
  classical
  unfold segwitOrd at hs
  split_ifs at hs with hw
  obtain ⟨hmem, hacc⟩ := hw.2.choose_spec
  cases hs
  exact ⟨hw.1, hmem, hacc⟩

/-- The signer of PQSB-segwit as the search of Construction 2 on `segwitBase`: the order of
    `segwitOrd`, its pins by the pool rule (`segwitOrderSel`), the witness `segwitFill`. -/
noncomputable def segwitSearch {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ)
    (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :
    (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → Digests h → Option Script.Stack :=
  Script.Construction.keySearch (segwitBase Lw aux N (h + c) ht)
    (segwitOrderSel hE h c (segwitOrd c h μ D)) (segwitFill hE h c gate)

/-- `α` of PQSB-segwit: `μ ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i` (`pqsb-lean`'s `arrNum`
    over `q^(h+1)`) and the bias of the `h + 1` digests `z_j` modulo `q`. -/
noncomputable def segwitAlpha (μ : ℕ) {h : ℕ} (D : Fin h → ℕ) : ℝ≥0∞ :=
  (_root_.PQSB.arrNum μ D : ℝ≥0∞) / (qS : ℝ≥0∞) ^ (h + 1) + ((h + 1 : ℕ) : ℝ≥0∞) * modBias

end Introspection.PQSB
