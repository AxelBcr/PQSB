import Introspection.Compose.AlphaBasic
import Introspection.Compose.Legacy
import Introspection.PQSB.LegacyImplValid

/-! `α` of Theorem 2 for PQSB-legacy from `pqsb-lean`: definitions.

    The challenge (`LegacyDigests K`). A PQSB-legacy spend runs in legacy Script: a signature
    check reads the 256-bit digest of the script code after the last executed
    `OP_CODESEPARATOR` (`legacySeg`: 0 before the prefix's separator at opcode 16, 1 up to the
    crossed blocks, then `i + 1` in the crossed block of slot `i`), with the pushes that
    `FindAndDelete` removes, and its hash-type byte, reduced modulo `q` (`legDig`).
    `FindAndDelete` removes every signature of the check from the script code; of the pushes of
    the lock only the dummies `J_e` can equal one (`T_i` has `D_i` bytes, an opening at least
    29, the commitments 20, the key 33; `legacyDummyOk`), so the digest is `w j X v` with `X`
    the dummies among the signatures (`dummiesIn`), as the paper models it (`y = F(z, X)`,
    tex 604).

    The checks (`legacyChecks`): `OP_CHECKSIG` is `EcdsaOk` at `legDig w (legacySeg pc) ∅`; an
    `m`-of-`m` `OP_CHECKMULTISIG` passes when the counts agree and every signature passes
    `EcdsaOk` under the key at its place (Core pairs them in order), at
    `legDig w (legacySeg pc) (dummiesIn J sigs)`. They obey `Impl.CoreSig`
    (`legacyChecks_coreSig`).

    The released signatures (`LegacyShape`): slot 0 opens a scalar of vector 0, slot `i` (1 to
    3) a scalar of vector `i` and `t_i` list entries at depth `i - 1`, all list entries
    distinct, in the order of `Legacy.implExt`. The forger's bound holds at the keys and oracles
    with `LegacyKeyOk`: commitments that do not read as strict DER (the builder's `Dset` rule),
    scalar secrets that are openings, and no list entry whose commitment opens itself as an
    alias (`SHA1(C_e) = C_e`); `flight_le_of_base_guard` adds the probability of the others
    (`legacyDelta + K · 2^-160`, `AlphaLegacyKey.lean`). `legacyAlpha L =
    ∏_i (accNum (D_i) / q^2 + 2 modBias) = ∏_i (p_{D_i} + Δ_{D_i} + 2 modBias)` (`pqsb-lean`,
    `accNum`, `accCount_div`; the bias of the slot's two `SIGHASH_ALL` digests modulo `q`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- The digests of a PQSB-legacy spend: `w j X v` (256 bits) for the script code after `j`
    separators (0 to 4) with the dummies `J_e`, `e ∈ X`, deleted, and the hash-type byte `v`. -/
abbrev LegacyDigests (K : ℕ) := Fin 5 → Finset (Fin K) → Fin 256 → Fin (2 ^ 256)

noncomputable instance (K : ℕ) : SampleableType (Finset (Fin K) → Fin 256 → Fin (2 ^ 256)) :=
  SampleableType.ofFintype _

/-- The digests of a script code, reduced modulo `q` as Core does. -/
def legDig {K : ℕ} (w : LegacyDigests K) (j : Fin 5) (X : Finset (Fin K)) :
    Fin 256 → ZMod qS :=
  fun v => ((w j X v : ℕ) : ZMod qS)

/-- The number of separators of the PQSB-legacy lock before its opcode `pc`: the prefix's at
    16, the crossed block of slot `i` at `pcRep 4 + 11 (i - 1)`. -/
def legacySeg (L : Script.Legacy) (pc : ℕ) : Fin 5 :=
  if pc ≤ 16 then 0
  else if pc ≤ L.pcRep 4 then 1
  else ⟨min 4 (2 + (pc - L.pcRep 4 - 1) / 11), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- The dummies among the signatures of a check: the pushes that `FindAndDelete` removes. -/
def dummiesIn {K : ℕ} (J : Fin K → Bytes) (sigs : List Bytes) : Finset (Fin K) :=
  Finset.univ.filter fun e => J e ∈ sigs

section ecdsa
variable {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]

/-- The signature checks of a PQSB-legacy spend with the digests `w`. -/
noncomputable def legacyChecks (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt)
    (key : Bytes → Option Pt) (L : Script.Legacy) (J : Fin L.K → Bytes) :
    Checks (LegacyDigests L.K) where
  sigOk w pc sig pub :=
    @decide (EcdsaOk hq C key (legDig w (legacySeg L pc) ∅) sig pub) (Classical.propDecidable _)
  msOk w pc sigs keys :=
    @decide (sigs.length = keys.length ∧ ∀ (i : ℕ) (hs : i < sigs.length) (hk : i < keys.length),
      EcdsaOk hq C key (legDig w (legacySeg L pc) (dummiesIn J sigs)) sigs[i] keys[i])
      (Classical.propDecidable _)

/-- The checks obey Core's encoding rules. -/
theorem legacyChecks_coreSig (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt)
    (key : Bytes → Option Pt) (L : Script.Legacy) (J : Fin L.K → Bytes) (H : Point → Answer)
    (w : LegacyDigests L.K) : Script.Impl.CoreSig ((legacyChecks hq C key L J).env H w) where
  sig pc sig pub hs := by
    have h := @of_decide_eq_true _ (Classical.propDecidable _) hs
    exact ⟨h.1, h.2.1⟩
  ms pc sigs keys hlen hs := by
    have h := (@of_decide_eq_true _ (Classical.propDecidable _) hs).2
    refine ⟨fun x hx => ?_, fun k hk => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (h i hi (hlen ▸ hi)).1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      exact (h i (hlen.symm ▸ hi) hi).2.1

end ecdsa

/-! ## The released signatures and the signer's keys -/

/-- The selection of a PQSB-legacy signature: slot 0's scalar `e 0`, then for each slot
    `i = j + 1` its scalar `e i` and its list entries `xs j` at depth `j`, in the order of
    `Legacy.implExt`. -/
def legacySelOf (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) :
    Fin (4 + L.tsum) → Sel (L.S + L.K) :=
  fun i => L.toSel h0 ((((e 0, 0) :: (List.finRange 3).flatMap fun j =>
    (e j.succ, 0) :: (xs j).map fun x => (L.S + x, (j : ℕ))) : List (ℕ × ℕ)).getD i (e 0, 0))

/-- A released selection: slot 0 opens a scalar of vector 0, slot `i` a scalar of vector `i`
    and `t_i` distinct list entries, the list entries of the slots distinct. -/
def LegacyShape (L : Script.Legacy) (h0 : 0 < L.N 0) (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) :
    Prop :=
  ∃ (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ), n = legacySelOf L h0 e xs ∧ e 0 < L.N 0 ∧
    (∀ j : Fin 3, e j.succ ∈ L.vecs (j + 1) (j + 2)) ∧
    (∀ j : Fin 3, (xs j).length = L.t j) ∧ ((List.finRange 3).flatMap xs).Nodup ∧
    ∀ j : Fin 3, ∀ x ∈ xs j, x < L.K

/-- The keys and oracles at which the forger's bound of PQSB-legacy holds: no commitment reads
    as strict DER, every scalar secret is the opening of a scalar, and no list entry's
    commitment is an alias opening of itself under `H` (`SHA1(C_e) = C_e`). -/
def LegacyKeyOk (L : Script.Legacy) (H : Point → Answer)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) : Prop :=
  (∀ e, isStrictDer (k.2 e).val = false) ∧ (∀ e : Fin (L.S + L.K), (e : ℕ) < L.S →
    (scalarOf (k.1 e)).isSome) ∧
  ∀ e : Fin (L.S + L.K), L.S ≤ (e : ℕ) →
    ¬ AliasOpen (legacyLen L.S L.K) (legacyAlias L.S L.K) H k.2 (e, 3)
      (walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H e 0 3 (k.1 e))

/-- The dummies of the lock: distinct, and of lengths that no other signature of a spend has
    (not 20, not a length `D_i` of `T_i`, below the 29 bytes of an opening). -/
def legacyDummyOk (L : Script.Legacy) (J : Fin L.K → Bytes) : Prop :=
  Function.Injective J ∧ ∀ e, (J e).val.length ≠ 20 ∧ (∀ i, (J e).val.length ≠ L.D i) ∧
    (J e).val.length < 29

/-- `α = ∏_i (p_{D_i} + Δ_{D_i} + 2 modBias)` of PQSB-legacy: each slot's count over `q^2` and
    the bias of its two `SIGHASH_ALL` digests modulo `q`. -/
noncomputable def legacyAlpha (L : Script.Legacy) : ℝ≥0∞ :=
  ∏ i, ((_root_.PQSB.accNum (L.D i) : ℝ≥0∞) / (qS : ℝ≥0∞) ^ 2 + 2 * modBias)

/-- `δ` of `legacy_lock_in_flight`: the capped builder returns a key with a commitment that
    reads as strict DER. -/
noncomputable def legacyDelta {A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (ht : 0 < 4 + L.tsum) : ℝ≥0∞ :=
  let B := legacyBase L N Lw n aux cell (4 + L.tsum) ht
  Pr{let H ← $ᵗ (Point → Answer); let k ← B.keygen H}[¬ ∀ e, isStrictDer (B.pk k e).val = false]

/-! ## The entries of the layout and the scalars of the keys -/

section vectors
variable (L : Script.Legacy)

/-- The scalar entries of vectors `a` to `b - 1` are the numbers from `off a` to `off b - 1`. -/
theorem mem_vecs {a b x : ℕ} : x ∈ L.vecs a b ↔ L.off a ≤ x ∧ x < L.off b := by
  simp only [Script.Legacy.vecs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - L.off a, by omega, by omega⟩

/-- The first scalar entry of the vectors does not decrease with the vector. -/
theorem off_mono {a b : ℕ} (h : a ≤ b) : L.off a ≤ L.off b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [Script.Legacy.off_succ]; omega

end vectors

/-- The scalar of an entry whose secret is the opening of one: it is that opening's. -/
theorem scalarOf_spec {b : Bytes} (hb : (scalarOf b).isSome = true) :
    ∃ s, scalarOf b = some s ∧ 0 < s ∧ s < qS ∧ opening s = b := by
  classical
  unfold scalarOf at hb ⊢
  by_cases hs : ∃ s, 0 < s ∧ s < qS ∧ opening s = b
  · simp only [hs, ↓reduceDIte]
    exact ⟨_, rfl, hs.choose_spec⟩
  · simp [hs] at hb

end Introspection.PQSB
