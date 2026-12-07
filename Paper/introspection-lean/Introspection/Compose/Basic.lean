import Introspection.Script.Main
import Introspection.Script.Queries
import Introspection.PQSB.FavillaKeyLock

/-! Security in flight: Theorem 2 (`thm:script`) composed with the chain bounds of the PQSB
    locks and with the lock scripts. Definitions.

    Games (generic, in `Script.Construction`).
    * `flightWins`, `flightAdvantage`: the one-time game of `Construction.wins` in which the
      forgery wins when `Acc H p w g` holds: under the oracle `H` the lock of the public key
      `p` accepts the payload `g` for the transaction whose challenge is `w`. The signer, its
      `T` rounds and its uniform nonces are those of `Construction.sign`.
    * `advantageJoint`, `flightAdvantageJoint`, `Malleable.advantageJoint`: the same games
      won jointly with an event `ev` of the key (the Favilla KEY returns its vault).
    * `ofLock`: Construction 2 whose puzzle check is acceptance under some oracle,
      `∃ H, Acc H p w g`. A lock acceptance under the real oracle is then a verification once
      the base signature inside the payload is valid (the bridge).
    * `publicSearch`: a search that picks its selection from the public key and the challenge
      alone (`sel`) and fills its payload from the honest components (`fill`).
    * `Malleable.Scheme.withLeak`: the scheme whose public key also carries `leak k`.

    PQSB (in `PQSB`).
    * `Checks`: the signature checks of a transaction, read from its challenge: Theorem 2's
      challenge `chal (m, ρ)` stands for the transaction digests, and `sigOk w pc sig pub` is
      the check of `OP_CHECKSIG` at position `pc` for the transaction of challenge `w`.
    * `segwitFlight`, `legacyFlight`: the lock accepts the witness `g` with some co-signature
      added (at the bottom for PQSB-segwit, on top for PQSB-legacy): the forger is given the
      ordinary key, as a quantum forger has it.
    * `segwitBase`, `legacyBase`, `favillaBase`: the base schemes of the at-rest theorems with
      `t` components, any request allowed, every selection admissible.
    * `SegwitBridge`, `LegacyBridge`: the selection argument for every component, the
      hypotheses that the pool-rule development (PQSB-segwit, the Favilla KEY) and the Lemma
      impl development (PQSB-legacy) discharge. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

namespace Construction

/-- Construction 2 whose puzzle check is acceptance under some oracle. -/
noncomputable def ofLock (base : Malleable.Scheme X V K P N S t)
    (Acc : (X → V) → P → W → G → Prop) (search : (X → V) → K → W → Option G)
    (baseOf : G → (Fin t → N) × (Fin t → S))
    (hs : ∀ H k w g, search H k w = some g →
      (baseOf g).2 = fun i => base.sign H k i ((baseOf g).1 i)) :
    Construction X V K P N S t W G where
  base := base
  search := search
  baseOf := baseOf
  check p w g := @decide (∃ H, Acc H p w g) (Classical.propDecidable _)
  search_sign := hs

/-- The search that chooses its selection with `sel` from the public key and the challenge, and
    fills its payload with `fill` from the honest components of that selection. -/
def publicSearch (base : Malleable.Scheme X V K P N S t) (sel : P → W → Option (Fin t → N))
    (fill : P → W → (Fin t → N) → (Fin t → S) → G) : (X → V) → K → W → Option G :=
  fun H k w => (sel (base.pk k) w).map fun n => fill (base.pk k) w n fun i => base.sign H k i (n i)

/-- A payload of `publicSearch` carries the honest base signature of its selection, when
    `baseOf` reads back what `fill` wrote for the selections that `sel` returns. -/
theorem publicSearch_sign (base : Malleable.Scheme X V K P N S t)
    (sel : P → W → Option (Fin t → N)) (fill : P → W → (Fin t → N) → (Fin t → S) → G)
    (baseOf : G → (Fin t → N) × (Fin t → S))
    (hfill : ∀ p w n s, sel p w = some n → baseOf (fill p w n s) = (n, s))
    (H : X → V) (k : K) (w : W) (g : G) (h : publicSearch base sel fill H k w = some g) :
    (baseOf g).2 = fun i => base.sign H k i ((baseOf g).1 i) := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hfill _ _ _ _ hn]

variable (c : Construction X V K P N S t W G)

/-- In flight against the acceptance `Acc`: as `wins`, with `Acc H p w g` in place of the
    verification. -/
def flightWins {T : ℕ} (Acc : (X → V) → P → W → G → Prop) (H : X → V) (chal : M × R → W)
    (k : K) (ρs : Fin T → R) (a : Tree X V M R W G) : Prop :=
  match a.run H chal with
  | .output m ρ g => Acc H (c.base.pk k) (chal (m, ρ)) g
  | .request m next =>
    let out := (next (c.sign H chal k m ρs)).run H chal
    out.1 ≠ m ∧ Acc H (c.base.pk k) (chal (out.1, out.2.1)) out.2.2

section games
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- The probability that the forger produces a spend that the lock accepts, on a message other
    than the one it had signed, after at most one signing request. -/
noncomputable def flightAdvantage (T : ℕ) (Acc : (X → V) → P → W → G → Prop)
    (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  Pr{let w ← c.experiment T adv}[c.flightWins Acc w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2]

/-- `flightAdvantage` jointly with the event `ev` of the key. -/
noncomputable def flightAdvantageJoint (ev : K → Prop) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  Pr{let w ← c.experiment T adv}[
    c.flightWins Acc w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∧ ev w.2.2.1]

/-- `advantage` jointly with the event `ev` of the key. -/
noncomputable def advantageJoint (ev : K → Prop) (T : ℕ) (adv : Adversary X V P M R W G) :
    ℝ≥0∞ :=
  Pr{let w ← c.experiment T adv}[c.wins w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∧ ev w.2.2.1]

end games
end Construction
end Introspection.Script

namespace Introspection.Malleable
open OracleComp OracleSpec
open scoped ENNReal

variable {X V K P N S Λ : Type} {t : ℕ}

/-- `advantage` jointly with the event `ev` of the key. -/
noncomputable def advantageJoint [Fintype X] [DecidableEq X] [SampleableType V]
    (sch : Scheme X V K P N S t) (ev : K → Prop) (adv : Adversary X V P N S t) : ℝ≥0∞ :=
  Pr{let w ← experiment sch adv}[wins sch w.1 w.2.1 w.2.2 ∧ ev w.2.1]

/-- The scheme `sch` whose public key also carries `leak k`; nothing else changes. -/
def Scheme.withLeak (sch : Scheme X V K P N S t) (leak : K → Λ) :
    Scheme X V K (P × Λ) N S t where
  keygen := sch.keygen
  pk k := (sch.pk k, leak k)
  sign := sch.sign
  allowed := sch.allowed
  verify H p := sch.verify H p.1
  mall H p := sch.mall H p.1
  mall_mono H p := sch.mall_mono H p.1
  mall_empty H p := sch.mall_empty H p.1
  mall_self H k n := sch.mall_self H k n

end Introspection.Malleable

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

/-! ## The locks in flight -/

/-- The signature checks of a transaction, read from its challenge `w`. -/
structure Checks (W : Type) where
  sigOk : W → ℕ → Bytes → Bytes → Bool
  msOk : W → ℕ → List Bytes → List Bytes → Bool

/-- The script's view of the transaction of challenge `w` under the oracle `H`. -/
def Checks.env {W : Type} (chk : Checks W) (H : Point → Answer) (w : W) : Script.Env :=
  ⟨H, chk.sigOk w, chk.msOk w⟩

/-- The PQSB-segwit lock accepts the witness items `g`, with some co-signature at the bottom,
    for the transaction of challenge `w`. -/
def segwitFlight {W : Type} {E : ℕ} (chk : Checks W) (pub : Bytes) (lims : List ℕ) (c : ℕ)
    (H : Point → Answer) (p : Fin E → Bytes) (w : W) (g : Script.Stack) : Prop :=
  ∃ cs, Script.AcceptsWitness (chk.env H w) (Script.segwitLock p pub lims c) (g ++ [cs])

/-- The PQSB-legacy lock accepts the stack `g`, with some co-signature on top, for the
    transaction of challenge `w`. -/
def legacyFlight {W : Type} (chk : Checks W) (L : Script.Legacy) (pub : Bytes)
    (J : Fin L.K → Bytes) (H : Point → Answer) (p : Fin (L.S + L.K) → Bytes) (w : W)
    (g : Script.Stack) : Prop :=
  ∃ cs, Script.AcceptsBare (chk.env H w) (Script.legacyLock L pub J p) (cs :: g)

/-- The Favilla KEY's lock in flight: the PQSB-segwit lock under the oracle read at the hash
    points, for some co-signature key. -/
def favillaFlight {W Mn I Λ : Type} {E C : ℕ} (chk : Checks W) (lims : List ℕ) (c : ℕ)
    (G : FavPoint Mn I E C → Answer) (p : (Fin E → Bytes) × Λ) (w : W) (g : Script.Stack) :
    Prop :=
  ∃ pub, segwitFlight chk pub lims c (fun x => G (.inl x)) p.1 w g

/-! ## The selection arguments for every component -/

/-- PQSB-segwit, every position: `ext` reads from the witness items above the co-signature the
    `h` openings of the positions (depth 0) and the `c` tags of the pins (depth 1), and every
    witness that the lock accepts, under any oracle and any signature checks that satisfy
    `EnvOk`, gives a valid opening of each of these `h + c` components, when the commitments
    have 20 bytes. The pool-rule development discharges it with `EnvOk env := Script.KeyLen
    env.sigOk` (Core's key rule: a check that succeeds had a key of 33 or 65 bytes). -/
def SegwitBridge (EnvOk : Script.Env → Prop) (E h c : ℕ)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes)) : Prop :=
  ∀ (env : Script.Env), EnvOk env →
    ∀ (p : Fin E → Bytes) (pub : Bytes) (lims : List ℕ), lims.length = h →
    (∀ e, (p e).val.length = 20) → ∀ g cs,
      Script.AcceptsWitness env (Script.segwitLock p pub lims c) (g ++ [cs]) →
      Chain.Valid segwitLen (enc segwitTag) (dec segwitTag) env.H p (ext g).1 (ext g).2

/-- PQSB-legacy, every repetition (Lemma impl): `ext` reads from the stack under the
    co-signature the `t` openings of the four repetitions, and every stack that the lock with
    the dummies `J` accepts, under any oracle and any signature checks that satisfy `EnvOk`,
    gives a valid opening of each of them, an alias opening `(e, Σ)` with `SHA1(Σ) = C_e`
    included, when the commitments have 20 bytes and satisfy `KeyOk`. The Lemma impl
    development discharges it with `EnvOk := Script.Impl.CoreSig` (strict DER signatures and
    Core's key encodings, for `OP_CHECKSIG` and `OP_CHECKMULTISIG`) and `KeyOk p := ∀ e,
    isStrictDer (p e).val = false` (the builder's `Dset` rule), for a layout with `L.Ok` and
    dummies that are not 20 bytes long. -/
def LegacyBridge (L : Script.Legacy) (EnvOk : Script.Env → Prop)
    (KeyOk : (Fin (L.S + L.K) → Bytes) → Prop) (J : Fin L.K → Bytes) (t : ℕ)
    (ext : Script.Stack → (Fin t → Sel (L.S + L.K)) × (Fin t → Bytes)) : Prop :=
  ∀ (env : Script.Env), EnvOk env → ∀ (pub : Bytes) (p : Fin (L.S + L.K) → Bytes),
    (∀ e, (p e).val.length = 20) → KeyOk p → ∀ g cs,
      Script.AcceptsBare env (Script.legacyLock L pub J p) (cs :: g) →
      ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
        (legacyAlias L.S L.K) env.H p (ext g).1 (ext g).2

/-! ## The base schemes -/

/-- `segwit_at_rest`'s scheme with `t` components (the `h + c` openings and tags of a spend):
    the builder run again while two commitments are equal, at most `N + 1` runs. -/
noncomputable abbrev segwitBase {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N t : ℕ) (ht : 0 < t) :=
  (Chain.scheme segwitLen (enc segwitTag) (dec segwitTag) (Redraw.oneShot aux (segwitF Lw))
    (t := t) (fun _ _ _ => true) (fun _ => true) ht).withRetry
      (fun p => decide (Function.Injective p)) N

/-- `legacy_at_rest_script`'s scheme with `t` components: each secret drawn again while its
    commitment repeats an earlier one or reads as strict DER, at most `N + 1` draws, the alias
    openings `(e, Σ)` with `SHA1(Σ) = C_e` valid. -/
noncomputable abbrev legacyBase {A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (t : ℕ) (ht : 0 < t) :=
  Redraw.deployedA (T := N) (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
    (dec (legacyTag L.S L.K)) (legacyAlias L.S L.K) Dset aux (legacyF Lw n cell) (t := t)
    (fun _ _ _ => true) (fun _ => true) ht

/-- The Favilla KEY's scheme with `t` components, its public key carrying `keyLeak`: what the
    adversary of `favilla_key_at_rest_joint` receives. -/
noncomputable abbrev favillaBase {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I]
    [DecidableEq I] {E C : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (t : ℕ) (ht : 0 < t) :=
  (favillaKey Lw cells ck mnemonic (t := t) (fun _ _ _ => true) (fun _ => true) ht).withLeak
    keyLeak

end Introspection.PQSB
