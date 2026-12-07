import Introspection.PQSB.FavillaKeyLock
import Introspection.PQSB.FavillaKey64

/-! The Favilla KEY with the seed and the root of 64 bytes at rest against its lock script: the
    composition of `PQSB/FavillaKeyLock.lean` with the model of `PQSB/FavillaKey64.lean`.

    The lock and its acceptance are those of `PQSB/FavillaKeyLock.lean` (`favillaAccepts`, the
    P2WSH script of PQSB-segwit read at the hash points of the oracle). The forger is a forger of
    the code (`PairForger`): it queries the code's functions at the inputs `CodePt64` (the chain
    points and the inputs of the 64-byte functions), and one query returns both halves of the
    value (`Derive.pairOracle halves`), the 32-byte answer twice at a chain point; then it
    outputs witness items. It wins when the lock accepts them for some co-signature key and some
    signature checks, and the KEY returns the vault (`lockAdvantageMadePair`); the conditional
    form divides by `Pr[made]` (`lockAdvantageGivenMadePair`).

    * `favilla_key64_lock_at_rest_joint`: for `1 ≤ E ≤ 110` and every forger of the code that
      makes at most `Q` queries, the bound of `favilla_key64_at_rest_joint`,
      `Q·(κ + 2^-511) + (Q + 1)·2^-152`.
    * `favilla_key64_lock_at_rest`: the KEY as built, given that it returns the vault,
      `(Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-81)`.

    Proof. The forger of the code is the forger of the model `PairForger.toForger halves` (two
    consecutive queries per query; `out_toForger`, `lockAdvantageMadePair_eq`), which makes at
    most `2·Q` queries (`within_toForger`). As in `PQSB/FavillaKeyLock.lean`, its win is a win
    of `Forger.toTree segwitExt` (`lockAdvantageMade_le`, with `favilla64_hext` and
    `favilla64_pk_length` for `keyGen64`), whose tree reads at most `Q` values
    (`reads_toTree`), so `favilla_key64_at_rest_joint` and `favilla_key64_at_rest` apply.

    Not covered: what `PQSB/FavillaKeyLock.lean` leaves out (the pool rule for the other
    positions, one vault at a time) and what `PQSB/FavillaKey64.lean` leaves out. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## Forgers of the code -/

/-- A forger of the code at rest: queries of the code's functions at the inputs `R`, each
    answered by a pair, then a stack for the lock script, top first. -/
inductive PairForger (R : Type)
  | done (w : Script.Stack)
  | query (r : R) (next : Answer × Answer → PairForger R)

namespace PairForger
variable {R X : Type}

/-- The stack that the forger outputs under the oracle `G` of the code. -/
def out (G : R → Answer × Answer) : PairForger R → Script.Stack
  | .done w => w
  | .query r next => (next (G r)).out G

/-- At most `q` queries on every path. -/
inductive Within : PairForger R → ℕ → Prop
  | done (w : Script.Stack) (q : ℕ) : Within (.done w) q
  | query (r : R) (next : Answer × Answer → PairForger R) (q : ℕ) :
      (∀ v, Within (next v) q) → Within (.query r next) (q + 1)

/-- The forger of the model that asks, for each query `r`, the two points `pts r`, one after the
    other. -/
def toForger (pts : R → X × X) : PairForger R → Forger X
  | .done w => .done w
  | .query r next =>
    .query (pts r).1 fun a => .query (pts r).2 fun b => (next (a, b)).toForger pts

/-- The forger of the model outputs the stack of the forger of the code. -/
theorem out_toForger (pts : R → X × X) (H : X → Answer) (f : PairForger R) :
    (f.toForger pts).out H = f.out (pairOracle pts H) := by
  induction f with
  | done w => rfl
  | query r next ih => exact ih _

/-- A forger of the code with at most `q` queries gives a forger of the model with at most
    `2·q`. -/
theorem within_toForger (pts : R → X × X) {f : PairForger R} {q : ℕ} (h : f.Within q) :
    (f.toForger pts).Within (2 * q) := by
  induction h with
  | done w q => exact .done _ _
  | query r next q _ ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring]
    exact .query _ _ _ fun a => .query _ _ _ fun b => ih (a, b)

/-- The reduction of the forger of the model reads at most `q` values, when the two points of an
    input have the same value. -/
theorem reads_toTree {N S R' : Type} {t : ℕ} [DecidableEq R'] (whole : X → R')
    (pts : R → X × X) (hw : ∀ r, whole (pts r).2 = whole (pts r).1)
    (ext : Script.Stack → (Fin t → N) × (Fin t → S)) {f : PairForger R} {q : ℕ}
    (h : f.Within q) (T : Finset R') : Reads whole T q ((f.toForger pts).toTree ext) := by
  induction h generalizing T with
  | done w q => exact .done _ _ _ _
  | query r next q _ ih =>
    refine .new _ _ _ _ fun a => .old _ _ _ _ ?_ fun b => ih (a, b) _
    rw [hw]
    exact Finset.mem_insert_self _ _

/-- The reductions of the forgers of the model of a forger of the code with at most `Q` queries
    make at most `2·Q` queries and read at most `Q` values. -/
theorem toTree_map {Pk N S R' : Type} {t : ℕ} [DecidableEq R'] (whole : X → R')
    (pts : R → X × X) (hw : ∀ r, whole (pts r).2 = whole (pts r).1)
    (ext : Script.Stack → (Fin t → N) × (Fin t → S)) (adv : Pk → ProbComp (PairForger R))
    {Q : ℕ} (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    (∀ p, ∀ a ∈ support (Forger.toTree ext <$> (toForger pts <$> adv p)), a.Within (2 * Q)) ∧
      ∀ p, ∀ a ∈ support (Forger.toTree ext <$> (toForger pts <$> adv p)),
        Reads whole ∅ Q a := by
  refine ⟨fun p a ha => ?_, fun p a ha => ?_⟩ <;>
  · simp only [support_map, Set.mem_image] at ha
    obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := ha
    first
    | exact Forger.within_toTree ext (within_toForger pts (hQ p f hf))
    | exact reads_toTree whole pts hw ext (hQ p f hf) ∅

end PairForger

/-! ## The games -/

section games
variable {X R W Λ : Type} {E t : ℕ} [Fintype X]

/-- The probability that the forger of the code wins at rest against the lock of the vault and
    that the KEY returns the vault: the oracle, the vault, the forger's stack under the oracle
    of the code `pairOracle pts H`, accepted by the lock. -/
noncomputable def lockAdvantageMadePair
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop) (pts : R → X × X)
    (adv : (Fin E → Bytes) × Λ → ProbComp (PairForger R)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → Answer); let v ← sch.keygen H; let f ← adv (sch.pk v, leak v)}[
    Accepts H (sch.pk v) (f.out (pairOracle pts H)) ∧ v.made]

/-- `Pr[win | made]` of the forger of the code. -/
noncomputable def lockAdvantageGivenMadePair
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop) (pts : R → X × X)
    (adv : (Fin E → Bytes) × Λ → ProbComp (PairForger R)) : ℝ≥0∞ :=
  lockAdvantageMadePair sch leak Accepts pts adv / madeProb sch

/-- The game of the forger of the code is the game of its forgers of the model. -/
theorem lockAdvantageMadePair_eq
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop) (pts : R → X × X)
    (adv : (Fin E → Bytes) × Λ → ProbComp (PairForger R)) :
    lockAdvantageMadePair sch leak Accepts pts adv =
      lockAdvantageMade sch leak Accepts (fun p => PairForger.toForger pts <$> adv p) := by
  simp only [lockAdvantageMadePair, lockAdvantageMade, prEvent_norm, PairForger.out_toForger]

theorem lockAdvantageGivenMadePair_eq
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop) (pts : R → X × X)
    (adv : (Fin E → Bytes) × Λ → ProbComp (PairForger R)) :
    lockAdvantageGivenMadePair sch leak Accepts pts adv =
      lockAdvantageGivenMade sch leak Accepts (fun p => PairForger.toForger pts <$> adv p) := by
  rw [lockAdvantageGivenMadePair, lockAdvantageMadePair_eq, lockAdvantageGivenMade]

end games

/-! ## The KEY's lock -/

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The Favilla KEY with 64-byte values, one opening, any request allowed, every selection
    admissible. -/
noncomputable abbrev favillaLockKey64 (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) :=
  favillaKey64 Lw cells ck mnemonic (t := 1) (fun _ _ _ => true) (fun _ => true) Nat.one_pos

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- Every commitment of a vault of the KEY with 64-byte values has 20 bytes. -/
theorem favilla64_pk_length (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (G : FavPoint64 Mn I E C → Answer) {v : Vault E Bytes (I → Answer)}
    (hv : v ∈ support ((favillaLockKey64 Lw cells ck mnemonic).keygen G)) (e : Fin E) :
    ((favillaLockKey64 Lw cells ck mnemonic).pk v e).val.length = 20 := by
  have h : ∀ x : Fin E → Bytes,
      (pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G x e).val.length = 20 :=
    fun x => by
      show (walk (chainPt (enc segwitTag)) (dec segwitTag) G e 0 2 (x e)).val.length = 20
      rw [walk_favilla]
      exact length_read_of_ne (by decide) _
  simp only [favillaKey64, coreScheme_keygen, keyGen64, mem_support_bind_iff,
    mem_support_pure_iff] at hv
  obtain ⟨m, -, rfl⟩ := hv
  simp only [favillaKey64, coreScheme_pk, vaultSeed64, vaultRoot64, vaultOf]
  split <;> exact h _

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- A stack that the lock accepts gives a pair that the KEY with 64-byte values verifies. -/
theorem favilla64_hext (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (lims : List ℕ) {c : ℕ} (hc : 0 < c) (hh : 0 < lims.length)
    (G : FavPoint64 Mn I E C → Answer) (v : Vault E Bytes (I → Answer))
    (hv : v ∈ support ((favillaLockKey64 Lw cells ck mnemonic).keygen G)) (w : Script.Stack)
    (hw : favillaAccepts lims c G ((favillaLockKey64 Lw cells ck mnemonic).pk v) w) :
    (favillaLockKey64 Lw cells ck mnemonic).verify G
      ((favillaLockKey64 Lw cells ck mnemonic).pk v) (segwitExt hE0 w).1
      (segwitExt hE0 w).2 = true := by
  obtain ⟨pub, hw⟩ := hw
  show (true && decide (Chain.Valid segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G
    ((favillaLockKey64 Lw cells ck mnemonic).pk v) (segwitExt hE0 w).1 (segwitExt hE0 w).2)) =
      true
  rw [Bool.true_and, decide_eq_true_eq]
  exact segwit_valid hE0 hE _ G _ (walk_favilla G) pub lims hc hh _
    (favilla64_pk_length Lw cells ck mnemonic G hv _) w hw

/-- The Favilla KEY with the seed and the root of 64 bytes at rest against its lock script,
    joint form: the forger wins and the KEY returns the vault with probability at most
    `Q·(κ + 2^-511) + (Q + 1)·2^-152`.

    For `1 ≤ E ≤ 110` entries, free parts of at least `2^200` scalars, any cell order, any
    number `C + 1` of tries, any co-signature key items `ck`, words that take each value with
    probability at most `κ`, any lengths `lims` of `T` (at least one position), `c ≥ 1` pins,
    and every forger of the code that receives the commitments, `s >> 204` of every scalar and
    the values of all the items other than the vault's scalar items, makes at most `Q` queries
    (one query returns both halves of a 64-byte value), and wins when the lock accepts its
    witness items for some co-signature key and some signature checks. -/
theorem favilla_key64_lock_at_rest_joint (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ}
    (hc : 0 < c) (hh : 0 < lims.length)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (PairForger (CodePt64 Point Mn Answer (Item I E C))))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMadePair (favillaLockKey64 Lw cells ck mnemonic) keyLeak (favillaAccepts lims c)
        halves adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨h2, hR⟩ := PairForger.toTree_map whole halves whole_halves (segwitExt hE0) adv hQ
  rw [lockAdvantageMadePair_eq]
  exact (lockAdvantageMade_le (favillaLockKey64 Lw cells ck mnemonic) keyLeak _ (segwitExt hE0)
    (favilla64_hext hE0 hE Lw cells ck mnemonic lims hc hh) _).trans
    (favilla_key64_at_rest_joint hE Lw hm cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q h2 hR)

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key), with the seed and the root of 64 bytes, at rest against its lock script,
    given that it returns the vault: `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·
    (1 + 2^-81)`. The lock is the KEY's (`lims` of level 80 or 88, `c = 4` pins), or any with at
    least one position and `c ≥ 1` pins; the forger is that of
    `favilla_key64_lock_at_rest_joint`. -/
theorem favilla_key64_lock_at_rest (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ} (hc : 0 < c)
    (hh : 0 < lims.length)
    (adv : (Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (PairForger (CodePt64 Point Mn Answer (Item I 79 65))))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMadePair (favillaLockKey64 (2 ^ 247 - 1) cells ck mnemonic) keyLeak
        (favillaAccepts lims c) halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) := by
  obtain ⟨h2, hR⟩ := PairForger.toTree_map whole halves whole_halves
    (segwitExt (E := 79) (by norm_num)) adv hQ
  rw [lockAdvantageGivenMadePair_eq]
  exact (lockAdvantageGivenMade_le (favillaLockKey64 (2 ^ 247 - 1) cells ck mnemonic) keyLeak _
    (segwitExt (by norm_num)) (favilla64_hext (by norm_num) (by norm_num) _ cells ck mnemonic
      lims hc hh) _).trans
    (favilla_key64_at_rest cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q h2 hR)

end key

end Introspection.PQSB
