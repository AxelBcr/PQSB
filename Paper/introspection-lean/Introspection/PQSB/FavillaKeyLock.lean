import Introspection.PQSB.ScriptAtRest
import Introspection.PQSB.FavillaKey

/-! The Favilla KEY at rest against its lock script.

    The KEY locks a vault with the P2WSH script of PQSB-segwit (`pqv.c`, `build_script`, the
    layout of `p2wsh_pins.script_of`): `Script.segwitLock` on the vault's commitments, the
    co-signature key, the lengths of `T` and the pins. The KEY as built has 79 commitments,
    9 positions and 4 pins, with the lengths of level 80 (`56`, then `59` eight times) or of
    level 88 (`55`, then `59` eight times); the theorems hold for any lengths with at least
    one position and any `c ≥ 1` pins.

    Oracle. The KEY's oracle answers on `FavPoint`: the hash points `Point` of the chains
    (`Sum.inl`) and the inputs of the three levels of the key derivation. The lock hashes with
    SHA256 and RIPEMD160, so it runs under the oracle read at the hash points,
    `fun x => G (.inl x)` (`favillaAccepts`), under which the vault's commitments are HASH160
    of its openings (`walk_favilla`). The forger queries any point of `FavPoint`.

    Game. The forger receives what the adversary of `favilla_key_at_rest` receives (the
    commitments and `keyLeak`), makes at most `Q` queries and outputs witness items. It wins
    when the lock accepts them for some co-signature key and some signature checks, and the
    KEY returns the vault (`lockAdvantageMade`); the conditional form divides by `Pr[made]`
    (`lockAdvantageGivenMade`).

    * `favilla_key_lock_at_rest_joint`: the bound of `favilla_key_at_rest_joint`,
      `Q·(κ + 2^-255) + (Q + 1)·2^-152`.
    * `favilla_key_lock_at_rest`: the KEY as built, given that it returns the vault: the bound
      of `favilla_key_at_rest`, `(Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`.

    Proof. As in `ScriptAtRest.lean`: a stack that the lock accepts holds an opening of an
    entry at depth 0 (`segwit_valid`), read without a query, so the forger's win is a win of
    `Forger.toTree segwitExt` with the same queries in the game of `favilla_key_at_rest_joint`
    with one opening (`lockAdvantageMade_le`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## The games -/

section games
variable {X W Λ : Type} {E t : ℕ} [Fintype X]

/-- The probability that the forger wins at rest against the lock of the vault and that the
    KEY returns the vault: the oracle, the vault, the forger's stack from the commitments and
    `leak` of the vault, accepted by the lock (`Accepts`). -/
noncomputable def lockAdvantageMade
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop)
    (adv : (Fin E → Bytes) × Λ → ProbComp (Forger X)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → Answer); let v ← sch.keygen H; let f ← adv (sch.pk v, leak v)}[
    Accepts H (sch.pk v) (f.out H) ∧ v.made]

/-- `Pr[win | made]` against the lock: `lockAdvantageMade` over the probability that the KEY
    returns the vault. -/
noncomputable def lockAdvantageGivenMade
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop)
    (adv : (Fin E → Bytes) × Λ → ProbComp (Forger X)) : ℝ≥0∞ :=
  lockAdvantageMade sch leak Accepts adv / madeProb sch

/-- A stack that the lock accepts gives, through `ext`, a pair that `sch` verifies: the
    forger's joint win is a joint win of `Forger.toTree ext`, with the same queries. -/
theorem lockAdvantageMade_le
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (hext : ∀ H, ∀ v ∈ support (sch.keygen H), ∀ w, Accepts H (sch.pk v) w →
      sch.verify H (sch.pk v) (ext w).1 (ext w).2 = true)
    (adv : (Fin E → Bytes) × Λ → ProbComp (Forger X)) :
    lockAdvantageMade sch leak Accepts adv ≤
      advantageMade sch leak (fun p => Forger.toTree ext <$> adv p) := by
  simp only [lockAdvantageMade, advantageMade, experimentLeak, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun v hv => ?_
  refine prEvent_mono _ _ _ fun f hf => ⟨⟨_, _, _, Forger.run_toTree sch H v ext f
    Requests.empty, hext H v hv _ hf.1, ?_⟩, hf.2⟩
  rw [sch.mall_empty]
  exact Set.notMem_empty _

/-- The same for `Pr[win | made]`. -/
theorem lockAdvantageGivenMade_le
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (hext : ∀ H, ∀ v ∈ support (sch.keygen H), ∀ w, Accepts H (sch.pk v) w →
      sch.verify H (sch.pk v) (ext w).1 (ext w).2 = true)
    (adv : (Fin E → Bytes) × Λ → ProbComp (Forger X)) :
    lockAdvantageGivenMade sch leak Accepts adv ≤
      advantageGivenMade sch leak (fun p => Forger.toTree ext <$> adv p) :=
  ENNReal.div_le_div_right (lockAdvantageMade_le sch leak Accepts ext hext adv) _

end games

/-! ## The KEY's lock -/

/-- The lock of the vault accepts the witness items `w` under the KEY's oracle `G`, read at
    the hash points, for some co-signature key and some signature checks. -/
def favillaAccepts {Mn I : Type} {E C : ℕ} (lims : List ℕ) (c : ℕ)
    (G : FavPoint Mn I E C → Answer) (p : Fin E → Bytes) (w : Script.Stack) : Prop :=
  ∃ pub, segwitAccepts pub lims c (fun x => G (.inl x)) p w

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The Favilla KEY with one opening, any request allowed, every selection admissible. -/
noncomputable abbrev favillaLockKey (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) :=
  favillaKey Lw cells ck mnemonic (t := 1) (fun _ _ _ => true) (fun _ => true) Nat.one_pos

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
/-- A chain of the KEY is HASH160 of its secret, under the oracle read at the hash points. -/
theorem walk_favilla (G : FavPoint Mn I E C → Answer) (e : Fin E) (b : Bytes) :
    walk (chainPt (enc segwitTag)) (dec segwitTag) G e 0 2 b =
      Script.hash160 (fun x => G (.inl x)) b := by
  simp [walk, chainPt, enc, dec, segwitTag, Script.hash160, Script.ripemd160, Script.sha256]

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- Every commitment of a vault of the KEY has 20 bytes. -/
theorem favilla_pk_length (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (G : FavPoint Mn I E C → Answer) {v : Vault E Bytes (I → Answer)}
    (hv : v ∈ support ((favillaLockKey Lw cells ck mnemonic).keygen G)) (e : Fin E) :
    ((favillaLockKey Lw cells ck mnemonic).pk v e).val.length = 20 := by
  have h : ∀ x : Fin E → Bytes,
      (pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G x e).val.length = 20 :=
    fun x => by
      show (walk (chainPt (enc segwitTag)) (dec segwitTag) G e 0 2 (x e)).val.length = 20
      rw [walk_favilla]
      exact length_read_of_ne (by decide) _
  simp only [favillaKey, coreScheme_keygen, keyGen, mem_support_bind_iff,
    mem_support_pure_iff] at hv
  obtain ⟨m, -, rfl⟩ := hv
  simp only [favillaKey, coreScheme_pk, vaultSeed, vaultRoot, vaultOf]
  split <;> exact h _

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
theorem favilla_hext (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (lims : List ℕ) {c : ℕ} (hc : 0 < c) (hh : 0 < lims.length)
    (G : FavPoint Mn I E C → Answer) (v : Vault E Bytes (I → Answer))
    (hv : v ∈ support ((favillaLockKey Lw cells ck mnemonic).keygen G)) (w : Script.Stack)
    (hw : favillaAccepts lims c G ((favillaLockKey Lw cells ck mnemonic).pk v) w) :
    (favillaLockKey Lw cells ck mnemonic).verify G ((favillaLockKey Lw cells ck mnemonic).pk v)
      (segwitExt hE0 w).1 (segwitExt hE0 w).2 = true := by
  obtain ⟨pub, hw⟩ := hw
  show (true && decide (Chain.Valid segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G
    ((favillaLockKey Lw cells ck mnemonic).pk v) (segwitExt hE0 w).1 (segwitExt hE0 w).2)) =
      true
  rw [Bool.true_and, decide_eq_true_eq]
  exact segwit_valid hE0 hE _ G _ (walk_favilla G) pub lims hc hh _
    (favilla_pk_length Lw cells ck mnemonic G hv _) w hw

/-- The Favilla KEY at rest against its lock script, joint form: the forger wins and the KEY
    returns the vault with probability at most `Q·(κ + 2^-255) + (Q + 1)·2^-152`.

    For `1 ≤ E ≤ 110` entries, free parts of at least `2^200` scalars, any cell order, any
    number `C + 1` of tries, any co-signature key items `ck`, words that take each value with
    probability at most `κ`, any lengths `lims` of `T` (at least one position), `c ≥ 1` pins,
    and every forger that receives the commitments, `s >> 204` of every scalar and the values
    of all the items other than the vault's scalar items, makes at most `Q` queries, and wins
    when the lock accepts its witness items for some co-signature key and some signature
    checks. -/
theorem favilla_key_lock_at_rest_joint (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ}
    (hc : 0 < c) (hh : 0 < lims.length)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I E C)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMade (favillaLockKey Lw cells ck mnemonic) keyLeak (favillaAccepts lims c)
        adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  (lockAdvantageMade_le (favillaLockKey Lw cells ck mnemonic) keyLeak _ (segwitExt hE0)
    (favilla_hext hE0 hE Lw cells ck mnemonic lims hc hh) adv).trans
    (favilla_key_at_rest_joint hE Lw hm cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q
      (Forger.within_map _ adv hQ))

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest against its lock script, given that it returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`. The lock is the KEY's
    (`lims` of level 80 or 88, `c = 4` pins), or any with at least one position and `c ≥ 1`
    pins; the forger is that of `favilla_key_lock_at_rest_joint`. -/
theorem favilla_key_lock_at_rest (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ} (hc : 0 < c)
    (hh : 0 < lims.length)
    (adv : (Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I 79 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMade (favillaLockKey (2 ^ 247 - 1) cells ck mnemonic) keyLeak
        (favillaAccepts lims c) adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) :=
  (lockAdvantageGivenMade_le (favillaLockKey (2 ^ 247 - 1) cells ck mnemonic) keyLeak _
    (segwitExt (by norm_num)) (favilla_hext (by norm_num) (by norm_num) _ cells ck mnemonic
      lims hc hh) adv).trans
    (favilla_key_at_rest cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q
      (Forger.within_map _ adv hQ))

end key

end Introspection.PQSB
