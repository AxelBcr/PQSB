import Introspection.PQSB.ScriptPool
import Introspection.PQSB.LockReal

/-! PQSB-segwit at rest against its lock script for any number of pins, the lock without pins
    included (`p2wsh.script_of`, the first mainnet spend `aa73b48`, `c = 0`, `n = 90`).

    `segwit_lock_at_rest` and `segwit_lock_at_rest_real` need `c ≥ 1`: their bridge
    (`Script.segwit_opening`) uses the first pin. Here the bridge is the pool rule at every
    position (`Script.segwit_opening_any`, from `Script.segwit_pool`), which holds for signature
    checks that are false under a key that is not 33 or 65 bytes long, as Bitcoin Core's are
    (`Script.KeyLen`, checked against Core v32.1 in `ScriptPoolBasic.lean`). The forger wins
    when the lock accepts its stack for some such signature checks (`segwitAcceptsKeys`).

    * `segwit_lock_at_rest_any`: `segwit_at_rest`'s key, at most `N + 1` runs: at most
      `(Q + 1)·2^-152`.
    * `segwit_lock_at_rest_any_real`: the builder run again until its commitments are pairwise
      distinct, no cap: at most `(Q + 1)·2^-152`.

    For `4 ≤ E ≤ 110` commitments, at least one position, `c ≤ h` pins and `h + c ≤ E`, the
    bound of `segwit_lock_at_rest`, unchanged: the reduction reads the first position's opening
    from the stack (`segwitExt`), as there. The other hypotheses are those of
    `segwit_lock_at_rest(_real)`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- The PQSB-segwit lock accepts the witness items `w` under `H` for some signature checks that
    obey Core's key rule (`Script.KeyLen`). -/
def segwitAcceptsKeys {E : ℕ} (pub : Bytes) (lims : List ℕ) (c : ℕ) (H : Point → Answer)
    (p : Fin E → Bytes) (w : Script.Stack) : Prop :=
  ∃ sigOk msOk, Script.KeyLen sigOk ∧
    Script.AcceptsWitness ⟨H, sigOk, msOk⟩ (Script.segwitLock p pub lims c) w

/-- `segwit_valid` for any number `c ≤ h` of pins: a stack that the lock accepts under `Hs`,
    for signature checks that obey Core's key rule, holds a valid opening (`segwitExt`) in any
    chain on `segwitLen` whose two links are HASH160 under `Hs`. Every commitment must have 20
    bytes. -/
theorem segwit_valid_keys {X : Type} {E : ℕ} (hE0 : 0 < E) (hE : E ≤ 110)
    (enc' : Fin E → ℕ → Bytes → X) (G : X → Answer) (Hs : Point → Answer)
    (hwalk : ∀ e b, walk enc' (dec segwitTag) G e 0 2 b = Script.hash160 Hs b)
    (pub : Bytes) (lims : List ℕ) {c : ℕ} (hh : 0 < lims.length) (hc : c ≤ lims.length)
    (hn : lims.length + c ≤ E) (p : Fin E → Bytes) (hp : ∀ e, (p e).val.length = 20)
    (w : Script.Stack) (hw : segwitAcceptsKeys pub lims c Hs p w) :
    Chain.Valid segwitLen enc' (dec segwitTag) G p (segwitExt hE0 w).1 (segwitExt hE0 w).2 := by
  obtain ⟨sigOk, msOk, hkey, x, hrun, -⟩ := hw
  obtain ⟨e, w0, w1, w2, r, rfl, hd, hh⟩ := Script.segwit_opening_any ⟨Hs, sigOk, msOk⟩ hkey p
    hp pub lims hh hc hn (lt_of_le_of_lt (show E + 3 * lims.length + 1 ≤ 441 by omega)
      (by norm_num)) w hrun
  have he : ((Script.decode w0).getD 0).toNat = e := by simp [hd]
  simp only [segwitExt, he, e.isLt, ↓reduceDIte, Fin.eta]
  intro i
  refine ⟨by simp [segwitLen], ?_⟩
  rw [show segwitLen e - 0 = 2 from rfl, hwalk]
  exact hh

theorem segwit_hext_keys {E : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (pub : Bytes)
    (lims : List ℕ) {c : ℕ} (hh : 0 < lims.length) (hc : c ≤ lims.length)
    (hn : lims.length + c ≤ E) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes))
    (hk : k ∈ support ((segwitChain Lw aux).keygen H)) (w : Script.Stack)
    (hw : segwitAcceptsKeys pub lims c H ((segwitChain Lw aux).pk k) w) :
    (segwitChain Lw aux).verify H ((segwitChain Lw aux).pk k)
      (segwitExt (E := E) (by omega) w).1 (segwitExt (E := E) (by omega) w).2 = true := by
  simp only [Chain.scheme, Bool.true_and, decide_eq_true_eq]
  exact segwit_valid_keys (by omega) hE _ H H (walk_segwit H) pub lims hh hc hn _
    (segwitChain_pk_length Lw aux H hk) w hw

/-- **PQSB-segwit at rest against its lock script, any number of pins**: about 152 bits.

    The game of `segwit_lock_at_rest` (`segwit_at_rest`'s key, the builder run again while two
    commitments are equal, at most `N + 1 ≥ 2` runs; a forger that outputs witness items after
    at most `Q` queries), won when `Script.segwitLock` accepts them for some signature checks
    that obey Core's key rule. For `4 ≤ E ≤ 110` commitments, any cell order `aux`, cells whose
    free parts hold at least `2^200` scalars, any ordinary key `pub`, any lengths `lims` of `T`
    (at least one position) and `c` pins with `c ≤ h` and `h + c ≤ E` (`c = 0` allowed), the
    forger wins with probability at most `(Q + 1)·2^-152`. -/
theorem segwit_lock_at_rest_any {E N c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (pub : Bytes) (lims : List ℕ)
    (hh : 0 < lims.length) (hc : c ≤ lims.length) (hn : lims.length + c ≤ E)
    (adv : (Fin E → Bytes) → ProbComp (Forger Point)) (Q : ℕ)
    (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantage (segwitScheme Lw aux N) (segwitAcceptsKeys pub lims c) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (lockAdvantage_le (segwitScheme Lw aux N) _ (segwitExt (E := E) (by omega))
    (fun H k hk => segwit_hext_keys hE4 hE Lw aux pub lims hh hc hn H k (mem_support_retry hk))
    adv).trans ?_
  exact segwit_at_rest hE4 hE Lw hm aux _ _ Nat.one_pos (by norm_num) hN _ Q
    (Forger.within_map _ adv hQ)

/-- **PQSB-segwit at rest against its lock script, any number of pins, real builder**: about
    152 bits. The game of `segwit_lock_at_rest_any` against the builder of
    `segwit_lock_at_rest_real` (run again until its commitments are pairwise distinct, no cap;
    its law is the supremum over the fuel, a run that never stops gives no win), with the same
    hypotheses without the cap: at most `(Q + 1)·2^-152`. -/
theorem segwit_lock_at_rest_any_real {E c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (pub : Bytes) (lims : List ℕ)
    (hh : 0 < lims.length) (hc : c ≤ lims.length) (hn : lims.length + c ≤ E)
    (adv : (Fin E → Bytes) → ProbComp (Forger Point)) (Q : ℕ)
    (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageReal (segwitChain Lw aux)
        (Unbounded.rerunFuel (segwitChain Lw aux) fun p => decide (Function.Injective p))
        (segwitAcceptsKeys pub lims c) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (lockAdvantageReal_le (segwitChain Lw aux) _ _ (segwitExt (E := E) (by omega))
    (fun _ H k hk => segwit_hext_keys hE4 hE Lw aux pub lims hh hc hn H k
      (mem_support_untilOk hk)) adv).trans ?_
  refine Unbounded.advantageReal_rerun_le (segwitChain Lw aux) _
    (fun p => decide (Function.Injective p)) 1 fun N hN => ?_
  exact segwit_at_rest hE4 hE Lw hm aux _ _ Nat.one_pos (by norm_num) hN _ Q
    (Forger.within_map _ adv hQ)

end Introspection.PQSB
