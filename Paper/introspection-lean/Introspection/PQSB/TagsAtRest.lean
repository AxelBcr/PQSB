import Introspection.PQSB.TagsPool
import Introspection.PQSB.LockReal

/-! The lock with tags at rest against its lock script (`Script.tagsLock`, `qsb2/p2wsh_tags.py`,
    the lock a new SegWit vault gets).

    The game of `segwit_lock_at_rest_any` (`LockAtRestPool.lean`): the key of
    `segwit_at_rest`, the forger outputs witness items after at most `Q` queries and wins when
    the lock with tags accepts them for some signature checks that obey Core's key rule
    (`tagsAcceptsKeys`, `Script.KeyLen`).

    * `tags_lock_at_rest`: the builder run again while two commitments are equal, at most
      `N + 1 ≥ 2` runs: at most `(Q + 1)·2^-152`.
    * `tags_lock_at_rest_real`: the builder run again until its commitments are pairwise
      distinct, no cap: at most `(Q + 1)·2^-152`.

    For `4 ≤ E ≤ 126` commitments (`segwit_at_rest_wide`: the 113 and 82 of `LEVELS`, every
    pool that the builder accepts at `D = 59`), cells whose free parts hold at least `2^200`
    scalars, any ordinary key `pub`, a layout with `L.Ok` (`L422_ok`, `L224_ok`, `L424_ok`),
    `h` lengths `lims`, at least one position and `h + c ≤ E`.

    The bridge. The lock with pins has a one-event bridge (`Script.segwit_opening`: the first
    pin's index fetch fails if the first variable `OP_ROLL` missed the pool). The lock with tags
    has none: its first variable `OP_ROLL` takes a tag's commitment, and a miss shifts the later
    fixed depths without failing at once. So the bridge is the whole selection argument
    (`Script.tags_opening`, from `Script.tags_impl`), which needs Core's key rule: there is no
    form of these theorems for every signature check, as `segwit_lock_at_rest` has for the lock
    with pins. The reduction reads the first position's opening (item 2) at the entry that the
    rule, replayed on the witness numbers, takes for it (`tagsExt`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- The lock with tags accepts the witness items `w` under `H` for some signature checks that
    obey Core's key rule. -/
def tagsAcceptsKeys {E : ℕ} (pub : Bytes) (lims : List ℕ) (L : Script.TagLayout)
    (H : Point → Answer) (p : Fin E → Bytes) (w : Script.Stack) : Prop :=
  ∃ sigOk msOk, Script.KeyLen sigOk ∧
    Script.AcceptsWitness ⟨H, sigOk, msOk⟩ (Script.tagsLock p pub lims L) w

/-- The opening that the first position checks: the entry that the replayed rule takes for it,
    depth 0, opening item 2. -/
def tagsExt {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (w : Script.Stack) :
    (Fin 1 → Sel E) × (Fin 1 → Bytes) :=
  (fun _ => ((Script.tagsEntries E L w).getD 0 ⟨0, hE⟩, 0), fun _ => w.getD 2 Script.empty)

/-- A stack that the lock with tags accepts under `Hs`, for signature checks that obey Core's
    key rule, holds a valid opening (`tagsExt`) in any chain on `segwitLen` whose two links are
    HASH160 under `Hs`. -/
theorem tags_valid_keys {X : Type} {E : ℕ} (hE0 : 0 < E) (hE : E ≤ 126)
    (enc' : Fin E → ℕ → Bytes → X) (G : X → Answer) (Hs : Point → Answer)
    (hwalk : ∀ e b, walk enc' (dec segwitTag) G e 0 2 b = Script.hash160 Hs b)
    (pub : Bytes) (lims : List ℕ) (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h)
    (hh0 : 0 < L.h) (hn : L.h + L.c ≤ E) (p : Fin E → Bytes) (hp : ∀ e, (p e).val.length = 20)
    (w : Script.Stack) (hw : tagsAcceptsKeys pub lims L Hs p w) :
    Chain.Valid segwitLen enc' (dec segwitTag) G p (tagsExt hE0 L w).1 (tagsExt hE0 L w).2 := by
  obtain ⟨sigOk, msOk, hkey, hacc⟩ := hw
  obtain ⟨e, he, h2⟩ := Script.tags_opening ⟨Hs, sigOk, msOk⟩ hkey p hp pub lims L hL hh hh0 hn
    (lt_of_le_of_lt (show E + 5 * L.h + L.c + 2 ≤ 900 by omega) (by norm_num)) w hacc
  have he' : (Script.tagsEntries E L w).getD 0 ⟨0, hE0⟩ = e := by
    rw [List.getD_eq_getElem?_getD, he, Option.getD_some]
  intro i
  simp only [tagsExt, he']
  refine ⟨by simp [segwitLen], ?_⟩
  rw [show segwitLen e - 0 = 2 from rfl, hwalk]
  exact h2

theorem tags_hext_keys {E : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (pub : Bytes)
    (lims : List ℕ) (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h)
    (hh0 : 0 < L.h) (hn : L.h + L.c ≤ E) (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (hk : k ∈ support ((segwitChain Lw aux).keygen H))
    (w : Script.Stack) (hw : tagsAcceptsKeys pub lims L H ((segwitChain Lw aux).pk k) w) :
    (segwitChain Lw aux).verify H ((segwitChain Lw aux).pk k)
      (tagsExt (E := E) (by omega) L w).1 (tagsExt (E := E) (by omega) L w).2 = true := by
  simp only [Chain.scheme, Bool.true_and, decide_eq_true_eq]
  exact tags_valid_keys (by omega) hE _ H H (walk_segwit H) pub lims L hL hh hh0 hn _
    (segwitChain_pk_length Lw aux H hk) w hw

/-- **The lock with tags at rest against its lock script**: about 152 bits.

    The game of `segwit_lock_at_rest_any` for `Script.tagsLock` (`segwit_at_rest`'s key, the
    builder run again while two commitments are equal, at most `N + 1 ≥ 2` runs; a forger that
    outputs witness items after at most `Q` queries), won when the lock accepts them for some
    signature checks that obey Core's key rule. For `4 ≤ E ≤ 126` commitments, any cell order
    `aux`, cells whose free parts hold at least `2^200` scalars, any ordinary key `pub`, a
    layout with `L.Ok`, `h` lengths `lims`, at least one position and `h + c ≤ E`, the forger
    wins with probability at most `(Q + 1)·2^-152`. -/
theorem tags_lock_at_rest {E N : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (pub : Bytes) (lims : List ℕ)
    (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h) (hh0 : 0 < L.h)
    (hn : L.h + L.c ≤ E) (adv : (Fin E → Bytes) → ProbComp (Forger Point)) (Q : ℕ)
    (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantage (segwitScheme Lw aux N) (tagsAcceptsKeys pub lims L) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (lockAdvantage_le (segwitScheme Lw aux N) _ (tagsExt (E := E) (by omega) L)
    (fun H k hk => tags_hext_keys hE4 hE Lw aux pub lims L hL hh hh0 hn H k
      (mem_support_retry hk)) adv).trans ?_
  exact segwit_at_rest_wide hE4 hE Lw hm aux _ _ Nat.one_pos (by norm_num) hN _ Q
    (Forger.within_map _ adv hQ)

/-- **The lock with tags at rest against its lock script, real builder**: about 152 bits. The
    game of `tags_lock_at_rest` against the builder run again until its commitments are
    pairwise distinct (no cap; its law is the supremum over the fuel, a run that never stops
    gives no win), with the same hypotheses without the cap: at most `(Q + 1)·2^-152`. -/
theorem tags_lock_at_rest_real {E : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (pub : Bytes) (lims : List ℕ)
    (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h) (hh0 : 0 < L.h)
    (hn : L.h + L.c ≤ E) (adv : (Fin E → Bytes) → ProbComp (Forger Point)) (Q : ℕ)
    (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageReal (segwitChain Lw aux)
        (Unbounded.rerunFuel (segwitChain Lw aux) fun p => decide (Function.Injective p))
        (tagsAcceptsKeys pub lims L) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (lockAdvantageReal_le (segwitChain Lw aux) _ _ (tagsExt (E := E) (by omega) L)
    (fun _ H k hk => tags_hext_keys hE4 hE Lw aux pub lims L hL hh hh0 hn H k
      (mem_support_untilOk hk)) adv).trans ?_
  refine Unbounded.advantageReal_rerun_le (segwitChain Lw aux) _
    (fun p => decide (Function.Injective p)) 1 fun N hN => ?_
  exact segwit_at_rest_wide hE4 hE Lw hm aux _ _ Nat.one_pos (by norm_num) hN _ Q
    (Forger.within_map _ adv hQ)

end Introspection.PQSB
