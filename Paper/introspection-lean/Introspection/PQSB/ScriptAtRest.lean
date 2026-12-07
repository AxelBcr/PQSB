import Introspection.PQSB.ScriptBridge
import Introspection.PQSB.AtRest

/-! Security at rest against the lock scripts themselves.

    The game of `legacy_at_rest` and `segwit_at_rest` is `mUF` of the chain scheme: the forger
    outputs selections and openings, which `Chain.Valid` checks. Here the forger outputs what a
    spender outputs: the stack for the lock script (the witness items of PQSB-segwit, the items
    that the scriptSig of PQSB-legacy leaves), top first, after at most `Q` queries to the oracle
    (`Forger`). It wins when the real lock script (`Script.segwitLock`, `Script.legacyLock`)
    accepts that stack under the same oracle for some signature checks `sigOk`, `msOk`: any
    transaction, any co-signature, even a forger that knows the ordinary key
    (`lockAdvantage`, `segwitAccepts`, `legacyAccepts`).

    `Q` counts every hash that the forger evaluates before the lock runs. For PQSB-legacy this
    includes the hash opcodes of its scriptSig: the scriptSig of a bare scriptPubKey need not be
    push-only (`SCRIPT_VERIFY_SIGPUSHONLY` is policy, and the push-only rule of P2SH does not
    apply), so it may run hash opcodes before the lock; these are queries of the forger,
    counted in `Q` (at most 201 of them, the operation limit of a script).

    * `segwit_lock_at_rest`: PQSB-segwit with at least one pin and one position, as in
      `segwit_at_rest`: at most `(Q + 1)·2^-152`.
    * `legacy_lock_at_rest`: PQSB-legacy, as in `legacy_at_rest`: at most `(Q + 1)·2^-150`.

    Proof. The reduction (`Forger.toTree`) makes the forger's queries and outputs the opening
    that the bridge lemmas find in its stack (`segwitExt`, `legacyExt`), read from the stack
    without a query. `Q` is unchanged: the script's own hash evaluations are verification, as
    `Chain.Valid` is in `mUF` (`lockAdvantage_le`), and there is no signing query. A stack that
    the lock accepts holds a valid opening (`Script.segwit_opening`, `Script.legacy_opening`),
    so a win of the forger is a win of the reduction, and the bounds of `AtRest.lean` at
    `t = 1` apply.

    The forger, the game and `lockAdvantage_le` are generic in the points `X` of the oracle,
    for the Favilla KEY, whose oracle also answers the key derivation
    (`PQSB/FavillaKeyLock.lean`); `segwit_valid` is the bridge for any chain on `segwitLen`
    whose two links are HASH160.

    Not modelled: what `ScriptBasic.lean` leaves out (Core's stack, operation and size limits,
    the DER rule, all of which only make the real script fail more often); the selection
    argument for the other positions of PQSB-segwit and the other repetitions of PQSB-legacy,
    which the one opening does not need. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- A forger at rest: queries to the oracle on the points `X`, then a stack for the lock
    script, top first. -/
inductive Forger (X : Type)
  | done (w : Script.Stack)
  | query (x : X) (next : Answer → Forger X)

namespace Forger
variable {X : Type}

/-- The stack that the forger outputs under the oracle `H`. -/
def out (H : X → Answer) : Forger X → Script.Stack
  | .done w => w
  | .query x next => (next (H x)).out H

/-- At most `q` queries on every path. -/
inductive Within : Forger X → ℕ → Prop
  | done (w : Script.Stack) (q : ℕ) : Within (.done w) q
  | query (x : X) (next : Answer → Forger X) (q : ℕ) :
      (∀ v, Within (next v) q) → Within (.query x next) (q + 1)

/-- The forger as an adversary of `mUF` that outputs `ext` of its stack. -/
def toTree {N S : Type} {t : ℕ} (ext : Script.Stack → (Fin t → N) × (Fin t → S)) :
    Forger X → Tree X Answer N S t
  | .done w => .done (ext w).1 (ext w).2
  | .query x next => .query x fun v => (next v).toTree ext

theorem within_toTree {N S : Type} {t : ℕ} (ext : Script.Stack → (Fin t → N) × (Fin t → S))
    {f : Forger X} {Q : ℕ} (h : f.Within Q) : (f.toTree ext).Within Q := by
  induction h with
  | done w q => exact Tree.Within.done _ _ q
  | query x next q _ ih => exact Tree.Within.query x _ q ih

/-- The reduction of a forger that makes at most `Q` queries makes at most `Q` queries. -/
theorem within_map {P N S : Type} {t : ℕ} (ext : Script.Stack → (Fin t → N) × (Fin t → S))
    (adv : P → ProbComp (Forger X)) {Q : ℕ} (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    ∀ p, ∀ a ∈ support (Forger.toTree ext <$> adv p), a.Within Q := fun p a ha => by
  rw [support_map, Set.mem_image] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  exact within_toTree _ (hQ p f hf)

theorem run_toTree {K P N S : Type} {t : ℕ} (sch : Scheme X Answer K P N S t)
    (H : X → Answer) (k : K) (ext : Script.Stack → (Fin t → N) × (Fin t → S)) (f : Forger X)
    (τ : Requests N S t) :
    run sch H k (f.toTree ext) τ = some ((ext (f.out H)).1, (ext (f.out H)).2, τ) := by
  induction f with
  | done w => rfl
  | query x next ih => exact ih (H x)

end Forger

/-- The probability that the forger wins at rest against the lock: the oracle, the key of
    `sch`, the forger's stack from the public key, accepted by the lock (`Accepts`). -/
noncomputable def lockAdvantage {X K P N S : Type} {t : ℕ} [Fintype X] [DecidableEq X]
    (sch : Scheme X Answer K P N S t) (Accepts : (X → Answer) → P → Script.Stack → Prop)
    (adv : P → ProbComp (Forger X)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → Answer); let k ← sch.keygen H; let f ← adv (sch.pk k)}[
    Accepts H (sch.pk k) (f.out H)]

/-- A stack that the lock accepts gives, through `ext`, a pair that `sch` verifies: the
    forger's win is a win of `Forger.toTree ext` in `mUF`, with the same queries. -/
theorem lockAdvantage_le {X K P N S : Type} {t : ℕ} [Fintype X] [DecidableEq X]
    (sch : Scheme X Answer K P N S t) (Accepts : (X → Answer) → P → Script.Stack → Prop)
    (ext : Script.Stack → (Fin t → N) × (Fin t → S))
    (hext : ∀ H, ∀ k ∈ support (sch.keygen H), ∀ w, Accepts H (sch.pk k) w →
      sch.verify H (sch.pk k) (ext w).1 (ext w).2 = true)
    (adv : P → ProbComp (Forger X)) :
    lockAdvantage sch Accepts adv ≤ advantage sch (fun p => Forger.toTree ext <$> adv p) := by
  simp only [lockAdvantage, advantage, experiment, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun k hk => ?_
  refine prEvent_mono _ _ _ fun f hf => ?_
  refine ⟨_, _, _, Forger.run_toTree sch H k ext f Requests.empty, hext H k hk _ hf, ?_⟩
  rw [sch.mall_empty]
  exact Set.notMem_empty _

/-- The support of `retry` lies in that of one draw. -/
theorem mem_support_retry {K : Type} {T : ℕ} {kg : ProbComp K} {acc : K → Bool} {k : K}
    (h : k ∈ support (retry T kg acc)) : k ∈ support kg := by
  induction T with
  | zero => exact h
  | succ T ih =>
    simp only [retry, mem_support_bind_iff] at h
    obtain ⟨k0, hk0, h⟩ := h
    split_ifs at h
    · rw [mem_support_pure_iff] at h
      exact h ▸ hk0
    · exact ih h

/-! ## PQSB-segwit -/

/-- The PQSB-segwit lock accepts the witness items `w` under `H` for some signature checks. -/
def segwitAccepts {E : ℕ} (pub : Bytes) (lims : List ℕ) (c : ℕ) (H : Point → Answer)
    (p : Fin E → Bytes) (w : Script.Stack) : Prop :=
  ∃ sigOk msOk, Script.AcceptsWitness ⟨H, sigOk, msOk⟩ (Script.segwitLock p pub lims c) w

/-- A PQSB-segwit chain is HASH160 of its secret. -/
theorem walk_segwit {E : ℕ} (H : Point → Answer) (e : Fin E) (b : Bytes) :
    walk (enc segwitTag) (dec segwitTag) H e 0 2 b = Script.hash160 H b := by
  simp [walk, enc, dec, segwitTag, Script.hash160, Script.ripemd160, Script.sha256]

/-- The opening that the first position checks: entry `w0`, depth 0, opening `w2`. -/
def segwitExt {E : ℕ} (hE : 0 < E) : Script.Stack → (Fin 1 → Sel E) × (Fin 1 → Bytes)
  | w0 :: _ :: w2 :: _ =>
    let m := ((Script.decode w0).getD 0).toNat
    (fun _ => (if h : m < E then ⟨m, h⟩ else ⟨0, hE⟩, 0), fun _ => w2)
  | _ => (fun _ => (⟨0, hE⟩, 0), fun _ => Script.empty)

/-- A stack that the PQSB-segwit lock accepts under the hash functions `Hs` holds a valid
    opening (`segwitExt`) in any chain on `segwitLen` whose two links are HASH160 under `Hs`
    (`hwalk`): the chain of `segwit_at_rest`, or that of the Favilla KEY, whose oracle `G` has
    more points. The last commitment must have 20 bytes. -/
theorem segwit_valid {X : Type} {E : ℕ} (hE0 : 0 < E) (hE : E ≤ 110)
    (enc' : Fin E → ℕ → Bytes → X) (G : X → Answer) (Hs : Point → Answer)
    (hwalk : ∀ e b, walk enc' (dec segwitTag) G e 0 2 b = Script.hash160 Hs b)
    (pub : Bytes) (lims : List ℕ) {c : ℕ} (hc : 0 < c) (hh : 0 < lims.length)
    (p : Fin E → Bytes) (hp : (p ⟨E - 1, by omega⟩).val.length = 20) (w : Script.Stack)
    (hw : segwitAccepts pub lims c Hs p w) :
    Chain.Valid segwitLen enc' (dec segwitTag) G p (segwitExt hE0 w).1 (segwitExt hE0 w).2 := by
  obtain ⟨sigOk, msOk, x, hrun, -⟩ := hw
  obtain ⟨e, w0, w1, w2, r, rfl, hd, hh⟩ := Script.segwit_opening ⟨Hs, sigOk, msOk⟩ _ pub lims hc
    hh hE0 (by norm_num; omega) (by omega) w hrun
  have he : ((Script.decode w0).getD 0).toNat = e := by simp [hd]
  simp only [segwitExt, he, e.isLt, ↓reduceDIte, Fin.eta]
  intro i
  refine ⟨by simp [segwitLen], ?_⟩
  rw [show segwitLen e - 0 = 2 from rfl, hwalk]
  exact hh

/-- `segwit_at_rest`'s chain scheme with one opening, any request allowed, every selection
    admissible, before the reruns. -/
noncomputable abbrev segwitChain {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) :=
  Chain.scheme segwitLen (enc segwitTag) (dec segwitTag) (Redraw.oneShot aux (segwitF Lw))
    (t := 1) (fun _ _ _ => true) (fun _ => true) Nat.one_pos

/-- `segwit_at_rest`'s scheme with one opening: `segwitChain` run again while two commitments
    are equal, at most `N + 1` runs. -/
noncomputable abbrev segwitScheme {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) :=
  (segwitChain Lw aux).withRetry (fun p => decide (Function.Injective p)) N

/-- Every commitment of a key of `segwitChain` has 20 bytes. -/
theorem segwitChain_pk_length {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (H : Point → Answer)
    {k : (Fin E → Bytes) × (Fin E → Bytes)}
    (hk : k ∈ support ((segwitChain Lw aux).keygen H)) (e : Fin E) :
    ((segwitChain Lw aux).pk k e).val.length = 20 := by
  simp only [Chain.scheme, mem_support_bind_iff, mem_support_pure_iff] at hk
  obtain ⟨x, -, rfl⟩ := hk
  show (walk (enc segwitTag) (dec segwitTag) H e 0 2 (x e)).val.length = 20
  rw [walk_segwit]
  exact length_read_of_ne (by decide) _

/-- Every commitment of a PQSB-segwit key has 20 bytes. -/
theorem segwit_pk_length {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (H : Point → Answer)
    {k : (Fin E → Bytes) × (Fin E → Bytes)}
    (hk : k ∈ support ((segwitScheme Lw aux N).keygen H)) (e : Fin E) :
    ((segwitScheme Lw aux N).pk k e).val.length = 20 :=
  segwitChain_pk_length Lw aux H (mem_support_retry hk) e

theorem segwit_hext {E : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (pub : Bytes) (lims : List ℕ) {c : ℕ}
    (hc : 0 < c) (hh : 0 < lims.length) (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (hk : k ∈ support ((segwitChain Lw aux).keygen H))
    (w : Script.Stack) (hw : segwitAccepts pub lims c H ((segwitChain Lw aux).pk k) w) :
    (segwitChain Lw aux).verify H ((segwitChain Lw aux).pk k)
      (segwitExt (E := E) (by omega) w).1 (segwitExt (E := E) (by omega) w).2 = true := by
  simp only [Chain.scheme, Bool.true_and, decide_eq_true_eq]
  exact segwit_valid (by omega) hE _ H H (walk_segwit H) pub lims hc hh _
    (segwitChain_pk_length Lw aux H hk _) w hw

/-- PQSB-segwit at rest against its lock script: about 152 bits.

    The game is `segwit_at_rest`'s key (the builder run again while two commitments are equal,
    at most `N + 1 ≥ 2` runs) with a forger that outputs witness items after at most `Q`
    queries and wins when `Script.segwitLock` accepts them for some signature checks. For
    `4 ≤ E ≤ 110` commitments, any cell order `aux`, cells whose free parts hold at least
    `2^200` scalars, any ordinary key `pub`, any lengths `lims` of `T` (at least one position)
    and `c ≥ 1` pins, the forger wins with probability at most `(Q + 1)·2^-152`. -/
theorem segwit_lock_at_rest {E N c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (pub : Bytes) (lims : List ℕ)
    (hc : 0 < c) (hh : 0 < lims.length) (adv : (Fin E → Bytes) → ProbComp (Forger Point))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantage (segwitScheme Lw aux N) (segwitAccepts pub lims c) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (lockAdvantage_le (segwitScheme Lw aux N) _ (segwitExt (E := E) (by omega))
    (fun H k hk => segwit_hext hE4 hE Lw aux pub lims hc hh H k (mem_support_retry hk))
    adv).trans ?_
  refine segwit_at_rest hE4 hE Lw hm aux _ _ Nat.one_pos (by norm_num) hN _ Q fun p a ha => ?_
  rw [support_map, Set.mem_image] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  exact Forger.within_toTree _ (hQ p f hf)

/-! ## PQSB-legacy -/

/-- The PQSB-legacy lock accepts the stack `w` under `H` for some signature checks. -/
def legacyAccepts (L : Script.Legacy) (pub : Bytes) (J : Fin L.K → Bytes) (H : Point → Answer)
    (p : Fin (L.S + L.K) → Bytes) (w : Script.Stack) : Prop :=
  ∃ sigOk msOk, Script.AcceptsBare ⟨H, sigOk, msOk⟩ (Script.legacyLock L pub J p) w

theorem Script.Legacy.pos (L : Script.Legacy) (h : 0 < L.N 0) : 0 < L.S + L.K := by
  unfold Script.Legacy.S
  omega

/-- The opening that repetition 0 checks: scalar `min(mi, N0 - 1)` of vector 0, depth 0,
    opening `σ`. -/
def legacyExt (L : Script.Legacy) (h : 0 < L.N 0) :
    Script.Stack → (Fin 1 → Sel (L.S + L.K)) × (Fin 1 → Bytes)
  | _ :: _ :: _ :: _ :: σ :: mi :: _ =>
    let m := (min ((Script.decode mi).getD 0) ((L.N 0 - 1 : ℕ) : ℤ)).toNat
    (fun _ => (if h' : m < L.S + L.K then ⟨m, h'⟩ else ⟨0, L.pos h⟩, 0), fun _ => σ)
  | _ => (fun _ => (⟨0, L.pos h⟩, 0), fun _ => Script.empty)

/-- `legacy_at_rest`'s scheme with one opening, any request allowed, every selection
    admissible. -/
noncomputable abbrev legacyScheme {A : Type} (L : Script.Legacy) (N : ℕ) (Lw : ℕ)
    (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) :=
  Redraw.deployed (T := N) (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
    (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell) (t := 1) (fun _ _ _ => true)
    (fun _ => true) Nat.one_pos

theorem legacy_hext {A : Type} (L : Script.Legacy) (hSK : L.S + L.K ≤ 400) (h0 : 0 < L.N 0)
    (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes) (J : Fin L.K → Bytes)
    (H : Point → Answer) (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes))
    (w : Script.Stack)
    (hw : legacyAccepts L pub J H ((legacyScheme L N Lw n aux cell).pk k) w) :
    (legacyScheme L N Lw n aux cell).verify H ((legacyScheme L N Lw n aux cell).pk k)
      (legacyExt L h0 w).1 (legacyExt L h0 w).2 = true := by
  obtain ⟨sigOk, msOk, x, s, hrun, -⟩ := hw
  have hS : L.N 0 ≤ L.S := by unfold Script.Legacy.S; omega
  obtain ⟨c, a, t, b, σ, mi, r, z, j, rfl, hz, hj, hs⟩ := Script.legacy_opening
    ⟨H, sigOk, msOk⟩ L.items (L.D 0) pub _ h0 (by norm_num; omega) _ w hrun
  have hm : (min ((Script.decode mi).getD 0) ((L.N 0 - 1 : ℕ) : ℤ)).toNat = j := by
    rw [hz, Option.getD_some, ← hj]
    simp
  have hjS : (j : ℕ) < L.S + L.K := by omega
  have hjS' : (j : ℕ) < L.S := by omega
  simp only [legacyExt, hm, hjS, ↓reduceDIte, Redraw.deployed, Chain.scheme, Bool.true_and,
    decide_eq_true_eq]
  intro i
  refine ⟨by simp [legacyLen, hjS'], ?_⟩
  have hl : legacyLen L.S L.K ⟨j, hjS⟩ - 0 = 1 := by simp [legacyLen, hjS']
  rw [hl]
  refine Eq.trans ?_ hs
  simp [walk, enc, dec, legacyTag, hjS', Script.sha1]

/-- PQSB-legacy at rest against its lock script: about 150 bits.

    The game is `legacy_at_rest`'s key (each secret drawn again while its commitment repeats
    an earlier one or reads as strict DER, at most `N + 1` draws, `N ≥ 7`) with a forger that
    outputs the stack for the bare scriptPubKey after at most `Q` queries (the hash opcodes of
    a scriptSig that runs them included) and wins when `Script.legacyLock` accepts it for some
    signature checks. For a layout `L` with `9 ≤ S + K ≤ 400` entries and at least one scalar
    in vector 0, any cells whose free parts hold at least `2^200` scalars, any co-signature key
    `pub` and dummy signatures `J`, the forger wins with probability at most
    `(Q + 1)·2^-150`. -/
theorem legacy_lock_at_rest {A : Type} {N : ℕ} (L : Script.Legacy) (hSK : L.S + L.K ≤ 400)
    (hSK9 : 9 ≤ L.S + L.K) (h0 : 0 < L.N 0) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (hN : 7 ≤ N) (pub : Bytes)
    (J : Fin L.K → Bytes) (adv : (Fin (L.S + L.K) → Bytes) → ProbComp (Forger Point))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantage (legacyScheme L N Lw n aux cell) (legacyAccepts L pub J) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ := by
  refine (lockAdvantage_le _ _ (legacyExt L h0)
    (fun H k _ w hw => legacy_hext L hSK h0 N Lw n aux cell pub J H k w hw) adv).trans ?_
  refine legacy_at_rest hSK hSK9 Lw n hm aux cell _ _ Nat.one_pos (by norm_num) hN _ Q
    fun p a ha => ?_
  rw [support_map, Set.mem_image] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  exact Forger.within_toTree _ (hQ p f hf)

end Introspection.PQSB
