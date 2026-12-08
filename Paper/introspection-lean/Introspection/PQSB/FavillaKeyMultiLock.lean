import Introspection.PQSB.FavillaKeyLock
import Introspection.PQSB.FavillaKeyMulti

/-! The Favilla KEY for several vaults of the same words at rest, against their lock scripts:
    a forger that outputs witness items that the lock of ANY of the `V` vaults accepts.
    This composes `PQSB/FavillaKeyMulti.lean` (the union over the vaults, the seed term paid
    once) with the opening that an accepting execution of the KEY's lock holds
    (`Script.segwit_opening`, through `segwit_valid`), as `PQSB/FavillaKeyLock.lean` does for
    one vault.

    Game. As in `PQSB/FavillaKeyLock.lean`: the oracle on `FavPoint`, the KEY's `V` vaults
    (`favillaLockKeyMulti`: one opening, any request allowed, every selection admissible), the
    forger receives the commitments of all the vaults and `keyLeak`, makes at most `Q` queries
    and outputs witness items. It wins (`favillaAcceptsMulti`) when the lock of some vault `a`
    (`lims a` of `T`, `c a` pins, built on the commitments `p (a·E₀ + i)` of that vault)
    accepts them for some co-signature key and some signature checks, and the KEY returns every
    vault (`lockAdvantageMadeAll`: every try succeeded, the commitments of each vault pairwise
    distinct, as `pqv_derive` checks them); the conditional form divides by the probability that
    the KEY returns every vault (`lockAdvantageGivenMadeAll`).

    * `favilla_key_multi_lock_at_rest_joint`: `Pr[win some lock ∧ every vault returned] ≤
      (Q + 2)·(κ + 2^-255) + V·(Q + 3)·2^-152 + V²·2^-147`, for `1 ≤ V ≤ 2^12` vaults of
      `1 ≤ E₀ ≤ 110` commitments (the hypotheses of `favilla_key_multi_at_rest_joint`; at least
      one position and one pin for each vault). The last term is the probability that two
      commitments are equal, as there (`PQSB/FavillaKeyMulti.lean`).
    * `favilla_key_multi_lock_at_rest`: the KEY as built (79 commitments in each vault,
      `L = 2^247 - 1`, 66 tries), given that it returns every vault: the bound times
      `(1 + V·2^-81)`.

    Proof. A stack that the lock of vault `a` accepts holds an opening `w2` of an entry of that
    vault at depth 0 (`segwit_valid`, read without a query). The reduction of
    `PQSB/FavillaKeyLock.lean` names the entry from the stack. Here the vault `a` is not in the
    stack, so the reduction (`Forger.toTreeWith finishTree`) makes the forger's queries, then
    two more that compute `HASH160(w2)` (`finishTree`), and opens the entry of the combined
    key whose commitment that is (`pickEntry`; `favilla_hfinMulti`). Its win is a win of
    `favillaKeyMulti_distinct_le_num` with `Q + 2` queries (`lockAdvantageMade_le_with`,
    `Forger.within_toTreeWith`). The cost of the union is the same as there: the seed term once
    (with `Q + 2`), the leak game on all the `V·E₀` chains linear in `V`. Returning every vault
    does not give distinct commitments across the vaults, which costs `collMulti N`
    (`lockAdvantageMadeAll_le_add`, `favillaKeyMulti_okNotInj_le`).

    Departures from `g0/src/pqv.c`, those of `PQSB/FavillaKeyMulti.lean` and
    `PQSB/FavillaKeyLock.lean` (one derivation for all the vaults, the vaults fixed before the
    game, one opening (the pool rule at every position, `Script.segwit_pool`, is not needed),
    the co-signature key `pub` is any bytes). In addition: the lock of vault `a` has its own
    `lims a` and `c a`, as the levels 80 and 88 have different lengths; the vaults share the
    model otherwise. The KEY of this file returns all the vaults or none; the one that returns
    each vault on its own is in `PQSB/FavillaKeyMultiPerVault.lean`, which uses
    `favilla_key_multi_lock_made_le` (the bound for all commitments pairwise distinct).

    Not modelled, in addition: spends of the vaults. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## A reduction that finishes with its own queries -/

section tree
variable {X N S : Type} {t : ℕ}

/-- The reduction of a forger that ends with the tree `fin w` for its stack `w`: the forger's
    queries, then those of `fin w`. -/
def Forger.toTreeWith (fin : Script.Stack → Tree X Answer N S t) : Forger X → Tree X Answer N S t
  | .done w => fin w
  | .query x next => .query x fun v => (next v).toTreeWith fin

/-- A tree with at most `q` queries on every path has at most `q'` for `q ≤ q'`. -/
theorem tree_within_mono {T : Tree X Answer N S t} :
    ∀ {q q' : ℕ}, T.Within q → q ≤ q' → T.Within q' := by
  induction T with
  | done n s => intro q q' _ _; exact Tree.Within.done n s q'
  | query x next ih =>
    intro q q' h hq
    cases h with
    | query _ _ q₀ hn =>
      obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
      exact Tree.Within.query x next q'' fun v => ih v (hn v) (by omega)
  | request i n next ih =>
    intro q q' h hq
    cases h with
    | request _ _ _ _ hn => exact Tree.Within.request i n next q' fun s => ih s (hn s) hq

/-- The reduction makes the queries of the forger, then at most `r` more. -/
theorem Forger.within_toTreeWith {fin : Script.Stack → Tree X Answer N S t} {r : ℕ}
    (hfin : ∀ w, (fin w).Within r) :
    ∀ {f : Forger X} {Q : ℕ}, f.Within Q → (f.toTreeWith fin).Within (Q + r) := by
  intro f
  induction f with
  | done w => intro Q _; exact tree_within_mono (hfin w) (by omega)
  | query x next ih =>
    intro Q h
    cases h with
    | query _ _ q hn =>
      have := Tree.Within.query x (fun v => (next v).toTreeWith fin) (q + r) fun v => ih v (hn v)
      rwa [show q + r + 1 = q + 1 + r by omega] at this

theorem Forger.run_toTreeWith {K P : Type} (sch : Scheme X Answer K P N S t) (H : X → Answer)
    (k : K) (fin : Script.Stack → Tree X Answer N S t) (f : Forger X)
    (τ : Requests N S t) :
    run sch H k (f.toTreeWith fin) τ = run sch H k (fin (f.out H)) τ := by
  induction f with
  | done w => rfl
  | query x next ih => exact ih (H x)

end tree

section reduction
variable {X W Λ : Type} {E t : ℕ} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- A stack that the lock accepts gives, through the finishing tree `fin`, a pair that `sch`
    verifies: the forger's joint win is a joint win of `Forger.toTreeWith fin`. -/
theorem lockAdvantageMade_le_with
    (sch : Scheme X Answer (Vault E Bytes W) (Fin E → Bytes) (Sel E) Bytes t)
    (leak : Vault E Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin E → Bytes) → Script.Stack → Prop)
    (fin : (Fin E → Bytes) → Script.Stack → Tree X Answer (Sel E) Bytes t)
    (hfin : ∀ H, ∀ v ∈ support (sch.keygen H), ∀ w, Accepts H (sch.pk v) w →
      ∃ n s, run sch H v (fin (sch.pk v) w) Requests.empty = some (n, s, Requests.empty) ∧
        sch.verify H (sch.pk v) n s = true)
    (adv : (Fin E → Bytes) × Λ → ProbComp (Forger X)) :
    lockAdvantageMade sch leak Accepts adv ≤
      advantageMade sch leak (fun p => Forger.toTreeWith (fin p.1) <$> adv p) := by
  simp only [lockAdvantageMade, advantageMade, experimentLeak, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun v hv => ?_
  refine prEvent_mono _ _ _ fun f hf => ?_
  obtain ⟨n, s, hrun, hver⟩ := hfin H v hv _ hf.1
  refine ⟨⟨n, s, Requests.empty, ?_, hver, ?_⟩, hf.2⟩
  · rw [Forger.run_toTreeWith]
    exact hrun
  · rw [sch.mall_empty]
    exact Set.notMem_empty _

end reduction

/-! ## The locks of several vaults -/

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N V E₀ C : ℕ}

/-- The lock of some vault accepts the witness items `w` under the KEY's oracle `G`, read at the
    hash points: for some vault `a`, some co-signature key and some signature checks, the lock
    built on the commitments `i ↦ p (a·E₀ + i)` of the vault. -/
def favillaAcceptsMulti (lims : Fin V → List ℕ) (c : Fin V → ℕ)
    (G : FavPoint Mn I (V * E₀) C → Answer)
    (p : Fin (V * E₀) → Bytes) (w : Script.Stack) : Prop :=
  ∃ (a : Fin V) (pub : Bytes), segwitAccepts pub (lims a) (c a) (fun x => G (.inl x))
    (fun i : Fin E₀ => p (finProdFinEquiv (a, i))) w

/-- The Favilla KEY for several vaults with one opening, any request allowed, every selection
    admissible. -/
noncomputable abbrev favillaLockKeyMulti (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) :=
  favillaKeyMulti Lw E₀ cells ck mnemonic (t := 1) (fun _ _ _ => true) (fun _ => true)
    Nat.one_pos

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
/-- A chain of the KEY, on any number of entries, is HASH160 of its secret under the oracle read
    at the hash points. -/
theorem walk_favilla_loc {E' : ℕ} (G : FavPoint Mn I N C → Answer) (e : Fin E') (b : Bytes) :
    walk (chainPt (enc segwitTag) : Fin E' → ℕ → Bytes → FavPoint Mn I N C) (dec segwitTag) G e
      0 2 b = Script.hash160 (fun x => G (.inl x)) b := by
  simp [walk, chainPt, enc, dec, segwitTag, Script.hash160, Script.ripemd160, Script.sha256]

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- Every commitment of the vaults of the KEY has 20 bytes. -/
theorem favillaKeyMulti_pk_length (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (G : FavPoint Mn I N C → Answer) {v : Vault N Bytes (I → Answer)}
    (hv : v ∈ support ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).keygen G)) (k : Fin N) :
    ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk v k).val.length = 20 := by
  have h : ∀ x : Fin N → Bytes,
      (pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G x k).val.length = 20 :=
    fun x => by
      show (walk (chainPt (enc segwitTag)) (dec segwitTag) G k 0 2 (x k)).val.length = 20
      rw [walk_favilla_loc]
      exact length_read_of_ne (by decide) _
  simp only [favillaKeyMulti, coreScheme_keygen, keyGen, mem_support_bind_iff,
    mem_support_pure_iff] at hv
  obtain ⟨m, -, rfl⟩ := hv
  simp only [favillaKeyMulti, coreScheme_pk, vaultSeed, vaultRoot, vaultOf]
  split <;> exact h _

/-- The entry whose commitment is `h`, the entry `e0` when there is none. -/
noncomputable def pickEntry (p : Fin N → Bytes) (e0 : Fin N) (h : Bytes) : Fin N :=
  open Classical in if hh : ∃ k, p k = h then hh.choose else e0

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
/-- The finishing tree of the reduction: two queries compute HASH160 of the opening `w2` of the
    forger's stack, then the tree opens the entry whose commitment it is. -/
noncomputable def finishTree (p : Fin N → Bytes) (e0 : Fin N) (w2 : Bytes) :
    Tree (FavPoint Mn I N C) Answer (Sel N) Bytes 1 :=
  .query (chainPt (enc segwitTag) e0 0 w2) fun y1 =>
    .query (chainPt (enc segwitTag) e0 1 (dec segwitTag e0 0 y1)) fun y2 =>
      .done (fun _ => (pickEntry p e0 (dec segwitTag e0 1 y2), 0)) fun _ => w2

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
theorem finishTree_within (p : Fin N → Bytes) (e0 : Fin N) (w2 : Bytes) :
    (finishTree (Mn := Mn) (I := I) (C := C) p e0 w2).Within 2 :=
  Tree.Within.query _ _ 1 fun _ => Tree.Within.query _ _ 0 fun _ => Tree.Within.done _ _ 0

/-- The depth of the opening that `segwitExt` reads is `0`. -/
theorem segwitExt_depth {E : ℕ} (hE : 0 < E) (w : Script.Stack) :
    ((segwitExt hE w).1 0).2 = 0 := by
  unfold segwitExt
  split <;> rfl

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- A stack that the lock of some vault accepts leads the finishing tree to a pair that the KEY
    verifies. -/
theorem favilla_hfinMulti (hE0 : 0 < E₀) (hE : E₀ ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin (V * E₀) → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (lims : Fin V → List ℕ) {c : Fin V → ℕ} (hc : ∀ a, 0 < c a)
    (hh : ∀ a, 0 < (lims a).length) (e0 : Fin (V * E₀)) (G : FavPoint Mn I (V * E₀) C → Answer)
    (v : Vault (V * E₀) Bytes (I → Answer))
    (hv : v ∈ support ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).keygen G))
    (w : Script.Stack)
    (hw : favillaAcceptsMulti lims c G ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk v) w) :
    ∃ n s, run (favillaLockKeyMulti Lw E₀ cells ck mnemonic) G v
        (finishTree ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk v) e0
          ((segwitExt hE0 w).2 0)) Requests.empty = some (n, s, Requests.empty) ∧
      (favillaLockKeyMulti Lw E₀ cells ck mnemonic).verify G
        ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk v) n s = true := by
  obtain ⟨a, pub, hw⟩ := hw
  have hvalid := segwit_valid hE0 hE
    (chainPt (enc segwitTag) : Fin E₀ → ℕ → Bytes → FavPoint Mn I (V * E₀) C) G
    (fun x => G (.inl x)) (walk_favilla_loc G) pub (lims a) (hc a) (hh a)
    (fun i : Fin E₀ => (favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk v
      (finProdFinEquiv (a, i)))
    (favillaKeyMulti_pk_length Lw E₀ cells ck mnemonic G hv _) w hw 0
  rw [segwitExt_depth hE0 w, show segwitLen ((segwitExt hE0 w).1 0).1 - 0 = 2 from rfl,
    walk_favilla_loc] at hvalid
  -- the commitment of the entry `finProdFinEquiv (a, m)` is HASH160 of the opening `w2`
  have hmatch : ∃ k, (favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk v k =
      Script.hash160 (fun x => G (.inl x)) ((segwitExt hE0 w).2 0) :=
    ⟨_, hvalid.2.symm⟩
  generalize (segwitExt hE0 w).2 0 = w2 at hmatch ⊢
  generalize (favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk v = p at hmatch ⊢
  have hk : p (pickEntry p e0 (Script.hash160 (fun x => G (.inl x)) w2)) =
      Script.hash160 (fun x => G (.inl x)) w2 := by
    unfold pickEntry
    rw [dite_eq_left_of_eq_true (eq_true hmatch)]
    exact Classical.choose_spec hmatch
  -- the two queries of the finishing tree compute HASH160 of `w2`
  have e : dec segwitTag e0 1 (G (chainPt (enc segwitTag) e0 1
      (dec segwitTag e0 0 (G (chainPt (enc segwitTag) e0 0 w2))))) =
      Script.hash160 (fun x => G (.inl x)) w2 := walk_favilla_loc G e0 w2
  refine ⟨fun _ => (pickEntry p e0 (Script.hash160 (fun x => G (.inl x)) w2), 0), fun _ => w2,
    ?_, ?_⟩
  · rw [← e]
    rfl
  · show (true && decide (Chain.Valid segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G p
      (fun _ => (pickEntry p e0 (Script.hash160 (fun x => G (.inl x)) w2), 0)) fun _ => w2)) =
        true
    rw [Bool.true_and, decide_eq_true_eq]
    intro i
    refine ⟨by simp [segwitLen], ?_⟩
    show walk (chainPt (enc segwitTag)) (dec segwitTag) G
      (pickEntry p e0 (Script.hash160 (fun x => G (.inl x)) w2)) 0 2 w2 = _
    rw [walk_favilla_loc, hk]

end key

section lockMadeAll
variable {X W Λ : Type} {N V t : ℕ} [Fintype X] [DecidableEq X]

/-- The probability that the forger wins at rest against the lock of some vault and that the KEY
    returns every vault (`madeAll`): `lockAdvantageMade` with the commitments pairwise distinct
    vault by vault. -/
noncomputable def lockAdvantageMadeAll (vault : Fin N → Fin V)
    (sch : Scheme X Answer (Vault N Bytes W) (Fin N → Bytes) (Sel N) Bytes t)
    (leak : Vault N Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin N → Bytes) → Script.Stack → Prop)
    (adv : (Fin N → Bytes) × Λ → ProbComp (Forger X)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → Answer); let v ← sch.keygen H; let f ← adv (sch.pk v, leak v)}[
    Accepts H (sch.pk v) (f.out H) ∧ madeAll vault v]

/-- `Pr[win | every vault returned]` against the locks: `lockAdvantageMadeAll` over the
    probability that the KEY returns every vault. -/
noncomputable def lockAdvantageGivenMadeAll (vault : Fin N → Fin V)
    (sch : Scheme X Answer (Vault N Bytes W) (Fin N → Bytes) (Sel N) Bytes t)
    (leak : Vault N Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin N → Bytes) → Script.Stack → Prop)
    (adv : (Fin N → Bytes) × Λ → ProbComp (Forger X)) : ℝ≥0∞ :=
  lockAdvantageMadeAll vault sch leak Accepts adv / madeAllProb vault sch

omit [DecidableEq X] in
/-- Winning with every vault returned is winning with the commitments of all the vaults pairwise
    distinct, or having two equal commitments. -/
theorem lockAdvantageMadeAll_le_add (vault : Fin N → Fin V)
    (sch : Scheme X Answer (Vault N Bytes W) (Fin N → Bytes) (Sel N) Bytes t)
    (leak : Vault N Bytes W → Λ)
    (Accepts : (X → Answer) → (Fin N → Bytes) → Script.Stack → Prop)
    (adv : (Fin N → Bytes) × Λ → ProbComp (Forger X)) :
    lockAdvantageMadeAll vault sch leak Accepts adv ≤ lockAdvantageMade sch leak Accepts adv +
      Pr{let H ← $ᵗ (X → Answer); let v ← sch.keygen H}[
        v.ok ∧ ¬ Function.Injective v.key.2] := by
  have h1 :
      Pr{let H ← $ᵗ (X → Answer); let v ← sch.keygen H;
          let f ← adv (sch.pk v, leak v)}[v.ok ∧ ¬ Function.Injective v.key.2] =
        Pr{let H ← $ᵗ (X → Answer); let v ← sch.keygen H}[
          v.ok ∧ ¬ Function.Injective v.key.2] := by
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun v => ?_
    exact OracleComp.prEvent_bind_const _ _
  rw [← h1]
  simp only [lockAdvantageMadeAll, lockAdvantageMade, prEvent_norm]
  refine Lemmas.prEvent_bind_le_add _ _ _ _ fun H => ?_
  refine Lemmas.prEvent_bind_le_add _ _ _ _ fun v => ?_
  refine le_trans (prEvent_mono _ _ (fun f : Forger X =>
    (Accepts H (sch.pk v) (f.out H) ∧ v.made) ∨ (v.ok ∧ ¬ Function.Injective v.key.2))
    fun f h => ?_) (prEvent_or_le _ _ _)
  by_cases hI : Function.Injective v.key.2
  · exact Or.inl ⟨h.1, h.2.1, hI⟩
  · exact Or.inr ⟨h.2.1, hI⟩

end lockMadeAll

section keyLock
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {V C : ℕ}

/-- The Favilla KEY for several vaults at rest against the locks, with all the `N` commitments
    pairwise distinct (`Vault.made`): the forger outputs witness items that the lock of some
    vault accepts, and the KEY returns the vaults, with probability at most
    `(Q + 2)·(κ + 2^-255) + V·(Q + 3)·2^-152`, under the hypotheses of
    `favilla_key_multi_lock_at_rest_joint`. -/
theorem favilla_key_multi_lock_made_le {E₀ : ℕ} (hE0 : 0 < E₀) (hE₀ : E₀ ≤ 110)
    (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12) (Lw : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin (V * E₀) → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : Fin V → List ℕ) {c : Fin V → ℕ}
    (hc : ∀ a, 0 < c a) (hh : ∀ a, 0 < (lims a).length)
    (adv : (Fin (V * E₀) → Bytes) × ((Fin (V * E₀) → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I (V * E₀) C)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMade (favillaLockKeyMulti Lw E₀ cells ck mnemonic) keyLeak
        (favillaAcceptsMulti lims c) adv ≤
      ((Q + 2 : ℕ) : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
        (((Q + 2 + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have hN : 0 < V * E₀ := Nat.mul_pos hV1 hE0
  refine (lockAdvantageMade_le_with (favillaLockKeyMulti Lw E₀ cells ck mnemonic) keyLeak _
    (fun p w => finishTree p ⟨0, hN⟩ ((segwitExt hE0 w).2 0))
    (fun G v hv w hw => favilla_hfinMulti hE0 hE₀ Lw cells ck mnemonic lims hc hh ⟨0, hN⟩ G v hv
      w hw) adv).trans ?_
  refine favillaKeyMulti_distinct_le_num hE₀ hV1 hV Lw hm cells ck mnemonic κ hκ _ _ Nat.one_pos
    _ (Q + 2) fun p a ha => ?_
  rw [support_map, Set.mem_image] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  exact Forger.within_toTreeWith (fun w => finishTree_within _ _ _) (hQ p f hf)

/-- The Favilla KEY for several vaults at rest against the locks, joint form: the forger outputs
    witness items that the lock of some vault accepts, and the KEY returns every vault, with
    probability at most `(Q + 2)·(κ + 2^-255) + V·(Q + 3)·2^-152 + V²·2^-147`. The two more
    queries find the vault: they compute HASH160 of the opening that the stack holds. The last
    term is the probability that two commitments are equal.

    For `1 ≤ V ≤ 2^12` vaults of `1 ≤ E₀ ≤ 110` commitments, free parts of at least `2^200`
    scalars, any cell order, any number `C + 1` of tries, any co-signature key items `ck`,
    words that take each value with probability at most `κ`, any assignment `vault` of the
    entries to the vaults (the KEY's is `vault i = i / E₀`), for each vault `a` any lengths
    `lims a` of `T` (at least one position) and `c a ≥ 1` pins (the levels of the vaults may
    differ), and every forger that receives the commitments of all the vaults, `s >> 204` of
    every scalar and the values of all the items other than the vaults' scalar items, and makes
    at most `Q` queries. -/
theorem favilla_key_multi_lock_at_rest_joint {E₀ : ℕ} (hE0 : 0 < E₀) (hE₀ : E₀ ≤ 110)
    (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12) (vault : Fin (V * E₀) → Fin V) (Lw : ℕ)
    [NeZero (freeWidth Lw E₀)] (hm : 2 ^ 200 ≤ freeWidth Lw E₀)
    (cells : (I → Answer) → Fin (V * E₀) → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : Fin V → List ℕ) {c : Fin V → ℕ}
    (hc : ∀ a, 0 < c a) (hh : ∀ a, 0 < (lims a).length)
    (adv : (Fin (V * E₀) → Bytes) × ((Fin (V * E₀) → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I (V * E₀) C)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMadeAll vault (favillaLockKeyMulti Lw E₀ cells ck mnemonic) keyLeak
        (favillaAcceptsMulti lims c) adv ≤
      ((Q + 2 : ℕ) : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
        (((Q + 2 + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ + ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹ := by
  have hN' : V * E₀ ≤ 110 * V := by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀
  exact (lockAdvantageMadeAll_le_add vault _ _ _ _).trans (add_le_add
    (favilla_key_multi_lock_made_le hE0 hE₀ hV1 hV Lw hm cells ck mnemonic κ hκ lims hc hh adv Q
      hQ)
    ((favillaKeyMulti_okNotInj_le Lw E₀ hm cells ck mnemonic _ _ Nat.one_pos).trans
      (collMulti_le hN')))

/-- The Favilla KEY as built (79 commitments in each of `V ≤ 2^12` vaults, `L = 2^247 - 1`, 66
    tries per scalar and per co-signature key) at rest against the locks of its vaults, given
    that it returns every vault: `Pr[win some lock | every vault returned] ≤
    ((Q + 2)·(κ + 2^-255) + V·(Q + 3)·2^-152 + V²·2^-147)·(1 + V·2^-81)`. The lock of vault `a`
    is the KEY's (`lims a` of level 80 or 88, `c a = 4` pins), or any with at least one position
    and at least one pin. -/
theorem favilla_key_multi_lock_at_rest (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12)
    (vault : Fin (V * 79) → Fin V) (cells : (I → Answer) → Fin (V * 79) → Fin 79)
    (ck : Fin V → Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (lims : Fin V → List ℕ) {c : Fin V → ℕ} (hc : ∀ a, 0 < c a)
    (hh : ∀ a, 0 < (lims a).length)
    (adv : (Fin (V * 79) → Bytes) × ((Fin (V * 79) → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I (V * 79) 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMadeAll vault (favillaLockKeyMulti (2 ^ 247 - 1) 79 cells ck mnemonic)
        keyLeak (favillaAcceptsMulti lims c) adv ≤
      (((Q + 2 : ℕ) : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
        (((Q + 2 + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ + ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) *
        (1 + (V : ℝ≥0∞) * (2 ^ 81)⁻¹) := by
  unfold lockAdvantageGivenMadeAll
  calc _ ≤ (((Q + 2 : ℕ) : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
          (((Q + 2 + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ + ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) /
          (1 - (V : ℝ≥0∞) * (2 ^ 82)⁻¹) :=
        ENNReal.div_le_div (favilla_key_multi_lock_at_rest_joint (by norm_num) (by norm_num)
          hV1 hV vault (2 ^ 247 - 1) hm_key cells ck mnemonic κ hκ lims hc hh adv Q hQ)
          (favilla_key_multi_made_key hV vault cells ck mnemonic _ _ Nat.one_pos)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key_multi hV

end keyLock

end Introspection.PQSB
