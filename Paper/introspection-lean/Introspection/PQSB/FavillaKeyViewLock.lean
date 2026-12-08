import Introspection.PQSB.FavillaKeyLock
import Introspection.PQSB.FavillaKeyTiming
import Introspection.PQSB.FavillaKeyCmp

/-! The Favilla KEY at rest against its lock script, when the adversary also observes the run of
    the scalar sampler: the lock versions of `PQSB/FavillaKeyTiming.lean` (the accepted counters)
    and `PQSB/FavillaKeyCmp.lean` (the counters and the comparison of every try with `spread`).

    The lock, the oracle and the game are those of `PQSB/FavillaKeyLock.lean`: the forger
    receives the commitments, `keyLeak` and the view of the run, makes at most `Q` queries and
    wins when the lock of the vault (`Script.segwitLock`, the layout of `build_script`) accepts
    its witness items for some co-signature key and some signature checks, and the KEY returns
    the vault.

    * `favilla_key_timing_lock_at_rest_joint`, `favilla_key_cmp_lock_at_rest_joint`: the bound of
      `favilla_key_lock_at_rest_joint`, `Q·(κ + 2^-255) + (Q + 1)·2^-152`, for the forger that
      also receives the accepted counter of every scalar (`ctrsOf`), respectively the counters
      and the comparison of every try (`keyRun`).
    * `favilla_key_timing_lock_at_rest`, `favilla_key_cmp_lock_at_rest`: the KEY as built, given
      that it returns the vault: the bound of `favilla_key_lock_at_rest`,
      `(Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`.

    Proof. As in `PQSB/FavillaKeyLock.lean`. The vault with the view has the chain key of a
    vault of the KEY (`favilla_view_keygen_key`), and its commitments are those of that vault, so
    `favilla_hext` of the lock file applies to it (`favilla_view_hext`); a stack that the lock
    accepts is then an opening read without a query (`lockAdvantageMade_le`), and the forger's
    win is a win of the game of the joint theorem of the view, with the same queries.

    The setting and the scope are those of `PQSB/FavillaKeyTiming.lean`,
    `PQSB/FavillaKeyCmp.lean` and `PQSB/FavillaKeyLock.lean` (no side channel other than the
    counters and the comparison stops of the tries; the other items of `PQSB/FavillaKey.lean`).
    One opening is all that the bound needs; the pool rule at every position is
    `Script.segwit_pool`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

section viewlock
variable {Mn I Θ : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The Favilla KEY with a view of its sampler, one opening, any request allowed, every
    selection admissible. -/
noncomputable abbrev favillaViewLockKey (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ) :=
  favillaKeyView Lw cells ck mnemonic Φ (t := 1) (fun _ _ _ => true) (fun _ => true) Nat.one_pos

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- The chain key of a vault of the KEY with a view is that of a vault of the KEY. -/
theorem favilla_view_keygen_key (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ) (G : FavPoint Mn I E C → Answer)
    {v : Vault E Bytes ((I → Answer) × Θ)}
    (hv : v ∈ support ((favillaViewLockKey Lw cells ck mnemonic Φ).keygen G)) :
    ∃ v' ∈ support ((favillaLockKey Lw cells ck mnemonic).keygen G), v.key = v'.key := by
  simp only [favillaKeyView, coreScheme_keygen, viewGen, mem_support_bind_iff,
    mem_support_pure_iff] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  refine ⟨vaultSeed segwitLen (enc segwitTag) (dec segwitTag)
    (keyTry (keyBits Lw E) (freeWidth Lw E)) (keySec Lw cells) (ckeyOk ck) (G (seedPt m)) G,
    ?_, rfl⟩
  simp only [favillaKey, coreScheme_keygen, keyGen, mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨m, hm, rfl⟩

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- A stack that the lock accepts is a pair that the KEY with a view verifies, as for the KEY
    (`favilla_hext`). -/
theorem favilla_view_hext (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ) (lims : List ℕ) {c : ℕ} (hc : 0 < c)
    (hh : 0 < lims.length) (G : FavPoint Mn I E C → Answer)
    (v : Vault E Bytes ((I → Answer) × Θ))
    (hv : v ∈ support ((favillaViewLockKey Lw cells ck mnemonic Φ).keygen G)) (w : Script.Stack)
    (hw : favillaAccepts lims c G ((favillaViewLockKey Lw cells ck mnemonic Φ).pk v) w) :
    (favillaViewLockKey Lw cells ck mnemonic Φ).verify G
      ((favillaViewLockKey Lw cells ck mnemonic Φ).pk v)
      (segwitExt hE0 w).1 (segwitExt hE0 w).2 = true := by
  obtain ⟨v', hv', hkey⟩ := favilla_view_keygen_key Lw cells ck mnemonic Φ G hv
  have hpk : (favillaViewLockKey Lw cells ck mnemonic Φ).pk v =
      (favillaLockKey Lw cells ck mnemonic).pk v' := by
    simp only [favillaKeyView, favillaKey, coreScheme_pk, hkey]
  rw [hpk] at hw ⊢
  exact favilla_hext hE0 hE Lw cells ck mnemonic lims hc hh G v' hv' w hw

omit [DecidableEq Mn] [DecidableEq I] in
/-- The forger's joint win against the lock of the KEY with a view is a joint win of the game of
    the KEY with the view, with the same queries. -/
theorem favilla_view_lock_le (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (Φ : (Fin E × Fin (C + 1) → Answer) → Θ) (lims : List ℕ) {c : ℕ} (hc : 0 < c)
    (hh : 0 < lims.length)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × ((I → Answer) × Θ)) →
      ProbComp (Forger (FavPoint Mn I E C))) :
    lockAdvantageMade (favillaViewLockKey Lw cells ck mnemonic Φ) viewLeak
        (favillaAccepts lims c) adv ≤
      advantageMade (favillaViewLockKey Lw cells ck mnemonic Φ) viewLeak
        (fun p => Forger.toTree (segwitExt hE0) <$> adv p) :=
  lockAdvantageMade_le _ _ _ (segwitExt hE0)
    (favilla_view_hext hE0 hE Lw cells ck mnemonic Φ lims hc hh) adv

omit [DecidableEq Mn] [DecidableEq I] in
/-- The same for `Pr[win | made]`. -/
theorem favilla_view_lock_given_le (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (Φ : (Fin E × Fin (C + 1) → Answer) → Θ) (lims : List ℕ) {c : ℕ}
    (hc : 0 < c) (hh : 0 < lims.length)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × ((I → Answer) × Θ)) →
      ProbComp (Forger (FavPoint Mn I E C))) :
    lockAdvantageGivenMade (favillaViewLockKey Lw cells ck mnemonic Φ) viewLeak
        (favillaAccepts lims c) adv ≤
      advantageGivenMade (favillaViewLockKey Lw cells ck mnemonic Φ) viewLeak
        (fun p => Forger.toTree (segwitExt hE0) <$> adv p) :=
  lockAdvantageGivenMade_le _ _ _ (segwitExt hE0)
    (favilla_view_hext hE0 hE Lw cells ck mnemonic Φ lims hc hh) adv

end viewlock

/-! ## The accepted counters -/

section timing
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The Favilla KEY with the accepted counters, one opening, any request allowed. -/
noncomputable abbrev favillaTimingLockKey (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) :=
  favillaKeyTiming Lw cells ck mnemonic (t := 1) (fun _ _ _ => true) (fun _ => true) Nat.one_pos

/-- The Favilla KEY at rest against its lock script, with the accepted counter of every scalar
    among what the forger receives, joint form: the forger wins and the KEY returns the vault
    with probability at most `Q·(κ + 2^-255) + (Q + 1)·2^-152`, the bound of
    `favilla_key_lock_at_rest_joint`. -/
theorem favilla_key_timing_lock_at_rest_joint (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ}
    (hc : 0 < c) (hh : 0 < lims.length)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × ((I → Answer) ×
      (Fin E → Option (Fin (C + 1))))) → ProbComp (Forger (FavPoint Mn I E C)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMade (favillaTimingLockKey Lw cells ck mnemonic) viewLeak
        (favillaAccepts lims c) adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  (favilla_view_lock_le hE0 hE Lw cells ck mnemonic _ lims hc hh adv).trans
    (favilla_key_timing_joint hE Lw hm cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q
      (Forger.within_map _ adv hQ))

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest against its lock script, when the forger also receives the
    accepted counter of every scalar, given that the KEY returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`, the bound of
    `favilla_key_lock_at_rest`. -/
theorem favilla_key_timing_lock_at_rest (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ} (hc : 0 < c)
    (hh : 0 < lims.length)
    (adv : (Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × ((I → Answer) ×
      (Fin 79 → Option (Fin (65 + 1))))) → ProbComp (Forger (FavPoint Mn I 79 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMade (favillaTimingLockKey (2 ^ 247 - 1) cells ck mnemonic) viewLeak
        (favillaAccepts lims c) adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) :=
  (favilla_view_lock_given_le (by norm_num) (by norm_num) _ cells ck mnemonic _ lims hc hh
    adv).trans
    (favilla_key_timing cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q (Forger.within_map _ adv hQ))

end timing

/-! ## The comparison of the tries -/

section cmp
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The Favilla KEY with the view of the run of its sampler, one opening, any request
    allowed. -/
noncomputable abbrev favillaCmpLockKey (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) :=
  favillaKeyCmp Lw cells ck mnemonic (t := 1) (fun _ _ _ => true) (fun _ => true) Nat.one_pos

/-- The Favilla KEY at rest against its lock script, with the accepted counter of every scalar
    and the comparison of every try that ran among what the forger receives, joint form: the
    forger wins and the KEY returns the vault with probability at most
    `Q·(κ + 2^-255) + (Q + 1)·2^-152`, the bound of `favilla_key_lock_at_rest_joint`. -/
theorem favilla_key_cmp_lock_at_rest_joint (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ}
    (hc : 0 < c) (hh : 0 < lims.length)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × ((I → Answer) × RunView E C)) →
      ProbComp (Forger (FavPoint Mn I E C)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMade (favillaCmpLockKey Lw cells ck mnemonic) viewLeak
        (favillaAccepts lims c) adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  (favilla_view_lock_le hE0 hE Lw cells ck mnemonic _ lims hc hh adv).trans
    (favilla_key_cmp_joint hE Lw hm cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q
      (Forger.within_map _ adv hQ))

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest against its lock script, when the forger also receives the
    accepted counter of every scalar and the comparison of every try that ran, given that the
    KEY returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`, the bound of
    `favilla_key_lock_at_rest`. -/
theorem favilla_key_cmp_lock_at_rest (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) {c : ℕ} (hc : 0 < c)
    (hh : 0 < lims.length)
    (adv : (Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) × ((I → Answer) × RunView 79 65)) →
      ProbComp (Forger (FavPoint Mn I 79 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMade (favillaCmpLockKey (2 ^ 247 - 1) cells ck mnemonic) viewLeak
        (favillaAccepts lims c) adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) :=
  (favilla_view_lock_given_le (by norm_num) (by norm_num) _ cells ck mnemonic _ lims hc hh
    adv).trans
    (favilla_key_cmp cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q (Forger.within_map _ adv hQ))

end cmp

end Introspection.PQSB
