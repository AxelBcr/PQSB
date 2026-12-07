import Introspection.PQSB.FavillaKeyMultiPerVaultBasic
import Introspection.PQSB.FavillaKeyMultiLock

/-! Security at rest of several PQSB-segwit vaults that the Favilla KEY derives from the same
    words, when the KEY returns each vault on its own.

    `PQSB/FavillaKeyMulti.lean` models a KEY that returns every vault or none. `pqv_derive`
    (`g0/src/pqv.c` of favilla-key, commit `09174b0`) returns each vault on its own: it refuses
    (`PQV_E_INTERNAL`) the vault where a scalar accepts none of its tries (line 236), where two
    of its commitments are equal (lines 243-245) or where its co-signature key accepts none of
    its tries (line 250), and returns the others. Here the forger sees only the vaults that the
    KEY returns and learns which it refused. It wins with probability at most the bound of
    `PQSB/FavillaKeyMulti.lean` for all commitments pairwise distinct, plus the probability that
    the KEY does not return the vaults with all commitments pairwise distinct; that probability
    contains the probability that some vault is refused, and is at most `V·2^-82` for the KEY
    as built.

    Model. The KEY is that of `PQSB/FavillaKeyMulti.lean` (the words `m ← mnemonic`, the seed,
    the root, the values of all the items; `V` vaults of `E₀` commitments each, `N = V·E₀`
    entries in all, entry `i` in vault `vault i`) with the set `S` of refused vaults
    (`keyGenPerVault`, `refusedVaults`, in `PQSB/FavillaKeyMultiPerVaultBasic.lean`): the vaults
    with an entry that accepts none of its `C + 1` tries, or whose co-signature key accepts
    none of its tries, or with two equal commitments (of the entries of that vault; two vaults
    may share a commitment, which `pqv.c` does not check). The forger (`PerVaultView`) sees `S`;
    for each entry of a vault outside `S`, its commitment and `s >> 204` of its scalar; for each
    entry of a vault in `S`, nothing; and the values of all the items other than the scalar
    items. It makes at most `Q` queries and outputs a tree that wins (`wins`) against the `N`
    chains of the key (`advantagePerVault`). It may be adaptive in its queries, not in the
    vaults: the vaults and their indices are fixed before the game.

    The model gives the forger more than the device does, which only helps it. Its win counts
    against any of the `N` chains, those of a refused vault included (the model's vault has
    commitments for a refused vault too, which the view hides); its
    requests may name any entry, those of a refused vault included (`allowed`); it sees the
    values of all the items other than the scalar items in full, those of a refused vault
    included (its cell order, its co-signature key); and it sees `S` at once, not vault by
    vault.

    * `favilla_key_multi_per_vault_at_rest_joint`: for `1 ≤ V ≤ 2^12` vaults of `E₀ ≤ 110`
      commitments, free parts of at least `2^200` scalars, any cell order, any number `C + 1` of
      tries, any `allowed` and `adm`, any assignment `vault` of the entries to the vaults
      (the KEY's is `vault i = i / E₀`), words with each value of probability at most `κ`, and
      every forger that makes at most `Q` queries:
      `Pr[win] ≤ Q·(κ + 2^-255) + V·(Q + 1)·2^-152 +
      (V·2^-127 + N·ρ^(C + 1) + V²·2^-147)`, for the fraction `ρ` of the tries that the sampler
      rejects. The first two terms are the bound for all commitments pairwise distinct
      (`favillaKeyMulti_distinct_le_num`); the bracket bounds the probability that the KEY does
      not return the vaults with all commitments pairwise distinct
      (`favilla_key_multi_notMade_le`).
    * The KEY as built (79 commitments in each vault, `L = 2^247 - 1`, 66 tries,
      `1 ≤ V ≤ 2^12`): `favilla_key_multi_per_vault_at_rest`,
      `Pr[win] ≤ Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V·2^-82`; and
      `favilla_key_multi_refused_key`, `Pr[some vault is refused] ≤ V·2^-82`.
    * Against the locks of the vaults (`PQSB/FavillaKeyMultiLock.lean`): the forger outputs
      witness items that the lock of some vault accepts (`lockAdvantagePerVault`), with `Q + 2`
      queries as there: `favilla_key_multi_per_vault_lock_at_rest_joint` (the bound above with
      `Q + 2` in place of `Q` and `Q + 3` in place of `Q + 1`) and, for the KEY as built,
      `favilla_key_multi_per_vault_lock_at_rest`
      (`(Q + 2)·(κ + 2^-255) + V·(Q + 3)·2^-152 + V·2^-82`).

    Dependence on `V`, as in `PQSB/FavillaKeyMulti.lean`: the seed term `Q·(κ + 2^-255)` is paid
    once; the leak term is linear in `V`; the refusal term is linear in `V` (`V·2^-82` as built).
    The term `V²·2^-147`, the probability that two commitments are equal (the pairs of one vault
    and of two vaults), is paid once, inside the bracket, and for the KEY as built inside
    `V·2^-82`. The bracket exceeds the probability that some vault is refused by the
    probability that two vaults share a commitment while none is refused.

    Proof. When all the commitments are pairwise distinct and every try succeeded
    (`Vault.made`), no vault is refused (`refusedVaults_eq_empty_of_made`). The forger's view is
    then `perVaultView vault ∅`, a function of the commitments and the leak of the model: the
    forger of the game is the forger of the all-or-none model `p ↦ adv (perVaultView vault ∅
    p.1 p.2)`, whose win with all commitments pairwise distinct is bounded by
    `favillaKeyMulti_distinct_le_num`, the seed term paid once. When `Vault.made` fails the
    forger's win is counted as one: `advantagePerVault_le`, from the generic `prEvent_view_le`,
    which allows any view on that event; the probability of the failure is
    `favilla_key_multi_notMade_le`. The refusal set `S` is an explicit extra leak of the key
    generation: refusal by a failed scalar is not a function of the model's view (the model's
    vault holds the default offsets then, and the forger never sees the values of the scalar
    items), refusal by the co-signature key is a function of the other values, refusal by equal
    commitments of the commitments. The bound pays for it only through `Pr[¬ made]`.

    Departures from `g0/src/pqv.c`: those of `PQSB/FavillaKeyMulti.lean` (one derivation for all
    the vaults, the vaults fixed before the game, the same `E₀` and `L` for all of them) and of
    `PQSB/FavillaKey.lean` (the 64-byte seed and root modelled as 32 bytes, PBKDF2 and both
    HMAC levels random oracles, quantum queries, side channels on the returned vaults). The
    KEY that returns all the vaults or none is no longer a departure. `pqv_derive` also refuses
    an unknown level, `sbits <= 200` and a failed `build_script` (lines 202, 219, 256),
    constants of the build, not modelled. Not modelled: the dry run and the spends of the
    vaults; the forger of the lock is not given the openings of spent vaults. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## The KEY returns each vault -/

section plain
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {V C t : ℕ}

/-- The forger against the Favilla KEY that returns each vault on its own: it sees the refusal
    set and the vaults that the KEY returns, makes at most `Q` queries, and wins with
    probability at most `Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + (V·2^-127 + N·ρ^(C + 1) +
    V²·2^-147)`, for `N = V·E₀` entries and the fraction `ρ = (2^k - m)/2^k` of the tries that
    the sampler rejects. -/
theorem favilla_key_multi_per_vault_at_rest_joint {E₀ : ℕ} (hE₀ : E₀ ≤ 110) (hV1 : 1 ≤ V)
    (hV : V ≤ 2 ^ 12) (vault : Fin (V * E₀) → Fin V) (Lw : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin (V * E₀) → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * E₀))) → Fin t → Sel (V * E₀) → Bool)
    (adm : (Fin t → Sel (V * E₀)) → Bool) (ht : 0 < t)
    (adv : PerVaultView (V * E₀) V I →
      ProbComp (Tree (FavPoint Mn I (V * E₀) C) Answer (Sel (V * E₀)) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantagePerVault vault (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht)
        (keyGenPerVault Lw E₀ cells ck vault mnemonic) adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((V : ℝ≥0∞) * (2 ^ 127)⁻¹ + ((V * E₀ : ℕ) : ℝ≥0∞) *
          (((2 ^ keyBits Lw E₀ - freeWidth Lw E₀ : ℕ) : ℝ≥0∞) / 2 ^ keyBits Lw E₀) ^ (C + 1) +
          ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) := by
  have hN : V * E₀ ≤ 110 * V := by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀
  refine (advantagePerVault_le Lw E₀ cells ck vault mnemonic allowed adm ht adv).trans
    (add_le_add ?_ ((favilla_key_multi_notMade_le Lw E₀ hm cells ck mnemonic allowed adm ht).trans
      (add_le_add le_rfl (collMulti_le hN))))
  exact favillaKeyMulti_distinct_le_num hE₀ hV1 hV Lw hm cells ck mnemonic κ hκ allowed adm ht _
    Q fun p a ha => hQ _ a ha

/-- The Favilla KEY as built (79 commitments in each of `V ≤ 2^12` vaults, `L = 2^247 - 1`, 66
    tries per scalar and per co-signature key) at rest, when it returns each vault on its own:
    the forger that sees the returned vaults and the refusal set wins with probability at most
    `Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V·2^-82`. -/
theorem favilla_key_multi_per_vault_at_rest (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12)
    (vault : Fin (V * 79) → Fin V) (cells : (I → Answer) → Fin (V * 79) → Fin 79)
    (ck : Fin V → Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * 79))) → Fin t → Sel (V * 79) → Bool)
    (adm : (Fin t → Sel (V * 79)) → Bool) (ht : 0 < t)
    (adv : PerVaultView (V * 79) V I →
      ProbComp (Tree (FavPoint Mn I (V * 79) 65) Answer (Sel (V * 79)) Bytes t))
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantagePerVault vault (favillaKeyMulti (2 ^ 247 - 1) 79 cells ck mnemonic allowed adm ht)
        (keyGenPerVault (2 ^ 247 - 1) 79 cells ck vault mnemonic) adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        (V : ℝ≥0∞) * (2 ^ 82)⁻¹ :=
  (favilla_key_multi_per_vault_at_rest_joint (by norm_num) hV1 hV vault (2 ^ 247 - 1) hm_key
    cells ck mnemonic κ hκ allowed adm ht adv Q hQ).trans
    (add_le_add le_rfl (key_multi_num_aux hV _ _ key_rho le_rfl))

/-- The KEY as built refuses some vault with probability at most `V·2^-82`, for `V ≤ 2^12`. -/
theorem favilla_key_multi_refused_key (hV : V ≤ 2 ^ 12) (vault : Fin (V * 79) → Fin V)
    (cells : (I → Answer) → Fin (V * 79) → Fin 79) (ck : Fin V → Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn) :
    Pr{let H ← $ᵗ (FavPoint Mn I (V * 79) 65 → Answer);
        let r ← keyGenPerVault (2 ^ 247 - 1) 79 cells ck vault mnemonic H}[r.2 ≠ ∅] ≤
      (V : ℝ≥0∞) * (2 ^ 82)⁻¹ := by
  refine le_trans (CommitReveal.prEvent_bind_mono _ _
    (fun H => (fun r => ¬ r.1.made) <$> keyGenPerVault (2 ^ 247 - 1) 79 cells ck vault mnemonic H)
    fun H _ => prEvent_mono_of_support _ _ _ fun r hr h hm =>
      h (keyGenPerVault_snd_eq_empty _ _ cells ck vault mnemonic H r hr hm)) ?_
  refine le_trans (prEvent_keyGenPerVault_fst (2 ^ 247 - 1) 79 cells ck vault mnemonic
    (fun _ _ _ => true) (fun _ => true) Nat.one_pos (fun v => ¬ v.made)).le ?_
  exact (favilla_key_multi_notMade_le (2 ^ 247 - 1) 79 hm_key cells ck mnemonic _ _
    Nat.one_pos).trans (key_multi_num_aux hV _ _ key_rho (collMulti_le (by omega)))

end plain

/-! ## Against the locks -/

section lock
variable {X Mn I : Type} [Fintype X] {N V t : ℕ}

/-- The probability that the forger of the lock wins against the KEY that returns each vault: it
    sees `perVaultView`, makes queries and outputs witness items that the lock of some vault
    accepts (`Accepts`), the lock of a refused vault included. -/
noncomputable def lockAdvantagePerVault (vault : Fin N → Fin V)
    (sch : Scheme X Answer (Vault N Bytes (I → Answer)) (Fin N → Bytes) (Sel N) Bytes t)
    (kgx : (X → Answer) → ProbComp (Vault N Bytes (I → Answer) × Set (Fin V)))
    (Accepts : (X → Answer) → (Fin N → Bytes) → Script.Stack → Prop)
    (adv : PerVaultView N V I → ProbComp (Forger X)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → Answer); let r ← kgx H;
      let f ← adv (perVaultView vault r.2 (sch.pk r.1) (keyLeak r.1))}[
    Accepts H (sch.pk r.1) (f.out H)]

variable [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {C : ℕ}

omit [DecidableEq I] in
/-- The forger of the lock against the KEY that returns each vault wins at most as often as the
    forger of the all-or-none model that sees the view without refusal, with all the `N`
    commitments pairwise distinct (`lockAdvantageMade`), plus the probability that this
    fails. -/
theorem lockAdvantagePerVault_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (mnemonic : ProbComp Mn)
    (Accepts : (FavPoint Mn I N C → Answer) → (Fin N → Bytes) → Script.Stack → Prop)
    (adv : PerVaultView N V I → ProbComp (Forger (FavPoint Mn I N C))) :
    lockAdvantagePerVault vault (favillaLockKeyMulti Lw E₀ cells ck mnemonic)
        (keyGenPerVault Lw E₀ cells ck vault mnemonic) Accepts adv ≤
      lockAdvantageMade (favillaLockKeyMulti Lw E₀ cells ck mnemonic) keyLeak Accepts
        (fun p => adv (perVaultView vault ∅ p.1 p.2)) +
      Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
          let v ← (favillaLockKeyMulti Lw E₀ cells ck mnemonic).keygen H}[¬ v.made] := by
  unfold lockAdvantagePerVault
  refine (prEvent_view_le (favillaLockKeyMulti Lw E₀ cells ck mnemonic).keygen
    (keyGenPerVault Lw E₀ cells ck vault mnemonic)
    (keyGenPerVault_fst Lw E₀ cells ck vault mnemonic (fun _ _ _ => true) (fun _ => true)
      Nat.one_pos) Vault.made
    (fun kz => perVaultView vault kz.2
      ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk kz.1) (keyLeak kz.1))
    (fun k => perVaultView vault ∅
      ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk k) (keyLeak k))
    (fun H kz hkz hmade => keyGenPerVault_view Lw E₀ cells ck vault mnemonic H kz hkz hmade _)
    adv (fun H k f => Accepts H ((favillaLockKeyMulti Lw E₀ cells ck mnemonic).pk k)
      (f.out H))).trans ?_
  refine add_le_add (le_of_eq ?_) le_rfl
  simp only [lockAdvantageMade, prEvent_norm]

/-- The forger of the lock against the Favilla KEY that returns each vault on its own: it sees
    the refusal set and the vaults that the KEY returns, makes at most `Q` queries and outputs
    witness items that the lock of some vault accepts, with probability at most
    `(Q + 2)·(κ + 2^-255) + V·(Q + 3)·2^-152 + (V·2^-127 + N·ρ^(C + 1) + V²·2^-147)`, under the
    hypotheses of `favilla_key_multi_lock_at_rest_joint`. -/
theorem favilla_key_multi_per_vault_lock_at_rest_joint {E₀ : ℕ} (hE0 : 0 < E₀) (hE₀ : E₀ ≤ 110)
    (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12) (vault : Fin (V * E₀) → Fin V) (Lw : ℕ)
    [NeZero (freeWidth Lw E₀)] (hm : 2 ^ 200 ≤ freeWidth Lw E₀)
    (cells : (I → Answer) → Fin (V * E₀) → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : Fin V → List ℕ) {c : Fin V → ℕ}
    (hc : ∀ a, 0 < c a) (hh : ∀ a, 0 < (lims a).length)
    (adv : PerVaultView (V * E₀) V I → ProbComp (Forger (FavPoint Mn I (V * E₀) C)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantagePerVault vault (favillaLockKeyMulti Lw E₀ cells ck mnemonic)
        (keyGenPerVault Lw E₀ cells ck vault mnemonic) (favillaAcceptsMulti lims c) adv ≤
      ((Q + 2 : ℕ) : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
        (((Q + 2 + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((V : ℝ≥0∞) * (2 ^ 127)⁻¹ + ((V * E₀ : ℕ) : ℝ≥0∞) *
          (((2 ^ keyBits Lw E₀ - freeWidth Lw E₀ : ℕ) : ℝ≥0∞) / 2 ^ keyBits Lw E₀) ^ (C + 1) +
          ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) := by
  have hN : V * E₀ ≤ 110 * V := by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀
  refine (lockAdvantagePerVault_le Lw E₀ cells ck vault mnemonic _ adv).trans (add_le_add
    (favilla_key_multi_lock_made_le hE0 hE₀ hV1 hV Lw hm cells ck mnemonic κ hκ lims hc hh _ Q
      fun p f hf => hQ _ f hf)
    ((favilla_key_multi_notMade_le Lw E₀ hm cells ck mnemonic (fun _ _ _ => true)
      (fun _ => true) Nat.one_pos).trans (add_le_add le_rfl (collMulti_le hN))))

/-- The forger of the lock against the Favilla KEY as built (79 commitments in each of
    `V ≤ 2^12` vaults, `L = 2^247 - 1`, 66 tries) that returns each vault on its own: at most
    `(Q + 2)·(κ + 2^-255) + V·(Q + 3)·2^-152 + V·2^-82`. The lock of vault `a` is the KEY's
    (`lims a` of level 80 or 88, `c a = 4` pins), or any with at least one position and at least
    one pin. -/
theorem favilla_key_multi_per_vault_lock_at_rest (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12)
    (vault : Fin (V * 79) → Fin V) (cells : (I → Answer) → Fin (V * 79) → Fin 79)
    (ck : Fin V → Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (lims : Fin V → List ℕ) {c : Fin V → ℕ} (hc : ∀ a, 0 < c a)
    (hh : ∀ a, 0 < (lims a).length)
    (adv : PerVaultView (V * 79) V I → ProbComp (Forger (FavPoint Mn I (V * 79) 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantagePerVault vault (favillaLockKeyMulti (2 ^ 247 - 1) 79 cells ck mnemonic)
        (keyGenPerVault (2 ^ 247 - 1) 79 cells ck vault mnemonic) (favillaAcceptsMulti lims c)
        adv ≤
      ((Q + 2 : ℕ) : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
        (((Q + 2 + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ + (V : ℝ≥0∞) * (2 ^ 82)⁻¹ :=
  (favilla_key_multi_per_vault_lock_at_rest_joint (by norm_num) (by norm_num) hV1 hV vault
    (2 ^ 247 - 1) hm_key cells ck mnemonic κ hκ lims hc hh adv Q hQ).trans
    (add_le_add le_rfl (key_multi_num_aux hV _ _ key_rho le_rfl))

end lock

end Introspection.PQSB
