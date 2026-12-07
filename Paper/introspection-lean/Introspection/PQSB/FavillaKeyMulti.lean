import Introspection.PQSB.FavillaKeyMultiMade
import Introspection.PQSB.FavillaKeyMultiNum

/-! Security at rest of several PQSB-segwit vaults that the Favilla KEY derives from the same
    words: a forger that wins against any of them, with the seed term paid once. This removes
    the limit "a union over vaults is not stated" of `PQSB/FavillaKey.lean`, whose
    `favilla_key_at_rest_joint` bounds one vault at a time, given everything about the others;
    a union bound over `V` vaults would pay its `Q·(κ + 2^-255)` `V` times.

    Model. That of `PQSB/FavillaKey.lean` (random-oracle model, classical queries, one uniform
    oracle on tagged points, the words `m ← mnemonic` taking each value with probability at most
    `κ`, a seed, a root, and the value of each item as three levels of random-oracle points),
    for `V` vaults of `E₀` commitments each, made from the same words by one derivation
    (`favillaKeyMulti`). Entry `a·E₀ + i` of the `N = V·E₀` entries is commitment `i` of vault
    `a`: `vault i = i / E₀`. The theorems hold for every assignment `vault` of the entries to the
    `V` vaults; the proofs use `N`, and the vaults only through their `V` co-signature keys and
    through `madeAll`. The items are the scalar items `(k, c)` of every entry `k` of every vault
    (`c ≤ C`: `C + 1` tries each) and every other item `I`: the cell orders, the co-signature
    keys, and the items of every other vault and level of the same words. A try is read, masked
    and accepted as in `PQSB/FavillaKey.lean`; entry `k` has the scalar `lo + width·cell + x` in
    a cell `cells w k < E₀` that is any function of the other values `w` (so any cell order of
    any vault). The KEY returns the vaults (`madeAll`) when every scalar of every vault accepts
    one of its tries, each of the `V` co-signature keys is accepted within its `C + 1` tries
    (`ckeyOkMulti`), and the commitments of each vault are pairwise distinct, as `pqv_derive`
    checks them one vault at a time (`pqv.c`, lines 243-245); otherwise an error and nothing.

    Attacker view (`keyLeak`, as for one vault): the commitments of all `N` entries (the public
    locks of the `V` vaults), `s >> 204` of every scalar of every vault, and the values of all
    the items other than the scalar items of the `V` vaults. The forger wins (`wins`) when it
    outputs a valid opening of any entry of any vault that is not a variant of the openings it
    asked for (at most `t`, of any entries). It makes at most `Q` queries.

    * `favilla_key_multi_at_rest_joint_exact`: for any number `N` of entries, free parts of at
      least `2^200` scalars, any `C`, any `allowed` and `adm`,
      `Pr[win ∧ every vault returned] ≤ Q·(κ + 2^-255) + favC0 N Q +
      favC1 N Q·(N·(2^-204 + 2·2^-200)) + collMulti N`.
    * `favilla_key_multi_at_rest_joint`: for `1 ≤ V ≤ 2^12` vaults of `E₀ ≤ 110` commitments,
      `Pr[win some vault ∧ every vault returned] ≤ Q·(κ + 2^-255) + V·(Q + 1)·2^-152 +
      V²·2^-147`.
    * `favilla_key_multi_made`: the KEY returns every vault with probability at least
      `1 - (V·2^-127 + N·ρ^(C + 1) + collMulti N)`, for the fraction `ρ` of the tries that the
      sampler rejects.
    * The KEY as built (79 commitments in each vault, `L = 2^247 - 1`, 66 tries, `1 ≤ V ≤ 2^12`):
      `favilla_key_multi_made_key`, `Pr[every vault returned] ≥ 1 - V·2^-82`;
      `favilla_key_multi_at_rest`:
      `Pr[win some vault | every vault returned] ≤ (Q·(κ + 2^-255) + V·(Q + 1)·2^-152 +
      V²·2^-147)·(1 + V·2^-81)`.

    Dependence on `V`. The seed term `Q·(κ + 2^-255)` (the words, the seed, the root, the item
    values) does not depend on `V`: it is paid once, since there is one seed and one root.
    The leak game is the game of `Proposition 1` on all `N ≤ 110·V` chains: `favC0 N Q` is
    `Q·N·(2^96 + 1)/2^256` (about `0.43·V·Q·2^-152`, linear in `V`), `(Q + 2)·2^-159` (once),
    and terms in `N²/2^256`; `favC1 N Q·ε` is about `(Q + 1)·V²·2^-185.4 + V³·2^-179.6`, the
    `V³` coming from the pairs of equal secrets and the crude average guessing probability
    `ε` of the blocks (a sum over the entries). For `V ≤ 2^12` the sum is below
    `V·(Q + 1)·2^-152`; the exact form holds for every `V`, and for `Q = 0` it exceeds
    `V·2^-152` between `V = 2^13` and `V = 2^14`. The error probability of the KEY is linear in
    `V`: `V·2^-82` as built.

    Equal commitments in two vaults. The last term, `collMulti N ≤ V²·2^-147`, is the probability
    that two of the `N` commitments are equal. The KEY refuses equal commitments inside a vault
    (`madeAll`) but not in two vaults, and a forger that may ask for openings (`allowed`) can use
    such a pair: it asks for the opening of one entry and presents it for the other. So the term
    is a term of the game, not only of the proof (a game that allows no request has none). The
    proof of `Proposition 1` (`advantage_distinct_le`) needs all `N` commitments
    pairwise distinct, so the bound for `madeAll` is the bound for that event
    (`advantageMade`, `Vault.made`, `favillaKeyMulti_distinct_le`) plus this probability
    (`advantageMadeAll_le_add`). `collMulti N` counts every pair of commitments, those of a
    same vault too, which the KEY refuses: it is above the probability of a pair in two vaults by
    a factor about `V/(V - 1)`. For `V = 1` there is no such pair and `favilla_key_at_rest_joint`
    has no such term. The term dominates the others for `Q + 1 < 32·V`.

    Proof. One derivation, so the three KDF steps of `favilla_key_at_rest_joint` are done once
    for a key with `N` scalar items (`favillaGen_joint_le`, of `PQSB/FavillaKey.lean`, which
    that proof and this one share: `Derive.swap_le`, `Derive.hit_le`): the item values become
    uniform at the cost `Q·(κ + 2^-256 + 2^-256)`, whatever `V`. Given that every scalar of
    every vault accepts a try, the accepted offsets are uniform and independent of everything
    else (`ideal_le`, from `keyTry_symmetric`), so the game is at most the game with uniform
    offsets (`favillaKeyMulti_ideal_le`). There, for fixed other values, the argument of
    `offGen_le` runs with `N` entries in cells of `E₀` (`offGenMulti_le`, of which `offGen_le` is
    the case `N = E₀`): blocks of the top bits and the cell, `leak_avg_le`,
    `advantage_distinct_le` for `N` chains (`favillaMulti_block_le`). Not `V` copies of the bound
    of one vault: the commitments of the other vaults are public, so computing them would cost
    queries (about `2·E₀` per vault), and a reduction to the single-vault theorem would charge
    them to `Q`; the game with all the chains does not. `Pr[every vault returned]`: the same KDF
    steps for an event of the vaults (`favillaGen_keyEvent`), `fail_le`, `keyTry_reject`
    (`favillaGen_notOk_le`), `ckeyMulti_le` (a union over the `V` co-signature keys) and
    `offGenMulti_not_injective` (`favillaGen_okNotInj_le`, `collMulti N`).

    Departures from `g0/src/pqv.c` of favilla-key (commit `09174b0`), besides those of
    `PQSB/FavillaKey.lean` (the 64-byte seed and root modelled as 32 bytes, PBKDF2 and both HMAC
    levels random oracles, quantum queries, side channels).
    * One derivation for all the vaults. `pqv.c` derives each vault by its own call `pqv_derive`
      (line 199) for its `(index, level)`; the item points differ by index and level (`draw`,
      lines 185-191), so they are distinct points of the model, and the vaults share the seed
      and the root (line 205) as here. The KEY of this file returns all the vaults or none;
      `pqv.c` returns each on its own. The theorems of this file are for the case that every
      vault is returned: the joint bound is for that event, the conditional bounds condition on
      it. The KEY that returns each vault on its own, with a forger that sees only the vaults
      it returns and learns which it refused, is `PQSB/FavillaKeyMultiPerVault.lean`: its win
      probability is at most the bound for all commitments pairwise distinct
      (`favillaKeyMulti_distinct_le_num`) plus `V·2^-82` for the KEY as built.
    * The `V` vaults, their number, indices and levels are fixed before the game; every other
      vault is in `I`, with all its values known to the forger. Same `E₀` and `L` for all the
      vaults (`PQV_N`; `bounds(59)`, line 212).

    The locks of the vaults: `PQSB/FavillaKeyMultiLock.lean` composes this model with the
    opening that an accepting execution of the lock of any vault holds, with `Q + 2` queries
    (`favilla_key_multi_lock_at_rest`, `favilla_key_multi_lock_at_rest_joint`), and
    `PQSB/FavillaKeyMultiPerVault.lean` does so for the KEY that returns each vault on its own.

    Not modelled, in addition to `PQSB/FavillaKey.lean`: a closed bound of the form
    `V·(Q + 1)·2^-152` for more than `2^12` vaults (the exact bound holds for every `V`);
    vaults chosen by the adversary after the game starts. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N V C t : ℕ}

/-- The Favilla KEY for several vaults at rest, with all `N` commitments pairwise distinct
    (`Vault.made`: the event that the proof of `Proposition 1` needs): the forger wins and the
    KEY returns the vaults with probability at most `Q·(κ + 2^-255)` for the three levels of the
    derivation, paid once, plus the leak game on all `N` entries. The proof of
    `favilla_key_at_rest_joint` (`favillaGen_joint_le`) with `offGenMulti_le`. -/
theorem favillaKeyMulti_distinct_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin N → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I N C) Answer
      ((Fin N → Bytes) × ((Fin N → Fin (2 ^ 52)) × (I → Answer))) (Sel N) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
        (favC0 N Q + favC1 N Q * ((N : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹))) :=
  favillaGen_joint_le Lw E₀ cells (ckeyOkMulti ck) mnemonic κ hκ allowed adm ht adv Q hQ _
    (offGenMulti_le Lw E₀ hm cells (ckeyOkMulti ck) allowed adm ht adv Q hQ)

/-- `favillaKeyMulti_distinct_le` for `V` vaults of `E₀ ≤ 110` entries each, at most `2^12`
    vaults: at most `Q·(κ + 2^-255) + V·(Q + 1)·2^-152`. -/
theorem favillaKeyMulti_distinct_le_num {E₀ : ℕ} (hE₀ : E₀ ≤ 110) (hV1 : 1 ≤ V)
    (hV : V ≤ 2 ^ 12) (Lw : ℕ) [NeZero (freeWidth Lw E₀)] (hm : 2 ^ 200 ≤ freeWidth Lw E₀)
    (cells : (I → Answer) → Fin (V * E₀) → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * E₀))) → Fin t → Sel (V * E₀) → Bool)
    (adm : (Fin t → Sel (V * E₀)) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I (V * E₀) C) Answer
      ((Fin (V * E₀) → Bytes) × ((Fin (V * E₀) → Fin (2 ^ 52)) × (I → Answer))) (Sel (V * E₀))
      Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  (favillaKeyMulti_distinct_le Lw E₀ hm cells ck mnemonic κ hκ allowed adm ht adv Q hQ).trans
    (add_le_add le_rfl (favilla_multi_num hV1 hV
      (by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀) Q))

/-- The Favilla KEY for several vaults at rest, exact bound: the forger wins and the KEY returns
    every vault (`madeAll`: every try succeeded, the commitments of each vault pairwise
    distinct) with probability at most the bound of `favillaKeyMulti_distinct_le` plus
    `collMulti N`, the probability that two commitments, in two vaults, are equal. -/
theorem favilla_key_multi_at_rest_joint_exact (vault : Fin N → Fin V) (Lw E₀ : ℕ)
    [NeZero (freeWidth Lw E₀)] (hm : 2 ^ 200 ≤ freeWidth Lw E₀)
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I N C) Answer
      ((Fin N → Bytes) × ((Fin N → Fin (2 ^ 52)) × (I → Answer))) (Sel N) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMadeAll vault (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) +
        (favC0 N Q + favC1 N Q * ((N : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹))) +
      collMulti N := by
  have hk :
      Pr{let w ← experimentLeak (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht)
          keyLeak adv}[w.2.1.ok ∧ ¬ Function.Injective w.2.1.key.2] ≤ collMulti N :=
    le_trans (le_of_eq (prEvent_experimentLeak_key _ _ _
      (fun v : Vault N Bytes (I → Answer) => v.ok ∧ ¬ Function.Injective v.key.2)))
      (favillaKeyMulti_okNotInj_le Lw E₀ hm cells ck mnemonic allowed adm ht)
  exact (advantageMadeAll_le_add _ _ _ _).trans (add_le_add (favillaKeyMulti_distinct_le Lw E₀
    hm cells ck mnemonic κ hκ allowed adm ht adv Q hQ) hk)

/-- `favilla_key_multi_at_rest_joint_exact` for `V` vaults of `E₀ ≤ 110` entries each, at most
    `2^12` vaults: the forger wins against some vault and the KEY returns every vault with
    probability at most `Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V²·2^-147`. The last term is the
    probability that two vaults share a commitment, up to the factor `V/(V - 1)`.

    For `E₀ ≤ 110` entries, free parts of at least `2^200` scalars, any cell order (`cells`, any
    function of the other item values), any number `C + 1` of tries, any co-signature key items
    `ck`, words that take each value with probability at most `κ`, any `allowed` and `adm`,
    any assignment `vault` of the entries to the vaults (the KEY's is `vault i = i / E₀`), and
    every adversary that receives the commitments, `s >> 204` of every scalar and the values of
    all the items other than the vaults' scalar items, and makes at most `Q` queries. -/
theorem favilla_key_multi_at_rest_joint {E₀ : ℕ} (hE₀ : E₀ ≤ 110) (hV1 : 1 ≤ V)
    (hV : V ≤ 2 ^ 12) (vault : Fin (V * E₀) → Fin V) (Lw : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin (V * E₀) → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * E₀))) → Fin t → Sel (V * E₀) → Bool)
    (adm : (Fin t → Sel (V * E₀)) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I (V * E₀) C) Answer
      ((Fin (V * E₀) → Bytes) × ((Fin (V * E₀) → Fin (2 ^ 52)) × (I → Answer))) (Sel (V * E₀))
      Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMadeAll vault (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) keyLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹ := by
  have hN : V * E₀ ≤ 110 * V := by rw [Nat.mul_comm V E₀]; exact Nat.mul_le_mul_right V hE₀
  refine (favilla_key_multi_at_rest_joint_exact vault Lw E₀ hm cells ck mnemonic κ hκ allowed adm
    ht adv Q hQ).trans ?_
  exact add_le_add (add_le_add le_rfl (favilla_multi_num hV1 hV hN Q)) (collMulti_le hN)

end key

section keyAsBuilt
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {V t : ℕ}

/-- The KEY as built returns every vault with probability at least `1 - V·2^-82`, for
    `V ≤ 2^12` vaults. -/
theorem favilla_key_multi_made_key (hV : V ≤ 2 ^ 12) (vault : Fin (V * 79) → Fin V)
    (cells : (I → Answer) → Fin (V * 79) → Fin 79) (ck : Fin V → Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel (V * 79))) → Fin t → Sel (V * 79) → Bool)
    (adm : (Fin t → Sel (V * 79)) → Bool) (ht : 0 < t) :
    1 - (V : ℝ≥0∞) * (2 ^ 82)⁻¹ ≤
      madeAllProb vault (favillaKeyMulti (2 ^ 247 - 1) 79 cells ck mnemonic allowed adm ht) :=
  le_trans (tsub_le_tsub_left (key_multi_num_aux hV _ _ key_rho
    (collMulti_le (N := V * 79) (V := V) (by omega))) 1)
    (favilla_key_multi_made vault (2 ^ 247 - 1) 79 hm_key cells ck mnemonic allowed adm ht)

/-- The Favilla KEY as built (79 commitments in each of `V ≤ 2^12` vaults, `L = 2^247 - 1`, 66
    tries per scalar and per co-signature key) at rest, given that it returns every vault:
    `Pr[win some vault | every vault returned] ≤
    (Q·(κ + 2^-255) + V·(Q + 1)·2^-152 + V²·2^-147)·(1 + V·2^-81)`. -/
theorem favilla_key_multi_at_rest (hV1 : 1 ≤ V) (hV : V ≤ 2 ^ 12)
    (vault : Fin (V * 79) → Fin V) (cells : (I → Answer) → Fin (V * 79) → Fin 79)
    (ck : Fin V → Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel (V * 79))) → Fin t → Sel (V * 79) → Bool)
    (adm : (Fin t → Sel (V * 79)) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I (V * 79) 65) Answer
      ((Fin (V * 79) → Bytes) × ((Fin (V * 79) → Fin (2 ^ 52)) × (I → Answer))) (Sel (V * 79))
      Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMadeAll vault
        (favillaKeyMulti (2 ^ 247 - 1) 79 cells ck mnemonic allowed adm ht) keyLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) * (1 + (V : ℝ≥0∞) * (2 ^ 81)⁻¹) := by
  unfold advantageGivenMadeAll
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + (((Q + 1) * V : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
          ((V * V : ℕ) : ℝ≥0∞) * (2 ^ 147)⁻¹) / (1 - (V : ℝ≥0∞) * (2 ^ 82)⁻¹) :=
        ENNReal.div_le_div (favilla_key_multi_at_rest_joint (by norm_num) hV1 hV vault
          (2 ^ 247 - 1) hm_key cells ck mnemonic κ hκ allowed adm ht adv Q hQ)
          (favilla_key_multi_made_key hV vault cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key_multi hV

end keyAsBuilt

end Introspection.PQSB
