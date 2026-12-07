import Introspection.PQSB.AtRest
import Introspection.PQSB.AliasLayout
import Introspection.Malleable.CommitRevealChainRedrawAlias

/-! Security at rest of PQSB-legacy, with the script's cross-kind SHA1 openings.

    `legacy_at_rest` (`AtRest.lean`) is about `Chain.Valid`: every opening is a value that
    walks forward along the chain of its entry to its own commitment. The PQSB-legacy script
    accepts more. The scalar check of repetitions 1 to 3 can select a list commitment `C_e`
    and then accepts any `Σ` with `SHA1(Σ) = C_e`, a pair `(e, Σ)` that `Valid` rejects.
    `legacy_at_rest_script` is the at-rest bound for the game in which this pair is valid
    too (`Chain.schemeA` with the alias `legacyAlias`, `PQSB/AliasLayout.lean`), in every
    component of the output.

    The bound is the same, `(Q + 1)·2^-150`, for the same hypotheses. The alias openings
    add nothing per query: the point `(sha1, Σ)` is a chain point of a scalar entry, which
    the table answers with a link that reads as the commitment of that entry and not of
    `C_e` (distinct commitments); or the point is not programmed, and then it is queried by
    the adversary (`AdvHit`) or evaluated by the verification (one more read of the at most
    `L` that `VerHit` counts). They add one constant term, `t·E·(T+1)·2^-200`, for an alias
    point that is the secret of a candidate that the builder refused (`AliasHidT`), below
    `2^-178` (a loose bound: it sums over all `E` entries, though only the scalar entries
    have SHA1 chain points).

    Not modelled, as for `legacy_at_rest`: classical queries only, random oracles for
    SHA256, RIPEMD160 and SHA1, the reach claim (a scalar check reaches only list
    commitments, dummies, the floor and scalar commitments: Lemma impl of the paper, for
    repetitions 1 to 3), and the reverse pair (a list opening taken against a scalar
    commitment; it is not expressible in the current alias interface). Allowing the alias in
    every component, and not only in the scalar slots of repetitions 1 to 3, only helps the
    adversary. This game is not the game against the lock script: that is
    `legacy_lock_at_rest` (`ScriptAtRest.lean`), whose opening comes from repetition 0
    (`Script.legacy_opening`), so it needs neither the reach claim nor the reverse pair. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- Proves an inequality between finite values of `ℝ≥0∞` built from numerals and casts
    of natural numbers by reading it in `ℝ` (as in `AtRest.lean`). -/
local macro "toReal_le" : tactic => `(tactic| (
  refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])).mp ?_
  simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
  linarith))

/-- PQSB-legacy at rest with the script's cross-kind SHA1 openings: about 150 bits.

    The game is `legacy_at_rest`'s (the builder `Redraw.deployedA (T := N)`, at most
    `N + 1` draws per secret) in which a list entry `e` also opens, in any component of the
    output, with any `Σ` such that `SHA1(Σ)` is its commitment `C_e` (`legacyAlias`). This is
    the pair `(e, Σ)` that the scalar check of repetitions 1 to 3 of the script accepts for a
    list commitment and that `Chain.Valid` rejects. The hypotheses and the bound are those of
    `legacy_at_rest`: for `9 ≤ S + K ≤ 400` entries, any cap `N ≥ 7`, any cells whose free
    parts hold at least `2^200` scalars, signatures of `t ≤ 2^10` openings, any `allowed` and
    `adm`, and every adversary that makes at most `Q` queries, the advantage is at most
    `(Q + 1)·2^-150`. The bound holds for every cap `N ≥ 7`; `legacy_at_rest_script_real`
    (`AtRestReal.lean`) passes it to the builder without a cap. -/
theorem legacy_at_rest_script {A : Type} {S K t N : ℕ} (hSK : S + K ≤ 400) (hSK9 : 9 ≤ S + K)
    (Lw : ℕ) (n : Fin S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j))
    (allowed : (Fin t → Option (Sel (S + K))) → Fin t → Sel (S + K) → Bool)
    (adm : (Fin t → Sel (S + K)) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10) (hN : 7 ≤ N)
    (adv : Adversary Point Answer (Fin (S + K) → Bytes) (Sel (S + K)) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (Redraw.deployedA (T := N) (legacyLen S K) (enc (legacyTag S K))
        (dec (legacyTag S K)) (legacyAlias S K) Dset aux (legacyF Lw n cell) allowed adm ht) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ := by
  have hlen1 : ∑ e : Fin (S + K), (legacyLen S K e - 1) ≤ 800 :=
    (Finset.sum_le_card_nsmul _ _ 2 fun e _ => by have := legacy_hL S K e; omega).trans
      (by simp; omega)
  have hlen : ∑ e : Fin (S + K), legacyLen S K e ≤ 1200 :=
    (Finset.sum_le_card_nsmul _ _ 3 fun e _ => legacy_hL S K e).trans (by simp; omega)
  have hE : ((S + K : ℕ) : ℝ≥0∞) ≤ 400 := by exact_mod_cast hSK
  have hrho := legacy_rho_le hSK
  have hfac : (∏ i : Fin (S + K), (1 - Redraw.rho Answer Dset (2 ^ 96) i))⁻¹ ≤
      1 + (2 ^ 13)⁻¹ :=
    calc _ ≤ (∏ _i : Fin (S + K), (1 - (2 ^ 23 : ℝ≥0∞)⁻¹))⁻¹ := by
          gcongr with i; exact hrho i
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact inv_one_sub_pow_le hSK
  have hsum : ∑ i : Fin (S + K), Redraw.rho Answer Dset (2 ^ 96) i ^ (7 + 1) ≤
      400 * ((2 ^ 23)⁻¹) ^ (7 + 1) :=
    calc _ ≤ ∑ _i : Fin (S + K), ((2 ^ 23 : ℝ≥0∞)⁻¹) ^ (7 + 1) := by
          gcongr with i; exact hrho i
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
  refine (Redraw.advantage_redraw_capA_le_paper (T := 7) (L := 3) (legacyLen S K)
    (enc (legacyTag S K)) (dec (legacyTag S K)) (legacyAlias S K) Dset aux (legacyF Lw n cell)
    allowed adm ht hN (legacy_hL S K) (legacy_hlen S K) (by omega) (by omega) (enc_coh _)
    (2 ^ 96) (hinj_of (legacy_shaped S K)) (hfib _ _) (legacy_hdisj Lw n aux cell)
    (legacy_aliasOK S K) _ (legacy_hguess Lw n hm cell) adv Q hQ).trans ?_
  rw [card_answer]
  calc _ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (401 * (2 ^ 159)⁻¹) + (2 ^ 176)⁻¹ + (2 ^ 175)⁻¹ +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 174)⁻¹ + (2 ^ 178)⁻¹ + (2 ^ 174)⁻¹ := by
        gcongr ?_ + ?_ + ?_ + ?_ + ?_ + ?_
        · calc _ ≤ (1 + (2 ^ 13)⁻¹) * (((Q + 1 : ℕ) : ℝ≥0∞) * 400 *
                (2 * ((2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) + (2 ^ 200)⁻¹) +
              ((Q + 1 : ℕ) : ℝ≥0∞) * ((800 * (1200 + 2) : ℕ) : ℝ≥0∞) /
                ((2 ^ 256 : ℕ) : ℝ≥0∞) +
              ((400 * 400 : ℕ) : ℝ≥0∞) * (2 ^ 200)⁻¹) := by gcongr
            _ ≤ _ := by toReal_le
        · calc _ ≤ (((400 * (7 + 1)) ^ 2 : ℕ) : ℝ≥0∞) * (2 ^ 200)⁻¹ +
                ((((7 + 1) * 800) * ((7 + 1) * 1200) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) :=
                by gcongr
            _ ≤ _ := by toReal_le
        · exact hsum.trans (by toReal_le)
        · calc _ ≤ ((Q + 2 ^ 10 * 3 : ℕ) : ℝ≥0∞) * ((400 * (7 + 1) * 3 : ℕ) : ℝ≥0∞) *
              ((2 ^ 200)⁻¹ + ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) := by gcongr
            _ ≤ _ := by toReal_le
        · calc _ ≤ ((400 * (7 + 1) * 2 ^ 10 : ℕ) : ℝ≥0∞) * (2 ^ 200)⁻¹ := by gcongr
            _ ≤ _ := by toReal_le
        · calc _ ≤ 400 * ((2 ^ 23)⁻¹) ^ (7 + 1) +
                (((400 * (7 + 1)) ^ 2 : ℕ) : ℝ≥0∞) * (2 ^ 200)⁻¹ +
                ((((7 + 1) * 800) * ((7 + 1) * 1200) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) :=
                by gcongr
            _ ≤ _ := by toReal_le
    _ ≤ _ := by toReal_le

/-- `legacy_at_rest` is the special case without the alias openings: they only help the
    adversary (`Redraw.advantage_deployed_le_deployedA`), so the bound for the game with them
    is a bound for the game of `Chain.Valid`. -/
theorem legacy_at_rest_of_script {A : Type} {S K t N : ℕ} (hSK : S + K ≤ 400)
    (hSK9 : 9 ≤ S + K) (Lw : ℕ) (n : Fin S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j))
    (allowed : (Fin t → Option (Sel (S + K))) → Fin t → Sel (S + K) → Bool)
    (adm : (Fin t → Sel (S + K)) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10) (hN : 7 ≤ N)
    (adv : Adversary Point Answer (Fin (S + K) → Bytes) (Sel (S + K)) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (Redraw.deployed (T := N) (legacyLen S K) (enc (legacyTag S K))
        (dec (legacyTag S K)) Dset aux (legacyF Lw n cell) allowed adm ht) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ :=
  (Redraw.advantage_deployed_le_deployedA (T := N) (legacyLen S K) (enc (legacyTag S K))
    (dec (legacyTag S K)) (legacyAlias S K) Dset aux (legacyF Lw n cell) allowed adm ht
    adv).trans (legacy_at_rest_script hSK hSK9 Lw n hm aux cell allowed adm ht ht10 hN adv Q hQ)

end Introspection.PQSB
