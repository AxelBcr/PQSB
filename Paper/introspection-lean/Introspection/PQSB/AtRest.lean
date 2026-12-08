import Introspection.PQSB.Sampling
import Introspection.PQSB.Numeric
import Introspection.PQSB.AliasLayout
import Introspection.Malleable.CommitRevealChainRedrawCap
import Introspection.Malleable.CommitRevealChainRerun

/-! Security at rest of the two PQSB locks, as their builders make them.

    Before the owner spends, no opening is public: the adversary sees the public key,
    makes at most `Q` queries to the oracle and outputs a signature. The game is
    `mUF` of the chain scheme (`Malleable.advantage`) in the classical random-oracle
    model with tagged hash functions (`Layout.lean`): one uniform oracle
    `H : Point → Answer`, read as SHA256, RIPEMD160 or SHA1 by the tag of its input.
    At rest the adversary makes no signing request; `mUF` also allows requests, so the
    theorems are stronger than the at-rest case. The bounds are per key (per coin).

    * `legacy_at_rest`: PQSB-legacy with `9 ≤ S + K ≤ 400` entries, the builder that
      draws a secret again while its commitment repeats an earlier one or reads as
      strict DER, any cap `N ≥ 7` on the redraws (`N + 1` draws per secret):
      advantage at most `(Q + 1)·2^-150`.
    * `legacy_at_rest_script`: the same bound when a list commitment can also be opened
      as the script's scalar check allows, by any `Σ` with `SHA1(Σ) = C_e` (below).
      `legacy_at_rest` is its special case, and `legacy_at_rest_of_script` is
      `legacy_at_rest` under its earlier name.
    * `segwit_at_rest`: PQSB-segwit with `4 ≤ E ≤ 110` entries, the builder run
      again while two commitments are equal, at most `N + 1 ≥ 2` runs: advantage at
      most `(Q + 1)·2^-152`. It is the instance at `E ≤ 110` of `segwit_at_rest_wide`, the
      same bound for `4 ≤ E ≤ 126`.

    Counts. The theorems cover `S + K ≤ 400` entries (PQSB-legacy) and at most 110
    commitments (PQSB-segwit; 126 for `segwit_at_rest_wide`). These limits are hypotheses,
    not checks of the builders: the library builders accept at least 440 and 126. The
    levels of the app are covered:
    PQSB-legacy has 356 entries (levels 92 to 124), 349 or 350 (132; the paper has two
    132-bit rows) and 345 (140), and 237 and 164 in the paper's two smaller 124-bit rows.
    PQSB-segwit has 79, 88 or 99 (levels of the lock with pins), 90 (old files without pins),
    110 (the paper's 91-bit lock), and 113 or 82 for the lock with tags. The old no-pin layouts
    have 121 commitments, more than the hypothesis `E ≤ 110` allows; `segwit_at_rest_wide`
    covers them, and the 113 of the lock with tags (`tags_lock_at_rest`, `TagsAtRest.lean`).

    Proof. `Redraw.advantage_redraw_capA_le_paper` at the cap `T = 7` and
    `RerunMul.advantage_rerun_le_mul_paper` at `T = 1`, with the facts of `Layout.lean`,
    `Der.lean`, `Sampling.lean` and `AliasLayout.lean`: `F = 2^96`, `c0 = ε = 2^-200`,
    `|Y| = 2^256`. Each term of the bound is then at most a number, checked in `ℝ`
    (`toReal_le`).

    * PQSB-legacy (`legacy_at_rest_script`). `ρ_i ≤ 2^-24 + 400·2^-160 ≤ 2^-23`
      (`legacy_rho_le`), so `(∏ i, (1 - ρ_i))⁻¹ ≤ 1 + 2^-13` (`inv_one_sub_pow_le`). In
      the order of the bound, the terms are at most `(Q + 1)·401·2^-159` (the main term
      `(Q + 1)·E·2^-159` with the factor), `2^-176`, `2^-175` (`∑ i, ρ_i^8`),
      `(Q + 1)·2^-174` (with `t ≤ 2^10`), `2^-178` (the alias term) and `2^-174`, in total
      at most `(Q + 1)·512·2^-159 = (Q + 1)·2^-150`. `legacy_at_rest` follows: the alias
      openings only help the adversary (`Redraw.advantage_deployed_le_deployedA`).
    * PQSB-segwit (`segwit_at_rest_wide`). `ρ = (E(E-1)/2)·2^-160 ≤ 2^-147`
      (`segwit_rho_le_wide`, `E ≤ 126`), so `(1 - ρ)⁻¹ ≤ 1 + 2^-13`. The terms are at most
      `(Q + 1)·127·2^-159`, `2^-184`, `2^-256` (`ρ^2 ≤ 2^-294`) and `(Q + 1)·2^-178`, in total
      at most `(Q + 1)·128·2^-159 = (Q + 1)·2^-152`.

    Setting. Queries are classical only; quantum forgers are a separate project. The
    hash functions are random oracles, told apart by their tags; SHA1 is broken for
    collisions. The model gives SHA1 and RIPEMD160 only the preimage hardness of a
    random oracle and says nothing about attacks on the real functions. At rest only
    preimages of honestly drawn commitments matter. The
    fixed `r` of the openings is the constant of `predicate.py` (`rFix`), `xcoord(G/2)` of
    the SEC 2 parameters, not recomputed from the curve. `Q` counts the adversary's own
    queries, not those of the verification of its output, which the bound counts apart (`t·L`).

    Selection argument. That an accepting spend contains a valid opening is the
    selection argument of the paper. One opening is enough, since the bound holds for
    `t = 1`, and Lean has it for both locks: a stack that the lock script accepts holds a
    valid opening (`Script.segwit_opening`, PQSB-segwit with at least one pin, at the first
    pinned position; `Script.legacy_opening`, PQSB-legacy, at repetition 0, whose index
    clamp keeps the selection among the scalar commitments of vector 0). The bounds against
    the lock scripts are `segwit_lock_at_rest` and `legacy_lock_at_rest`
    (`ScriptAtRest.lean`). The Script model (`ScriptBasic.lean`) was reviewed against
    Bitcoin Core's source and accepts a superset of what Core accepts; this is read from the
    source, not proved. The pool rule at every position, with or without pins (`c = 0`), is
    `Script.segwit_pool` (`ScriptPool.lean`, `segwit_lock_at_rest_any` in
    `LockAtRestPool.lean`).

    Cross-kind openings. `legacy_at_rest` is about `Chain.Valid`: every opening is a value
    that walks forward along the chain of its entry to its own commitment. The PQSB-legacy
    script accepts more. The scalar check of repetitions 1 to 3 can select a list
    commitment `C_e` and then accepts any `Σ` with `SHA1(Σ) = C_e`, a pair `(e, Σ)` that
    `Valid` rejects. `legacy_at_rest_script` is the bound for the game in which this pair is
    valid too (`Chain.schemeA` with the alias `legacyAlias`, `AliasLayout.lean`), in every
    component of the output; allowing it in every component, and not only in the scalar
    slots of repetitions 1 to 3, only helps the adversary. The alias openings add nothing
    per query: the point `(sha1, Σ)` is a chain point of a scalar entry, which the table
    answers with a link that reads as the commitment of that entry and not of `C_e`
    (distinct commitments); or the point is not programmed, and then it is queried by the
    adversary (`AdvHit`) or evaluated by the verification (one more read of the at most `L`
    that `VerHit` counts). They add one constant term, `t·E·(T+1)·2^-200`, for an alias
    point that is the secret of a candidate that the builder refused (`AliasHidT`), below
    `2^-178` (a loose bound: it sums over all `E` entries, though only the scalar entries
    have SHA1 chain points). It is not the game against the lock script, which is
    `legacy_lock_at_rest`. The reverse pair (a list opening checked against a scalar
    commitment) is not expressible in the alias interface; it cannot occur in the lock, and
    a scalar check reaches only list commitments, dummies, the floor and scalar commitments:
    Lemma impl of the paper for every repetition, `Script.legacy_impl` (`LegacyImpl.lean`,
    with `legacy_bridge` and `legacy_lock_at_rest_impl` in `LockAtRestImpl.lean`). The bound
    against the lock needs neither, since `Script.legacy_opening` reads its opening at
    repetition 0.

    The uncapped builders. The real builders have no cap on the redraws (or reruns).
    `AtRestReal.lean` proves the same bounds for them (`legacy_at_rest_real`,
    `legacy_at_rest_script_real`, `legacy_at_rest_real_per_loop`, `segwit_at_rest_real`, and
    `segwit_at_rest_real_wide` for `E ≤ 126`), and `LockReal.lean` against the lock scripts
    (`legacy_lock_at_rest_real`, `segwit_lock_at_rest_real`; `tags_lock_at_rest_real` in
    `TagsAtRest.lean`). There the law of a loop is the supremum over its fuel (least
    fixed point), which Lean takes as the definition: it has no unbounded loop to derive it
    from. Still on paper: that semantics, the list loop of `legacy_four.py` with one budget
    of draws for all list secrets, and the order of the cell shuffles
    (`Chain/RealBasic.lean`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-! ## Numbers -/

/-- Bernoulli's inequality for `2^-23` and at most 400 factors: `(1 - 2^-23)^-n ≤ 1 + 2^-13`. -/
theorem inv_one_sub_pow_le {n : ℕ} (hn : n ≤ 400) :
    ((1 - (2 ^ 23 : ℝ≥0∞)⁻¹) ^ n)⁻¹ ≤ 1 + (2 ^ 13)⁻¹ := by
  have hr : (2 ^ 23 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ one_le_two)
  have hr' : (2 ^ 23 : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by norm_num) : 1 < 2 ^ 23))
  have h0 : (1 - (2 ^ 23 : ℝ≥0∞)⁻¹) ^ n ≠ 0 := pow_ne_zero _ (tsub_pos_of_lt hr').ne'
  refine (ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr h0) (by simp)).mp ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hr ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top (by simp)]
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hb := one_add_mul_le_pow (a := -((2 : ℝ) ^ 23)⁻¹) (by norm_num) n
  have hn' : (n : ℝ) ≤ 400 := by exact_mod_cast hn
  rw [inv_le_comm₀ (pow_pos (by norm_num) _) (by positivity), sub_eq_add_neg]
  refine le_trans ?_ hb
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

/-- `ρ_i ≤ 2^-23` for PQSB-legacy: `ρ_i = (|Dset| + i)·2^96/2^256` with `|Dset| ≤ 2^136`
    and `i < 400`. -/
theorem legacy_rho_le {S K : ℕ} (hSK : S + K ≤ 400) (i : Fin (S + K)) :
    Redraw.rho Answer Dset (2 ^ 96) i ≤ (2 ^ 23)⁻¹ := by
  have hD : (Dset.card : ℝ) ≤ 256 ^ 17 := by exact_mod_cast card_Dset_le
  have hi : ((i : ℕ) : ℝ) ≤ 400 := by exact_mod_cast (i.2.trans_le hSK).le
  refine (ENNReal.toReal_le_toReal (by simp [Redraw.rho, ENNReal.div_eq_top, ENNReal.mul_eq_top])
    (by simp)).mp ?_
  simp only [Redraw.rho, card_answer, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `ρ ≤ 2^-147` for PQSB-segwit up to 126 entries, every pool that the builder accepts at the
    longest length `D = 59` (127 leaves a cell no free part): `ρ = (E(E-1)/2)·2^96/2^256` with
    `E(E-1)/2 ≤ 7875 < 2^13`. -/
theorem segwit_rho_le_wide {E : ℕ} (hE : E ≤ 126) :
    RerunMul.rhoRound Answer E (2 ^ 96) ≤ (2 ^ 147)⁻¹ := by
  have hc : ((E * (E - 1) / 2 : ℕ) : ℝ) ≤ 2 ^ 13 := by
    have : E * (E - 1) / 2 ≤ 2 ^ 13 :=
      (Nat.div_le_div_right (Nat.mul_le_mul hE (by omega : E - 1 ≤ 125))).trans (by norm_num)
    exact_mod_cast this
  refine (ENNReal.toReal_le_toReal
    (by simp [RerunMul.rhoRound, ENNReal.div_eq_top, ENNReal.mul_eq_top]) (by simp)).mp ?_
  simp only [RerunMul.rhoRound, card_answer, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## PQSB-legacy -/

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

/-- PQSB-legacy at rest: about 150 bits.

    The builder (`legacy_four.Lock.generate`) draws the secret of each entry again
    while its commitment repeats the commitment kept for an earlier entry or reads as
    a strict DER signature (`Dset`). `Redraw.deployed (T := N)` is that builder with
    at most `N + 1` draws per secret. The bound holds for every cap `N ≥ 7`;
    `legacy_at_rest_real` (`AtRestReal.lean`) passes it to the builder without a cap.

    For `S` scalar entries and `K` list entries with `9 ≤ S + K ≤ 400` (`9 = L²` for
    chains of at most `L = 3` links), any cells (`aux`, `cell`) whose free parts hold
    at least `2^200` scalars, signatures of `t ≤ 2^10` openings, any `allowed` and
    `adm`, and every adversary that makes at most `Q` queries, the advantage is at
    most `(Q + 1)·2^-150`. The game is that of `Valid`, in which one valid opening
    wins (`t = 1` is allowed). Proof: the alias openings of `legacy_at_rest_script` only
    help the adversary (`Redraw.advantage_deployed_le_deployedA`). -/
theorem legacy_at_rest {A : Type} {S K t N : ℕ} (hSK : S + K ≤ 400) (hSK9 : 9 ≤ S + K)
    (Lw : ℕ) (n : Fin S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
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

/-- `legacy_at_rest` under its earlier name (it was first proved from
    `legacy_at_rest_script`, in a file of its own); the same statement. -/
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
  legacy_at_rest hSK hSK9 Lw n hm aux cell allowed adm ht ht10 hN adv Q hQ

/-! ## PQSB-segwit -/

/-- PQSB-segwit at rest for up to 126 commitments, every pool that the builder accepts at the
    longest length `D = 59`, the 113 of the lock with tags included: the bound of
    `segwit_at_rest`, `(Q + 1)·2^-152`. The terms of the bound are at most
    `(Q + 1)·127·2^-159`, `252^2·2^-200 + ...`, `ρ²` and `(Q + 2^11)·504·2^-200`
    (`(Q + 1)·2^-152.02` in all; `2^-152.18` at `E = 113`). `segwit_at_rest` is its instance
    at `E ≤ 110`. -/
theorem segwit_at_rest_wide {E t N : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E)))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10) (hN : 1 ≤ N)
    (adv : Adversary Point Answer (Fin E → Bytes) (Sel E) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage ((Chain.scheme segwitLen (enc segwitTag) (dec segwitTag)
        (Redraw.oneShot aux (segwitF Lw)) allowed adm ht).withRetry
          (fun p => decide (Function.Injective p)) N) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have hlen1 : ∑ e : Fin E, (segwitLen e - 1) ≤ 126 := by simp [segwitLen]; omega
  have hlen : ∑ e : Fin E, segwitLen e ≤ 252 := by simp [segwitLen]; omega
  have hE' : (E : ℝ≥0∞) ≤ 126 := by exact_mod_cast hE
  have hrho := segwit_rho_le_wide hE
  have hrho' : RerunMul.rhoRound Answer E (2 ^ 96) ≤ (2 ^ 23)⁻¹ :=
    hrho.trans (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num)))
  have hfac : (1 - RerunMul.rhoRound Answer E (2 ^ 96))⁻¹ ≤ 1 + (2 ^ 13)⁻¹ :=
    calc _ ≤ ((1 - (2 ^ 23 : ℝ≥0∞)⁻¹) ^ 1)⁻¹ := by rw [pow_one]; gcongr
      _ ≤ _ := inv_one_sub_pow_le (by norm_num)
  refine (RerunMul.advantage_rerun_le_mul_paper (L := 2) segwitLen (enc segwitTag)
    (dec segwitTag) (Redraw.oneShot aux (segwitF Lw)) allowed adm ht segwit_hL segwit_hlen
    (by omega) (by omega) (enc_coh _) (2 ^ 96) (hinj_of segwit_shaped) (hfib _ _)
    (segwit_hdisj Lw aux) _ (segwit_guessBound Lw hm aux) (segwit_injective Lw aux) (T := 1) hN
    adv Q hQ).trans ?_
  rw [card_answer]
  calc _ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (127 * (2 ^ 159)⁻¹) + (2 ^ 184)⁻¹ + (2 ^ 256)⁻¹ +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 178)⁻¹ := by
        gcongr ?_ + ?_ + ?_ + ?_
        · calc _ ≤ (1 + (2 ^ 13)⁻¹) * (((Q + 1 : ℕ) : ℝ≥0∞) * 126 *
                (2 * ((2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) + (2 ^ 200)⁻¹) +
              ((Q + 1 : ℕ) : ℝ≥0∞) * ((126 * (252 + 2) : ℕ) : ℝ≥0∞) /
                ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by gcongr
            _ ≤ _ := by toReal_le
        · calc _ ≤ (((126 * (1 + 1)) ^ 2 : ℕ) : ℝ≥0∞) * (2 ^ 200)⁻¹ +
                ((((1 + 1) * 126) * ((1 + 1) * 252) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) :=
                by gcongr
            _ ≤ _ := by toReal_le
        · calc _ ≤ ((2 ^ 147 : ℝ≥0∞)⁻¹) ^ (1 + 1) := by gcongr
            _ ≤ _ := by toReal_le
        · calc _ ≤ ((Q + 2 ^ 10 * 2 : ℕ) : ℝ≥0∞) * ((126 * (1 + 1) * 2 : ℕ) : ℝ≥0∞) *
              ((2 ^ 200)⁻¹ + ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) := by gcongr
            _ ≤ _ := by toReal_le
    _ ≤ _ := by toReal_le

/-- PQSB-segwit at rest: about 152 bits.

    The builder (`p2wsh.Lock.generate`) refuses a key with two equal commitments, and
    the user runs it again under the same hash functions: `withRetry` with at most
    `N + 1` runs, the last key kept even if it is refused. The bound holds for any
    number `N + 1 ≥ 2` of runs; `segwit_at_rest_real` (`AtRestReal.lean`) passes it to
    the builder run again until it succeeds.

    For `4 ≤ E ≤ 110` entries (`4 = L²` for chains of `L = 2` links), any cell order
    `aux`, cells whose free parts hold at least `2^200` scalars, signatures of
    `t ≤ 2^10` openings, any `allowed` and `adm`, and every adversary that makes at
    most `Q` queries, the advantage is at most `(Q + 1)·2^-152`. It is
    `segwit_at_rest_wide` at `E ≤ 110`. -/
theorem segwit_at_rest {E t N : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E)))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10) (hN : 1 ≤ N)
    (adv : Adversary Point Answer (Fin E → Bytes) (Sel E) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage ((Chain.scheme segwitLen (enc segwitTag) (dec segwitTag)
        (Redraw.oneShot aux (segwitF Lw)) allowed adm ht).withRetry
          (fun p => decide (Function.Injective p)) N) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  segwit_at_rest_wide hE4 (hE.trans (by norm_num)) Lw hm aux allowed adm ht ht10 hN adv Q hQ

end Introspection.PQSB
