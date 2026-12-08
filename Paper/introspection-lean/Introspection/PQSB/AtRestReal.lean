import Introspection.PQSB.AtRest
import Introspection.Malleable.CommitRevealChainReal
import Introspection.Malleable.Chain.RealFuel

/-! Security at rest of the two PQSB locks, as their real builders make them: with no cap on
    the redraws (PQSB-legacy) or on the runs (PQSB-segwit).

    The builders loop until they accept. `legacy_four.Lock.generate` draws each secret in a
    `while True` loop until its commitment is neither a strict DER string nor the commitment
    of an earlier secret; `p2wsh.Lock.generate` is run again by its user until `check_setup`
    accepts the key. The law of such a program is the supremum over the fuel `N` of the law
    of the program that stops with no key after `N + 1` refusals of a loop (least fixed
    point), and a run that never stops contributes no win: `Unbounded.advantageReal`
    (`Chain/RealBasic.lean`).

    * `legacy_at_rest_real`: PQSB-legacy, the builder `Unbounded.redrawFuel` that draws the
      secrets in order, each until it is accepted: advantage at most `(Q + 1)·2^-150`.
    * `legacy_at_rest_script_real`: the same with the cross-kind SHA1 openings of the script
      (`Chain.schemeA` with `legacyAlias`, as in `legacy_at_rest_script`).
    * `legacy_at_rest_real_per_loop`: `legacy_at_rest_real` with one fuel for each loop of
      the builder (`Unbounded.redrawFuelV`) instead of a common fuel: the supremum over all
      vectors of fuels is the same (`Unbounded.advantageReal_redrawFuel_eq_iSup`,
      `Chain/RealFuel.lean`, which also compares the per-secret loops with the list loop
      `while len(xs) < K` of `legacy_four.py`).
    * `segwit_at_rest_real_wide`: PQSB-segwit with `4 ≤ E ≤ 126` entries (every pool that the
      builder accepts at `D = 59`, the 113 of the lock with tags included), the builder run
      again until its commitments are pairwise distinct (`Unbounded.rerunFuel`): advantage at
      most `(Q + 1)·2^-152`. `segwit_at_rest_real` is its instance at `E ≤ 110`.

    The hypotheses are those of `legacy_at_rest`, `legacy_at_rest_script` and
    `segwit_at_rest_wide` without the cap, and the bounds are the same. Proof: the fuel-`N` win
    probability is at most the advantage against the builder with cap `N`, it increases with
    `N`, and the theorems with a cap hold for every `N ≥ 7` (PQSB-legacy) and `N ≥ 1`
    (PQSB-segwit): `Unbounded.advantageReal_redraw_le`, `Unbounded.advantageReal_redrawA_le`,
    `Unbounded.advantageReal_rerun_le` (`CommitRevealChainReal.lean`).

    The setting is listed in `AtRest.lean`. One fact about PQSB-legacy's real builder is read
    from `legacy_four.py` (line 94): Lean draws the auxiliary choices (the cell shuffles)
    before all the secrets, while `legacy_four.py` shuffles the cells of each vector just
    before drawing its scalars. The law of the key is the same: each shuffle is drawn once and
    none of the draws made before it reads it, so it can be drawn first. Lean does not state
    this, since `aux : ProbComp A` is opaque; it would need `aux` as a product of one shuffle
    per vector. PQSB-segwit needs no such step: each run of its builder draws `aux` again, as
    each call of `p2wsh.Lock.generate` shuffles again. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- PQSB-legacy at rest with the real builder: about 150 bits.

    The builder (`legacy_four.Lock.generate`) draws the secret of each entry, in order, until
    its commitment neither reads as a strict DER signature (`Dset`) nor repeats the
    commitment kept for an earlier entry, with no cap on the draws. The game is that of
    `legacy_at_rest` against this builder, whose law is the supremum over the fuel
    (`Unbounded.advantageReal`); a run that never stops gives no win. The key generation
    `Redraw.oneShot aux (legacyF Lw n cell)` passed to `Chain.scheme` is not used:
    `Unbounded.advantageOpt` takes the keys from the fuel builders `Unbounded.redrawFuel`,
    and from the scheme only signing, verification and the variants. For `9 ≤ S + K ≤ 400`
    entries, any cells whose free parts hold at least `2^200` scalars, signatures of
    `t ≤ 2^10` openings, any `allowed` and `adm`, and every adversary that makes at most `Q`
    queries, the advantage is at most `(Q + 1)·2^-150`. -/
theorem legacy_at_rest_real {A : Type} {S K t : ℕ} (hSK : S + K ≤ 400) (hSK9 : 9 ≤ S + K)
    (Lw : ℕ) (n : Fin S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j))
    (allowed : (Fin t → Option (Sel (S + K))) → Fin t → Sel (S + K) → Bool)
    (adm : (Fin t → Sel (S + K)) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10)
    (adv : Adversary Point Answer (Fin (S + K) → Bytes) (Sel (S + K)) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Unbounded.advantageReal (Chain.scheme (legacyLen S K) (enc (legacyTag S K))
        (dec (legacyTag S K)) (Redraw.oneShot aux (legacyF Lw n cell)) allowed adm ht)
      (Unbounded.redrawFuel (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset
        aux (legacyF Lw n cell)) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ :=
  Unbounded.advantageReal_redraw_le _ _ _ _ _ _ allowed adm ht adv 7 fun _ hN =>
    legacy_at_rest hSK hSK9 Lw n hm aux cell allowed adm ht ht10 hN adv Q hQ

/-- PQSB-legacy at rest with the real builder and the script's cross-kind SHA1 openings:
    about 150 bits.

    The game is `legacy_at_rest_real`'s in which a list entry `e` also opens, in any
    component of the output, with any `Σ` such that `SHA1(Σ)` is its commitment `C_e`
    (`legacyAlias`, as in `legacy_at_rest_script`). As there, the key generation passed to
    `Chain.schemeA` is not used; the keys come from `Unbounded.redrawFuel`. The hypotheses
    and the bound are those of `legacy_at_rest_real`. -/
theorem legacy_at_rest_script_real {A : Type} {S K t : ℕ} (hSK : S + K ≤ 400)
    (hSK9 : 9 ≤ S + K) (Lw : ℕ) (n : Fin S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j))
    (allowed : (Fin t → Option (Sel (S + K))) → Fin t → Sel (S + K) → Bool)
    (adm : (Fin t → Sel (S + K)) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10)
    (adv : Adversary Point Answer (Fin (S + K) → Bytes) (Sel (S + K)) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Unbounded.advantageReal (Chain.schemeA (legacyLen S K) (enc (legacyTag S K))
        (dec (legacyTag S K)) (legacyAlias S K) (Redraw.oneShot aux (legacyF Lw n cell))
        allowed adm ht)
      (Unbounded.redrawFuel (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset
        aux (legacyF Lw n cell)) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ :=
  Unbounded.advantageReal_redrawA_le _ _ _ _ _ _ (legacyAlias S K) allowed adm ht adv 7
    fun _ hN => legacy_at_rest_script hSK hSK9 Lw n hm aux cell allowed adm ht ht10 hN adv Q hQ

/-- PQSB-legacy at rest with the real builder, one fuel per loop: about 150 bits.

    The game is `legacy_at_rest_real`'s, with the law of the builder taken as the supremum
    over a vector `fuel` of fuels, one for the loop of each entry (`Unbounded.redrawFuelV`),
    rather than over a common fuel; the two suprema are equal
    (`Unbounded.advantageReal_redrawFuel_eq_iSup`). The key generation passed to
    `Chain.scheme` is not used; the keys come from `Unbounded.redrawFuelV`. The hypotheses
    and the bound are those of `legacy_at_rest_real`. -/
theorem legacy_at_rest_real_per_loop {A : Type} {S K t : ℕ} (hSK : S + K ≤ 400)
    (hSK9 : 9 ≤ S + K) (Lw : ℕ) (n : Fin S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j))
    (allowed : (Fin t → Option (Sel (S + K))) → Fin t → Sel (S + K) → Bool)
    (adm : (Fin t → Sel (S + K)) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10)
    (adv : Adversary Point Answer (Fin (S + K) → Bytes) (Sel (S + K)) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    ⨆ fuel : Fin (S + K) → ℕ, Unbounded.advantageOpt (Chain.scheme (legacyLen S K)
        (enc (legacyTag S K)) (dec (legacyTag S K)) (Redraw.oneShot aux (legacyF Lw n cell))
        allowed adm ht)
      (Unbounded.redrawFuelV (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset
        aux (legacyF Lw n cell) fuel) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ := by
  rw [← Unbounded.advantageReal_redrawFuel_eq_iSup]
  exact legacy_at_rest_real hSK hSK9 Lw n hm aux cell allowed adm ht ht10 adv Q hQ

/-- PQSB-segwit at rest with the real builder for up to 126 commitments: about 152 bits.

    The builder (`p2wsh.Lock.generate`) refuses a key with two equal commitments, and the user
    runs it again, under the same hash functions, until it accepts, with no cap on the runs
    (`Unbounded.rerunFuel`; its law is the supremum over the fuel, and a run that never stops
    gives no win). `Unbounded.advantageOpt` takes from the scheme only signing,
    verification and the variants; it does not use the key generation passed to
    `Chain.scheme`, `Redraw.oneShot aux (segwitF Lw)`, directly, but takes the keys from the
    fuel builders `Unbounded.rerunFuel`, which run it again until it accepts. For
    `4 ≤ E ≤ 126` entries (every pool that the builder accepts at the longest length `D = 59`,
    the 113 of the lock with tags included), any cell order `aux`, cells whose free parts hold
    at least `2^200` scalars, signatures of `t ≤ 2^10` openings, any `allowed` and `adm`, and
    every adversary that makes at most `Q` queries, the advantage is at most
    `(Q + 1)·2^-152` (`segwit_at_rest_wide` for every cap). -/
theorem segwit_at_rest_real_wide {E t : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E)))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10)
    (adv : Adversary Point Answer (Fin E → Bytes) (Sel E) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Unbounded.advantageReal (Chain.scheme segwitLen (enc segwitTag) (dec segwitTag)
        (Redraw.oneShot aux (segwitF Lw)) allowed adm ht)
      (Unbounded.rerunFuel (Chain.scheme segwitLen (enc segwitTag) (dec segwitTag)
        (Redraw.oneShot aux (segwitF Lw)) allowed adm ht)
        (fun p => decide (Function.Injective p))) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  Unbounded.advantageReal_rerun_le _ adv _ 1 fun _ hN =>
    segwit_at_rest_wide hE4 hE Lw hm aux allowed adm ht ht10 hN adv Q hQ

/-- PQSB-segwit at rest with the real builder: about 152 bits.

    The game and the bound of `segwit_at_rest_real_wide` for `4 ≤ E ≤ 110` entries, the counts
    of `segwit_at_rest`: the builder run again, with no cap, until its commitments are pairwise
    distinct (`Unbounded.rerunFuel`), any cell order `aux`, cells whose free parts hold at least
    `2^200` scalars, signatures of `t ≤ 2^10` openings, any `allowed` and `adm`, and every
    adversary that makes at most `Q` queries: the advantage is at most `(Q + 1)·2^-152`. It is
    `segwit_at_rest_real_wide` at `E ≤ 110`. -/
theorem segwit_at_rest_real {E t : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E)))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10)
    (adv : Adversary Point Answer (Fin E → Bytes) (Sel E) Bytes t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Unbounded.advantageReal (Chain.scheme segwitLen (enc segwitTag) (dec segwitTag)
        (Redraw.oneShot aux (segwitF Lw)) allowed adm ht)
      (Unbounded.rerunFuel (Chain.scheme segwitLen (enc segwitTag) (dec segwitTag)
        (Redraw.oneShot aux (segwitF Lw)) allowed adm ht)
        (fun p => decide (Function.Injective p))) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  segwit_at_rest_real_wide hE4 (hE.trans (by norm_num)) Lw hm aux allowed adm ht ht10 adv Q hQ

end Introspection.PQSB
