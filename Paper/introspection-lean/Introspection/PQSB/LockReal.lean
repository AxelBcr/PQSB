import Introspection.PQSB.ScriptAtRest
import Introspection.Malleable.CommitRevealChainReal

/-! The lock scripts at rest with the real builders, which draw again until they accept:
    `ScriptAtRest.lean` with the builders of `Chain/RealBasic.lean`.

    The game is that of `ScriptAtRest.lean` (a forger outputs the stack for the lock script
    after at most `Q` queries and wins when the lock accepts it) against the real builder,
    whose law is the supremum over the fuel `M` of the law of its fuel-`M` program; a run that
    returns no key gives no win (`lockAdvantageReal`, as `Unbounded.advantageReal`).

    * `segwit_lock_at_rest_real`: PQSB-segwit, its builder run again until the commitments are
      pairwise distinct (`Unbounded.rerunFuel`), with no cap: at most `(Q + 1)·2^-152`.
    * `legacy_lock_at_rest_real`: PQSB-legacy, each secret drawn again until it is accepted
      (`Unbounded.redrawFuel`), with no cap: at most `(Q + 1)·2^-150`.

    The hypotheses are those of `segwit_lock_at_rest` and `legacy_lock_at_rest` without the
    cap, and those of `segwit_at_rest_real` and `legacy_at_rest_real`.

    Proof. The bridge of `ScriptAtRest.lean` holds for each oracle and each key: a stack that
    the lock accepts gives, read without a query, an opening that the scheme verifies. So for
    each fuel the forger's win is a win of `Forger.toTree ext` against the same fuel-`M`
    builder, and the supremum over the fuel passes through (`lockAdvantageReal_le`). The
    bounds against the real builders follow from those with a cap
    (`Unbounded.advantageReal_rerun_le`, `Unbounded.advantageReal_redraw_le`), as in
    `AtRestReal.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- The probability that the forger wins at rest against the lock and a builder `kg` with
    fuel that may return no key: the supremum over the fuel `M` of the probability that
    `kg M` returns a key and the lock accepts the forger's stack; a run that returns `none`
    gives no win, as in `Unbounded.advantageReal`. -/
noncomputable def lockAdvantageReal {X K P N S : Type} {t : ℕ} [Fintype X] [DecidableEq X]
    (sch : Scheme X Answer K P N S t) (kg : ℕ → (X → Answer) → ProbComp (Option K))
    (Accepts : (X → Answer) → P → Script.Stack → Prop) (adv : P → ProbComp (Forger X)) :
    ℝ≥0∞ :=
  ⨆ M, prEvent ($ᵗ (X → Answer) >>= fun H => kg M H >>= fun o =>
    o.elim (pure False) fun k =>
      (fun f : Forger X => Accepts H (sch.pk k) (f.out H)) <$> adv (sch.pk k))

/-- For each fuel, a stack that the lock accepts gives through `ext` a pair that `sch`
    verifies, so the forger's win is a win of `Forger.toTree ext` against the same builder,
    with the same queries; the supremum over the fuel passes through. -/
theorem lockAdvantageReal_le {X K P N S : Type} {t : ℕ} [Fintype X] [DecidableEq X]
    (sch : Scheme X Answer K P N S t) (kg : ℕ → (X → Answer) → ProbComp (Option K))
    (Accepts : (X → Answer) → P → Script.Stack → Prop)
    (ext : Script.Stack → (Fin t → N) × (Fin t → S))
    (hext : ∀ M H k, some k ∈ support (kg M H) → ∀ w, Accepts H (sch.pk k) w →
      sch.verify H (sch.pk k) (ext w).1 (ext w).2 = true)
    (adv : P → ProbComp (Forger X)) :
    lockAdvantageReal sch kg Accepts adv ≤
      Unbounded.advantageReal sch kg (fun p => Forger.toTree ext <$> adv p) := by
  refine iSup_mono fun M => ?_
  unfold Unbounded.advantageOpt
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun o ho => ?_
  rcases o with _ | k
  · exact le_rfl
  · simp only [Option.elim, prEvent_norm]
    refine prEvent_mono _ _ _ fun f hf => ?_
    refine ⟨_, _, _, Forger.run_toTree sch H k ext f Requests.empty, hext M H k ho _ hf, ?_⟩
    rw [sch.mall_empty]
    exact Set.notMem_empty _

/-- A value that the loop returns is a draw. -/
theorem mem_support_untilOk {α : Type} {draw : ProbComp α} {ok : α → Bool} {x : α} :
    ∀ {n : ℕ}, some x ∈ support (Unbounded.untilOk draw ok n) → x ∈ support draw
  | 0, h => by
    simp only [Unbounded.untilOk, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨y, hy, h⟩ := h
    split_ifs at h
    · obtain rfl := Option.some.inj h
      exact hy
  | n + 1, h => by
    simp only [Unbounded.untilOk, mem_support_bind_iff] at h
    obtain ⟨y, hy, h⟩ := h
    split_ifs at h
    · rw [mem_support_pure_iff] at h
      obtain rfl := Option.some.inj h
      exact hy
    · exact mem_support_untilOk h

/-- PQSB-segwit at rest against its lock script, with the real builder: about 152 bits.

    The game is `segwit_lock_at_rest`'s against the builder of `segwit_at_rest_real`
    (`p2wsh.Lock.generate` run again, under the same hash functions, until its commitments are
    pairwise distinct, with no cap on the runs; its law is the supremum over the fuel, and a
    run that never stops gives no win). For `4 ≤ E ≤ 110` commitments, any cell order `aux`,
    cells whose free parts hold at least `2^200` scalars, any ordinary key `pub`, any lengths
    `lims` of `T` (at least one position) and `c ≥ 1` pins, the forger wins with probability
    at most `(Q + 1)·2^-152`. -/
theorem segwit_lock_at_rest_real {E c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (pub : Bytes) (lims : List ℕ) (hc : 0 < c)
    (hh : 0 < lims.length) (adv : (Fin E → Bytes) → ProbComp (Forger Point)) (Q : ℕ)
    (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageReal (segwitChain Lw aux)
        (Unbounded.rerunFuel (segwitChain Lw aux) fun p => decide (Function.Injective p))
        (segwitAccepts pub lims c) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  refine (lockAdvantageReal_le (segwitChain Lw aux) _ _ (segwitExt (E := E) (by omega))
    (fun _ H k hk => segwit_hext hE4 hE Lw aux pub lims hc hh H k (mem_support_untilOk hk))
    adv).trans ?_
  refine Unbounded.advantageReal_rerun_le (segwitChain Lw aux) _
    (fun p => decide (Function.Injective p)) 1 fun N hN => ?_
  exact segwit_at_rest hE4 hE Lw hm aux _ _ Nat.one_pos (by norm_num) hN _ Q
    (Forger.within_map _ adv hQ)

/-- `legacy_at_rest`'s chain scheme with one opening, any request allowed, every selection
    admissible; its key generation is not used, the keys come from `Unbounded.redrawFuel`. -/
noncomputable abbrev legacyChain {A : Type} (L : Script.Legacy) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) :=
  Chain.scheme (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
    (Redraw.oneShot aux (legacyF Lw n cell)) (t := 1) (fun _ _ _ => true) (fun _ => true)
    Nat.one_pos

/-- PQSB-legacy at rest against its lock script, with the real builder: about 150 bits.

    The game is `legacy_lock_at_rest`'s against the builder of `legacy_at_rest_real`
    (`legacy_four.Lock.generate`, which draws the secret of each entry, in order, until its
    commitment neither reads as a strict DER signature nor repeats an earlier one, with no
    cap on the draws; its law is the supremum over the fuel, and a run that never stops gives
    no win). For a layout `L` with `9 ≤ S + K ≤ 400` entries and at least one scalar in
    vector 0, any cells whose free parts hold at least `2^200` scalars, any co-signature key
    `pub` and dummy signatures `J`, the forger wins with probability at most
    `(Q + 1)·2^-150`. -/
theorem legacy_lock_at_rest_real {A : Type} (L : Script.Legacy) (hSK : L.S + L.K ≤ 400)
    (hSK9 : 9 ≤ L.S + L.K) (h0 : 0 < L.N 0) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes)
    (J : Fin L.K → Bytes) (adv : (Fin (L.S + L.K) → Bytes) → ProbComp (Forger Point))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageReal (legacyChain L Lw n aux cell)
        (Unbounded.redrawFuel (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell))
        (legacyAccepts L pub J) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ := by
  refine (lockAdvantageReal_le (legacyChain L Lw n aux cell) _ _ (legacyExt L h0)
    (fun _ H k _ w hw => legacy_hext L hSK h0 0 Lw n aux cell pub J H k w hw) adv).trans ?_
  exact Unbounded.advantageReal_redraw_le _ _ _ _ _ _ _ _ _ _ 7 fun N hN =>
    legacy_at_rest hSK hSK9 Lw n hm aux cell _ _ Nat.one_pos (by norm_num) hN _ Q
      (Forger.within_map _ adv hQ)

end Introspection.PQSB
