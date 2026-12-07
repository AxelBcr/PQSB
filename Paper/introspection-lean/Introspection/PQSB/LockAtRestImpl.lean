import Introspection.PQSB.LegacyImpl
import Introspection.PQSB.LegacyImplValid
import Introspection.Malleable.Chain.RealFresh
import Introspection.PQSB.LockReal
import Introspection.PQSB.AtRestReal

/-! PQSB-legacy at rest against its lock script, the forger's stack read in all four slots.

    `legacy_lock_at_rest` (`ScriptAtRest.lean`) reads one opening, slot 0's. Here the reduction
    outputs every opening that Lemma impl finds (`Script.legacy_impl`, `Legacy.implExt`: slot
    0, then each slot's scalar opening and list openings, or the alias pair), `4 + t_1 + t_2 +
    t_3` components of the chain game `Chain.ValidA` with the alias `legacyAlias`, and they
    are all valid (`Legacy.cert_valid`). The bound is that of `legacy_at_rest_script`: reading
    more slots does not lower it, since one valid opening already wins at rest. What it adds is
    the bridge for every slot that the in-flight composition needs, checked inside a game.

    * `legacy_lock_at_rest_impl_real`: the real builder (`Unbounded.redrawFuel`, no cap), whose
      keys have no commitment in `Dset` (`Unbounded.redrawFuel_fresh`): at most
      `(Q + 1)·2^-150`.
    * `legacy_lock_at_rest_impl`: the builder with at most `N + 1 ≥ 8` draws per secret. A key
      whose entries all exhausted their draws can keep a commitment that reads as strict DER;
      for such a key (the reduction sees the key) the reduction outputs slot 0's opening in
      every component, which `Script.legacy_opening`'s argument (`Legacy.op0_valid`) makes
      valid. At most `(Q + 1)·2^-150`.

    The game: the forger outputs a stack after at most `Q` queries and wins when the lock
    accepts it for signature checks that obey Core's encoding rules (`legacyAcceptsCore`,
    `Script.Impl.CoreSig`); `legacy_lock_at_rest` allows any checks. Hypotheses: `L.Ok`,
    `9 ≤ S + K`, dummies of a length other than 20 (the builder's are 9 bytes). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- The PQSB-legacy lock accepts the stack `w` under `H` for signature checks that obey Core's
    encoding rules. -/
def legacyAcceptsCore (L : Script.Legacy) (pub : Bytes) (J : Fin L.K → Bytes)
    (H : Point → Answer) (p : Fin (L.S + L.K) → Bytes) (w : Script.Stack) : Prop :=
  ∃ sigOk msOk, Script.Impl.CoreSig ⟨H, sigOk, msOk⟩ ∧
    Script.AcceptsBare ⟨H, sigOk, msOk⟩ (Script.legacyLock L pub J p) w

/-- `lockAdvantage_le` with an extraction that also reads the public key. -/
theorem lockAdvantage_le_pk {X K P N S : Type} {t : ℕ} [Fintype X] [DecidableEq X]
    (sch : Scheme X Answer K P N S t) (Accepts : (X → Answer) → P → Script.Stack → Prop)
    (ext : P → Script.Stack → (Fin t → N) × (Fin t → S))
    (hext : ∀ H, ∀ k ∈ support (sch.keygen H), ∀ w, Accepts H (sch.pk k) w →
      sch.verify H (sch.pk k) (ext (sch.pk k) w).1 (ext (sch.pk k) w).2 = true)
    (adv : P → ProbComp (Forger X)) :
    lockAdvantage sch Accepts adv ≤
      advantage sch (fun p => Forger.toTree (ext p) <$> adv p) := by
  simp only [lockAdvantage, advantage, experiment, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun k hk => ?_
  refine prEvent_mono _ _ _ fun f hf => ?_
  refine ⟨_, _, _, Forger.run_toTree sch H k (ext (sch.pk k)) f Requests.empty,
    hext H k hk _ hf, ?_⟩
  rw [sch.mall_empty]
  exact Set.notMem_empty _

/-- `legacy_at_rest_script`'s scheme with the `4 + t_1 + t_2 + t_3` openings of Lemma impl,
    any request allowed, every selection admissible. -/
noncomputable abbrev legacySchemeImpl {A : Type} (L : Script.Legacy) (N Lw : ℕ)
    (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) :=
  Redraw.deployedA (T := N) (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
    (dec (legacyTag L.S L.K)) (legacyAlias L.S L.K) Dset aux (legacyF Lw n cell)
    (t := 4 + L.tsum) (fun _ _ _ => true) (fun _ => true) (by omega)

/-- The same for the real builder (its key generation is not used). -/
noncomputable abbrev legacyChainImpl {A : Type} (L : Script.Legacy) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) :=
  Chain.schemeA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
    (legacyAlias L.S L.K) (Redraw.oneShot aux (legacyF Lw n cell)) (t := 4 + L.tsum)
    (fun _ _ _ => true) (fun _ => true) (by omega)

/-- A stack that the lock accepts under Core's rules, for a key whose commitments do not read
    as strict DER, gives through `implExt` an output that the game verifies. -/
theorem legacy_valid_impl (L : Script.Legacy) (hL : L.Ok) (pub : Bytes) (J : Fin L.K → Bytes)
    (hJ : ∀ e, (J e).val.length ≠ 20) (H : Point → Answer) (p : Fin (L.S + L.K) → Bytes)
    (hpd : ∀ e, isStrictDer (p e).val = false) (w : Script.Stack)
    (hw : legacyAcceptsCore L pub J H p w) :
    ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
      (legacyAlias L.S L.K) H p (L.implExt (hL.N_pos 0) w).1 (L.implExt (hL.N_pos 0) w).2 := by
  obtain ⟨sigOk, msOk, henv, hacc⟩ := hw
  exact L.validA_implExt (hL.N_pos 0) (L.cert_valid hL pub J p ⟨H, sigOk, msOk⟩ w
    (Script.legacy_impl L hL pub J p hJ hpd ⟨H, sigOk, msOk⟩ henv w hacc))

/-- The bridge for every slot in the form that the composition with Theorem 2 takes
    (`Compose/`, `LegacyBridge`): for signature checks under Core's rules and commitments of 20
    bytes that do not read as strict DER, a stack `cs :: g` that the lock accepts gives, read
    from `g` alone (the co-signature `cs` is not read), `4 + t_1 + t_2 + t_3` openings that
    `Chain.ValidA` with the alias `legacyAlias` accepts. -/
theorem legacy_bridge (L : Script.Legacy) (hL : L.Ok) (J : Fin L.K → Bytes)
    (hJ : ∀ e, (J e).val.length ≠ 20) (env : Script.Env) (henv : Script.Impl.CoreSig env)
    (pub : Bytes) (p : Fin (L.S + L.K) → Bytes) (_h20 : ∀ e, (p e).val.length = 20)
    (hpd : ∀ e, isStrictDer (p e).val = false) (g : Script.Stack) (cs : Bytes)
    (hacc : Script.AcceptsBare env (Script.legacyLock L pub J p) (cs :: g)) :
    ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
      (legacyAlias L.S L.K) env.H p (L.implExt (hL.N_pos 0) (Script.empty :: g)).1
      (L.implExt (hL.N_pos 0) (Script.empty :: g)).2 := by
  rw [L.implExt_cons (hL.N_pos 0) Script.empty cs g]
  exact L.validA_implExt (hL.N_pos 0) (L.cert_valid hL pub J p env (cs :: g)
    (Script.legacy_impl L hL pub J p hJ hpd env henv (cs :: g) hacc))

/-- PQSB-legacy at rest against its lock script, all four slots read, real builder: about 150
    bits. For a layout with `L.Ok` and `9 ≤ S + K`, cells whose free parts hold at least
    `2^200` scalars, any co-signature key `pub`, dummies `J` of a length other than 20, and a
    forger that makes at most `Q` queries, the forger wins with probability at most
    `(Q + 1)·2^-150`; the reduction outputs every opening of the four slots. -/
theorem legacy_lock_at_rest_impl_real {A : Type} (L : Script.Legacy) (hL : L.Ok)
    (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (pub : Bytes) (J : Fin L.K → Bytes)
    (hJ : ∀ e, (J e).val.length ≠ 20)
    (adv : (Fin (L.S + L.K) → Bytes) → ProbComp (Forger Point)) (Q : ℕ)
    (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageReal (legacyChainImpl L Lw n aux cell)
        (Unbounded.redrawFuel (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell))
        (legacyAcceptsCore L pub J) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ := by
  have ht : L.tsum ≤ 400 := hL.t_le.trans (by have := hL.SK; omega)
  refine (lockAdvantageReal_le _ _ _ (L.implExt (hL.N_pos 0)) (fun M H k hk w hw => ?_)
    adv).trans ?_
  · obtain ⟨hpk, hD⟩ := Unbounded.redrawFuel_fresh _ _ _ _ _ _ M H hk
    have hpd : ∀ e, isStrictDer (k.2 e).val = false := fun e =>
      Script.not_der_of_not_mem_Dset (by rw [hpk]; exact Script.legacy_pkOf_length H _ e) (hD e)
    simp only [Chain.schemeA, Bool.true_and, decide_eq_true_eq]
    exact legacy_valid_impl L hL pub J hJ H k.2 hpd w hw
  · exact legacy_at_rest_script_real hL.SK hSK9 Lw n hm aux cell _ _ (by omega) (by omega)
      _ Q (Forger.within_map _ adv hQ)

/-- PQSB-legacy at rest against its lock script, all four slots read, at most `N + 1 ≥ 8` draws
    per secret: about 150 bits. The hypotheses and the bound are those of
    `legacy_lock_at_rest_impl_real` with the cap `N ≥ 7`. -/
theorem legacy_lock_at_rest_impl {A : Type} {N : ℕ} (L : Script.Legacy) (hL : L.Ok)
    (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))]
    (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j)) (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (hN : 7 ≤ N) (pub : Bytes) (J : Fin L.K → Bytes)
    (hJ : ∀ e, (J e).val.length ≠ 20)
    (adv : (Fin (L.S + L.K) → Bytes) → ProbComp (Forger Point)) (Q : ℕ)
    (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantage (legacySchemeImpl L N Lw n aux cell) (legacyAcceptsCore L pub J) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ := by
  have ht : L.tsum ≤ 400 := hL.t_le.trans (by have := hL.SK; omega)
  have h0 := hL.N_pos 0
  refine (lockAdvantage_le_pk _ _ (fun p w => if ∀ e, isStrictDer (p e).val = false
    then L.implExt h0 w else L.rep0Ext h0 w) (fun H k hk w hw => ?_) adv).trans ?_
  · simp only [Redraw.deployedA, Chain.schemeA, Bool.true_and, decide_eq_true_eq]
    split_ifs with hpd
    · exact legacy_valid_impl L hL pub J hJ H _ hpd w hw
    · obtain ⟨sigOk, msOk, -, x, s, hrun, -⟩ := hw
      rw [Script.legacyLock, Script.run_append] at hrun
      obtain ⟨s0, h0', -⟩ := Option.bind_eq_some_iff.mp hrun
      exact L.validA_rep0Ext h0 (L.op0_valid hL pub _ ⟨H, sigOk, msOk⟩ w
        (L.prefix_run hL pub _ ⟨H, sigOk, msOk⟩ w s0 h0').1)
  · refine legacy_at_rest_script hL.SK hSK9 Lw n hm aux cell _ _ (by omega) (by omega) hN _ Q
      fun p a ha => ?_
    rw [support_map, Set.mem_image] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    exact Forger.within_toTree _ (hQ p f hf)

end Introspection.PQSB
