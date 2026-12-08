import Introspection.Compose.LockReal
import Introspection.Compose.Legacy
import Introspection.Malleable.CommitRevealChainReal
import Introspection.PQSB.LegacyImplGame
import Introspection.Compose.SegwitBridge
import Introspection.PQSB.LockAtRestImpl

/-! Security in flight with the real builders, which draw again until they accept: the
    in-flight theorems of `Compose/Segwit.lean` and `Compose/Legacy.lean` for the builders of
    `Malleable/Chain/RealBasic.lean`, with no cap, as `PQSB/LockReal.lean` does it at rest.

    The game (`Construction.flightAdvantageReal`, the supremum over the fuel of the win
    against the builder with that fuel) and the real-builder theorem for any lock script,
    `lock_in_flight_real`, are in `Compose/LockReal.lean`.

    * `segwit_lock_in_flight_real`: PQSB-segwit, its builder run again until its commitments
      are pairwise distinct (`Unbounded.rerunFuel`), with no cap on the runs: the bound of
      `segwit_lock_in_flight`,
      `Γ·(Qh + Qs + 1)·2^-152 + (Qh + 1)·2^-152 + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α`. It is
      `lock_in_flight_real` at the lock with pins (`SegwitBridge.toLock`).
    * `legacy_lock_in_flight_real`: PQSB-legacy, each secret drawn again until its commitment
      neither reads as a strict DER signature nor repeats an earlier one
      (`Unbounded.redrawFuel`), with no cap on the draws: the bound of `legacy_lock_in_flight`
      without its last term `δ`,
      `Γ·(Qh + Qs + 1)·2^-150 + (Qh + 1)·2^-150 + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α`.
    * `segwit_lock_in_flight_real_keys`: `segwit_lock_in_flight_real` with the selection
      argument proved, as `segwit_lock_in_flight_keys` (`Compose/SegwitFlight.lean`) does for
      the capped builder: `ext := segwitExtAll` (the pool rule, `segwit_bridge`) and signature
      checks that obey Core's key rule (`Script.KeyLen`); no bridge hypothesis.
    * `legacy_lock_in_flight_real_impl`: `legacy_lock_in_flight_real` with Lemma impl for every
      repetition (`legacy_bridge`): `ext g := implExt (empty :: g)`, `t = 4 + L.tsum`, signature
      checks that obey Core's encoding rules (`Script.Impl.CoreSig`); no bridge hypothesis. It
      carries whatever `legacy_bridge` carries.

    Why `δ` goes. The capped builder keeps its last draw of a secret when all of its `N + 1`
    draws are refused, and that commitment may read as strict DER; the bridge of Lemma impl
    needs commitments that do not (`KeyOk`), hence `δ`, the probability of such a key. The real
    builder never returns one: a key of fuel `n` is the selection of a table of candidates in
    which no entry is exhausted (`Unbounded.prEvent_redrawFuel`), and that selection refuses
    every commitment of `Dset` (`Redraw.accepts_sel`), the 20-byte strings that read as
    strict DER (`Script.not_der_of_not_mem_Dset`). So `KeyOk` is proved for every key that
    counts, and the theorem takes `hbridge` for `KeyOk p := ∀ e, isStrictDer (p e).val =
    false` and has no `δ`.

    Proof. For each fuel, a win against the real builder is a win against the capped
    construction with the same number of draws, and the capped theorems hold for every cap
    (`segwit_lock_in_flight` for `N ≥ 1`; for PQSB-legacy the joint form
    `flight_joint_le_of_base` with `KeyOk` and the cap `N ≥ 7` of `legacy_at_rest_script`).
    PQSB-segwit: `lock_in_flight_real` (`Compose/LockReal.lean`: the fuel-`n` builder is `retry n`
    with a refused last draw turned into no key, `flightAdvantageOpt_untilOk_le`). PQSB-legacy:
    the fuel-`n` builder is the capped builder on the runs with no exhausted entry
    (`flightAdvantageOpt_redrawFuel_le`, from `Unbounded.prEvent_redrawFuel`, the form of
    `Unbounded.advantageOpt_redraw_eq` for any continuation). The wins of a fuel increase with
    the fuel, so the supremum over the fuel obeys the bound that every large fuel obeys
    (`flightAdvantageReal_le`).

    Hypotheses. Those of the capped theorems without the cap and, for PQSB-legacy, with
    `KeyOk` fixed. `hα` and `hΓ` are stated for the construction on the chain scheme whose key
    generation is not used (`segwitConReal`, `legacyConReal`); `Simulatable` reads the key
    generation nowhere (`simulatable_of_congr`), nor does `ForgerBound`, so they are those of
    the capped constructions at every cap.

    The Favilla KEY has no real-builder form. It has no loop to run again: its derivation
    tries each scalar at most `C + 1` times (66 in `pqv.c`) and returns an error, not a new
    draw, when every try is refused. `favilla_key_lock_in_flight_joint` and
    `favilla_key_lock_in_flight` count wins jointly with the event that it returns the vault
    (`Vault.made`), so they already are the statements for the KEY as built, with the cap of
    its code.

    What stays outside the model, as at rest (`PQSB/AtRestReal.lean`): the law of a loop that
    never stops is defined as the supremum over the fuel, not derived (Lean has no unbounded
    loop); the list loop of `legacy_four.py` has a budget of draws for the whole list, against
    one loop per list secret here, and the suprema agree (`Chain/RealFuel.lean`); the cell
    shuffles of PQSB-legacy are drawn before all the secrets (`aux`). The signer is that of the
    paper's Appendix F, as in `Compose/Segwit.lean`, which also says where the deployed
    signers stand. -/
namespace Introspection.Malleable.Chain.Unbounded
open OracleComp OracleSpec
open scoped ENNReal

section redraw
variable {A R B D Y : Type} {E : ℕ} [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)

/-- The real PQSB-legacy builder with fuel `N`, followed by any continuation `G` of the key, is
    the builder with `N + 1` candidates per entry drawn up front (`Redraw.bigSecrets`) followed
    by `G` on the key `Redraw.deployedKey`, on the runs in which no entry is exhausted. With
    `G` the adversary and the win, this is `advantageOpt_redraw_eq`. -/
theorem prEvent_redrawFuel (H : D → Y) (N : ℕ)
    (G : (Fin E → B) × (Fin E → B) → ProbComp Prop) :
    prEvent (redrawFuel len enc dec Dset aux f N H >>= fun o => o.elim (pure False) G) =
      prEvent (Redraw.bigSecrets (T := N) aux f >>= fun x =>
        (fun p => ¬ Redraw.Exhausted Dset (Redraw.comOf len enc dec H x) ∧ p) <$>
          G (Redraw.deployedKey len enc dec Dset H x)) := by
  simp only [redrawFuel, Redraw.bigSecrets, bind_assoc, pure_bind]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun a => ?_
  rw [prEvent_drawUpTo]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
  by_cases hX : Redraw.Exhausted Dset (Redraw.comOf len enc dec H fun c => f a (Redraw.ent c) (r c))
  · rw [scanUpTo_of_exhausted len enc dec Dset H _ hX]
    simp [hX]
  · rw [scanUpTo_of_not_exhausted len enc dec Dset H _ hX]
    simp [hX, Redraw.deployedKey]

end redraw
end Introspection.Malleable.Chain.Unbounded

namespace Introspection.Script
open OracleComp OracleSpec Malleable Introspection.Malleable.Chain
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

namespace Construction
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

section redraw
variable {A Rs B : Type} {E : ℕ} [SampleableType Rs] [DecidableEq B]

/-- A win in flight against the real PQSB-legacy builder with fuel `n` is a win against the
    construction with `n + 1` candidates per entry drawn up front (`Redraw.deployedKey`),
    jointly with the event `ev` of its key, when `ev` holds for the key of every run in which
    no entry is exhausted. -/
theorem flightAdvantageOpt_redrawFuel_le
    (c c' : Construction X V ((Fin E → B) × (Fin E → B)) (Fin E → B) N S t W G)
    (hs : c'.search = c.search) (hp : ∀ k, c'.base.pk k = c.base.pk k)
    (len : Fin E → ℕ) (enc : Fin E → ℕ → B → X) (dec : Fin E → ℕ → V → B) (Dset : Finset B)
    (aux : ProbComp A) (f : A → Fin E → Rs → B) (n : ℕ)
    (hk : ∀ H, c'.base.keygen H = (do
      let x ← Redraw.bigSecrets (T := n) aux f
      return Redraw.deployedKey len enc dec Dset H x))
    (ev : ((Fin E → B) × (Fin E → B)) → Prop)
    (hev : ∀ H (x : Fin (E * (n + 1)) → B),
      ¬ Redraw.Exhausted Dset (Redraw.comOf len enc dec H x) →
        ev (Redraw.deployedKey len enc dec Dset H x))
    (T : ℕ) (Acc : (X → V) → (Fin E → B) → W → G → Prop)
    (adv : Adversary X V (Fin E → B) M R W G) :
    c.flightAdvantageOpt (Unbounded.redrawFuel len enc dec Dset aux f n) T Acc adv ≤
      c'.flightAdvantageJoint ev T Acc adv := by
  simp only [flightAdvantageOpt, flightAdvantageJoint, experiment, prEvent_norm, hk, hp,
    flightWins_congr c c' hs hp]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun chal _ => ?_
  rw [Unbounded.prEvent_redrawFuel]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  by_cases hX : Redraw.Exhausted Dset (Redraw.comOf len enc dec H x)
  · simp [hX]
  · simp [hX, hev H x hX]

end redraw

end Construction
end Introspection.Script

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-! ## PQSB-segwit -/

/-- Construction 2 on PQSB-segwit against the real builder: `segwitCon` on `segwitChainT`. -/
noncomputable abbrev segwitConReal {W : Type} {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (h c : ℕ) (ht : 0 < h + c) (chk : Checks W)
    (pub : Bytes) (lims : List ℕ)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitChainT Lw aux (h + c) ht).sign H k i ((ext g).1 i)) :=
  Script.Construction.ofLock (segwitChainT Lw aux (h + c) ht) (segwitFlight chk pub lims c)
    search ext hs

/-- PQSB-segwit in flight with the real builder: `lock_in_flight_real` at the lock with pins, for
    the `E ≤ 110` of `segwit_at_rest`. -/
theorem segwit_lock_in_flight_real {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] {E h c : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (ht : 0 < h + c) (ht10 : h + c ≤ 2 ^ 10)
    (chk : Checks W) (EnvOk : Script.Env → Prop) (henv : ∀ H w, EnvOk (chk.env H w))
    (pub : Bytes) (lims : List ℕ) (hlims : lims.length = h)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hbridge : SegwitBridge EnvOk E h c ext)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitChainT Lw aux (h + c) ht).sign H k i ((ext g).1 i))
    (sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack W)
    (α Γ : ℝ≥0∞) (hα : (segwitConReal Lw aux h c ht chk pub lims search ext hs).ForgerBound α)
    (hΓ : (segwitConReal Lw aux h c ht chk pub lims search ext hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitConReal Lw aux h c ht chk pub lims search ext hs).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT Lw aux (h + c) ht)
          fun p => decide (Function.Injective p))
        T (segwitFlight chk pub lims c) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  lock_in_flight_real hE4 (hE.trans (by norm_num)) Lw hm aux ht ht10 chk EnvOk henv
    (fun p => Script.segwitLock p pub lims c) ext (hbridge.toLock pub lims hlims) search hs sim α
    Γ hα hΓ T Qc Qh Qs hsim adv hadv

/-! ## PQSB-legacy -/

/-- `legacy_at_rest_script`'s chain scheme with `t` components before the redraws: `legacyBase`
    with its key generation not used against the real builder, whose keys come from
    `Unbounded.redrawFuel`. -/
noncomputable abbrev legacyChainT {A : Type} (L : Script.Legacy) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (t : ℕ) (ht : 0 < t) :=
  Chain.schemeA (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K))
    (legacyAlias L.S L.K) (Redraw.oneShot aux (legacyF Lw n cell)) (t := t)
    (fun _ _ _ => true) (fun _ => true) ht

/-- Construction 2 on PQSB-legacy against the real builder: `legacyCon` on `legacyChainT`. -/
noncomputable abbrev legacyConReal {W A : Type} (L : Script.Legacy) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (t : ℕ) (ht : 0 < t) (chk : Checks W) (pub : Bytes)
    (J : Fin L.K → Bytes)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) → W →
      Option Script.Stack)
    (ext : Script.Stack → (Fin t → Sel (L.S + L.K)) × (Fin t → Bytes))
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (legacyChainT L Lw n aux cell t ht).sign H k i ((ext g).1 i)) :=
  Script.Construction.ofLock (legacyChainT L Lw n aux cell t ht) (legacyFlight chk L pub J)
    search ext hs

/-- PQSB-legacy in flight with the real builder: `legacy_lock_in_flight` for each secret drawn
    again until its commitment neither reads as strict DER nor repeats an earlier one, with no
    cap on the draws, and without the term `δ`: the real builder never returns a commitment
    that reads as strict DER, so the bridge `hbridge` is for `KeyOk p := ∀ e, isStrictDer
    (p e).val = false`, which every key that counts satisfies. -/
theorem legacy_lock_in_flight_real {W M R A : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] (L : Script.Legacy)
    (hSK : L.S + L.K ≤ 400) (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (t : ℕ) (ht : 0 < t)
    (ht10 : t ≤ 2 ^ 10) (chk : Checks W) (EnvOk : Script.Env → Prop)
    (henv : ∀ H w, EnvOk (chk.env H w)) (pub : Bytes) (J : Fin L.K → Bytes)
    (ext : Script.Stack → (Fin t → Sel (L.S + L.K)) × (Fin t → Bytes))
    (hbridge : LegacyBridge L EnvOk (fun p => ∀ e, isStrictDer (p e).val = false) J t ext)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) → W →
      Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (legacyChainT L Lw n aux cell t ht).sign H k i ((ext g).1 i))
    (sim : Script.Simulator Point Answer (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes t
      Script.Stack W)
    (α Γ : ℝ≥0∞)
    (hα : (legacyConReal L Lw n aux cell t ht chk pub J search ext hs).ForgerBound α)
    (hΓ : (legacyConReal L Lw n aux cell t ht chk pub J search ext hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin (L.S + L.K) → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyConReal L Lw n aux cell t ht chk pub J search ext hs).flightAdvantageReal
        (Unbounded.redrawFuel (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell))
        T (legacyFlight chk L pub J) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) := by
  refine Script.Construction.flightAdvantageReal_le _ (fun N H G =>
    Unbounded.redrawFuel_mono (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
      (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell) N H G) T _ adv 7 fun N hN => ?_
  have hs' : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (legacyBase L N Lw n aux cell t ht).sign H k i ((ext g).1 i) := hs
  have hev : ∀ H (x : Fin ((L.S + L.K) * (N + 1)) → Bytes),
      ¬ Redraw.Exhausted Dset (Redraw.comOf (legacyLen L.S L.K)
        (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H x) →
      (fun k => ∀ e, isStrictDer (((legacyBase L N Lw n aux cell t ht).pk k) e).val = false)
        (Redraw.deployedKey (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset H x) := fun H x hX e =>
    Script.not_der_of_not_mem_Dset (Script.legacy_pkOf_length H _ e) fun hD =>
      (Redraw.accepts_sel Dset _ hX).2 e (Or.inl hD)
  refine (Script.Construction.flightAdvantageOpt_redrawFuel_le
    (legacyConReal L Lw n aux cell t ht chk pub J search ext hs)
    (legacyCon L N Lw n aux cell t ht chk pub J search ext hs') rfl (fun _ => rfl)
    (legacyLen L.S L.K) (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) Dset aux
    (legacyF Lw n cell) N (fun _ => rfl)
    (fun k => ∀ e, isStrictDer (((legacyBase L N Lw n aux cell t ht).pk k) e).val = false)
    hev T (legacyFlight chk L pub J) adv).trans ?_
  refine ((legacyCon L N Lw n aux cell t ht chk pub J search ext hs').flight_joint_le_of_base
    (fun k => ∀ e, isStrictDer (((legacyBase L N Lw n aux cell t ht).pk k) e).val = false)
    (legacyFlight chk L pub J)
    (Script.Construction.ofLock_accepts _ _ _ _ _ _
      (legacy_flight_valid L N Lw n aux cell t ht chk EnvOk henv
        (fun p => ∀ e, isStrictDer (p e).val = false) pub J ext hbridge))
    (fun Q => ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹)
    (fun B Q hB => (Malleable.advantageJoint_le _ _ B).trans
      (legacy_at_rest_script hSK hSK9 Lw n hm aux cell _ _ ht ht10 hN B Q hB))
    sim α Γ hα
    (Script.Construction.simulatable_of_congr
      (legacyConReal L Lw n aux cell t ht chk pub J search ext hs)
      (legacyCon L N Lw n aux cell t ht chk pub J search ext hs') rfl (fun _ => rfl) rfl rfl rfl
      hΓ) T Qc Qh Qs hsim adv hadv).trans ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (prEvent_le_one _))

/-! ## With the selection argument proved -/

/-- PQSB-segwit in flight with the real builder, the selection argument proved:
    `segwit_lock_in_flight_real` for `ext := segwitExtAll` (the pool rule, `segwit_bridge`) and
    signature checks that obey Core's key rule, as `segwit_lock_in_flight_keys` is for the
    capped builder. The layout has a position, at most as many pins as positions and at most
    `E` components. -/
theorem segwit_lock_in_flight_real_keys {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] {E h c : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hh : 0 < h) (hc : c ≤ h) (hn : h + c ≤ E)
    (ht : 0 < h + c) (chk : Checks W) (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (pub : Bytes)
    (lims : List ℕ) (hlims : lims.length = h)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (segwitExtAll (by omega) h c g).2 = fun i =>
        (segwitChainT Lw aux (h + c) ht).sign H k i ((segwitExtAll (by omega) h c g).1 i))
    (sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack W)
    (α Γ : ℝ≥0∞)
    (hα : (segwitConReal Lw aux h c ht chk pub lims search (segwitExtAll (by omega) h c)
      hs).ForgerBound α)
    (hΓ : (segwitConReal Lw aux h c ht chk pub lims search (segwitExtAll (by omega) h c)
      hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitConReal Lw aux h c ht chk pub lims search (segwitExtAll (by omega) h c)
        hs).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT Lw aux (h + c) ht)
          fun p => decide (Function.Injective p))
        T (segwitFlight chk pub lims c) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  segwit_lock_in_flight_real hE4 hE Lw hm aux ht (by omega) chk
    (fun env => Script.KeyLen env.sigOk) (fun _ w => henv w) pub lims hlims _
    (segwit_bridge _ hh hc hn (lt_of_le_of_lt (show E + 3 * h + 1 ≤ 441 by omega)
      (by norm_num))) search hs sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv

/-- PQSB-legacy in flight with the real builder, Lemma impl for every repetition:
    `legacy_lock_in_flight_real` for `ext g := implExt (empty :: g)`, `t = 4 + L.tsum`
    components and signature checks that obey Core's encoding rules (`legacy_bridge`), for a
    layout with `L.Ok` and dummies `J` that are not 20 bytes long, as
    `legacy_lock_at_rest_impl_real` at rest. It carries what `legacy_bridge` carries. -/
theorem legacy_lock_in_flight_real_impl {W M R A : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R] (L : Script.Legacy)
    (hL : L.Ok) (hSK9 : 9 ≤ L.S + L.K) (Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (chk : Checks W)
    (henv : ∀ H w, Script.Impl.CoreSig (chk.env H w)) (pub : Bytes) (J : Fin L.K → Bytes)
    (hJ : ∀ e, (J e).val.length ≠ 20)
    (search : (Point → Answer) → (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes) → W →
      Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (L.implExt (hL.N_pos 0) (Script.empty :: g)).2 = fun i =>
        (legacyChainT L Lw n aux cell (4 + L.tsum) (by omega)).sign H k i
          ((L.implExt (hL.N_pos 0) (Script.empty :: g)).1 i))
    (sim : Script.Simulator Point Answer (Fin (L.S + L.K) → Bytes) (Sel (L.S + L.K)) Bytes
      (4 + L.tsum) Script.Stack W)
    (α Γ : ℝ≥0∞)
    (hα : (legacyConReal L Lw n aux cell (4 + L.tsum) (by omega) chk pub J search
      (fun g => L.implExt (hL.N_pos 0) (Script.empty :: g)) hs).ForgerBound α)
    (hΓ : (legacyConReal L Lw n aux cell (4 + L.tsum) (by omega) chk pub J search
      (fun g => L.implExt (hL.N_pos 0) (Script.empty :: g)) hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin (L.S + L.K) → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (legacyConReal L Lw n aux cell (4 + L.tsum) (by omega) chk pub J search
        (fun g => L.implExt (hL.N_pos 0) (Script.empty :: g)) hs).flightAdvantageReal
        (Unbounded.redrawFuel (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
          (dec (legacyTag L.S L.K)) Dset aux (legacyF Lw n cell))
        T (legacyFlight chk L pub J) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 150)⁻¹ +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) :=
  legacy_lock_in_flight_real L hL.SK hSK9 Lw n hm aux cell _ (by omega)
    (by have := hL.t_le; have := hL.SK; omega) chk Script.Impl.CoreSig henv pub J _
    (fun env henv' pub p h20 hpd g cs hacc =>
      legacy_bridge L hL J hJ env henv' pub p h20 hpd g cs hacc)
    search hs sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv

end Introspection.PQSB
