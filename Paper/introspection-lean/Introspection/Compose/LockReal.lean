import Introspection.Compose.LockFlight
import Introspection.Malleable.CommitRevealChainReal

/-! A lock in flight against the real builder, which draws again until it accepts: the game
    (`Construction.flightAdvantageReal`) and `lock_in_flight_real`, `lock_in_flight` for the
    builder of `Malleable/Chain/RealBasic.lean`, with no cap, as `PQSB/LockReal.lean` does it
    at rest.

    The game. `Construction.flightAdvantageReal c kg T Acc adv` is the supremum over the fuel
    `n` of `flightAdvantageOpt c (kg n) T Acc adv`: the probability that the builder `kg n`,
    the real builder with fuel `n`, returns a key and that the forger wins in flight against
    it, in the game of `Construction.flightAdvantage` (the oracle `H`, the challenge table,
    the key, the forger, the signer with at most `T` rounds of uniform nonces, and a win when
    the lock accepts). A run that returns no key gives no win, as in `Unbounded.advantageReal`.
    The key generation of `c.base` is not used: the keys come from `kg`, and `c` supplies the
    search, the public key and the signing.

    * `lock_in_flight_real`: any lock, its builder run again until its commitments are
      pairwise distinct (`Unbounded.rerunFuel`), with no cap on the runs: the bound of
      `lock_in_flight`,
      `Γ·(Qh + Qs + 1)·2^-152 + (Qh + 1)·2^-152 + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α`.
      `segwit_lock_in_flight_real` (`Compose/Real.lean`) is its instance at the lock with
      pins.

    Proof. For each fuel, a win against the real builder is a win against the capped
    construction with the same number of draws, and the capped theorem holds for every cap
    (`lock_in_flight` for `N ≥ 1`): the fuel-`n` builder is `retry n` with a refused last draw
    turned into no key (`flightAdvantageOpt_untilOk_le`, from `Unbounded.untilOk_retry`). The
    wins of a fuel increase with the fuel, so the supremum over the fuel obeys the bound that
    every large fuel obeys (`flightAdvantageReal_le`).

    Hypotheses. Those of `lock_in_flight` without the cap. `hα` and `hΓ` are stated for the
    construction on the chain scheme whose key generation is not used (`lockConReal`);
    `Simulatable` reads the key generation nowhere (`simulatable_of_congr`), nor does
    `ForgerBound`, so they are those of the capped construction at every cap.

    What stays outside the model, as at rest (`PQSB/AtRestReal.lean`): the law of a loop that
    never stops is defined as the supremum over the fuel, not derived (Lean has no unbounded
    loop). -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable Introspection.Malleable.Chain
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

/-- A simulator tree runs the same against two schemes that allow and sign alike. -/
theorem SimTree.run_congr {α : Type} (sch sch' : Scheme X V K P N S t)
    (ha : sch'.allowed = sch.allowed) (hsg : sch'.sign = sch.sign) (H : X → V) (k : K)
    (s : SimTree X V N S t α) (τ : Requests N S t) :
    s.run sch' H k τ = s.run sch H k τ := by
  induction s generalizing τ with
  | done out => rfl
  | query x next ih => exact ih _ τ
  | request i n next ih => simp only [SimTree.run, ha, hsg, ih]

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- Two constructions with the same search and public key win alike in flight. -/
theorem flightWins_congr (c' : Construction X V K P N S t W G) (hs : c'.search = c.search)
    (hp : ∀ k, c'.base.pk k = c.base.pk k) {T : ℕ} (Acc : (X → V) → P → W → G → Prop)
    (H : X → V) (chal : M × R → W) (k : K) (ρs : Fin T → R) (a : Tree X V M R W G) :
    c'.flightWins Acc H chal k ρs a ↔ c.flightWins Acc H chal k ρs a := by
  have hr : ∀ H k (l : List (R × W)), c'.rounds H k l = c.rounds H k l := by
    intro H k l
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨ρ, w⟩ := x
      simp only [Construction.rounds, hs, ih]
  have hsg : ∀ H (chal : M × R → W) k m (ρs : Fin T → R),
      c'.sign H chal k m ρs = c.sign H chal k m ρs := by
    intro H chal k m ρs
    simp only [Construction.sign, hr]
  unfold flightWins
  cases a.run H chal with
  | output m ρ g => simp only [hp]
  | request m next => simp only [hsg, hp]

/-- Simulatability reads the key generation of the base scheme nowhere: it passes to a
    construction with the same search, public key, allowed requests, signing and payloads. -/
theorem simulatable_of_congr [SampleableType W] (c' : Construction X V K P N S t W G)
    (hs : c'.search = c.search) (hp : ∀ k, c'.base.pk k = c.base.pk k)
    (ha : c'.base.allowed = c.base.allowed) (hsg : c'.base.sign = c.base.sign)
    (hbo : c'.baseOf = c.baseOf) {sim : Simulator X V P N S t G W} {Γ : ℝ≥0∞}
    (h : c.Simulatable sim Γ) : c'.Simulatable sim Γ := by
  have hso : ∀ H k s, c'.simOut H k s = c.simOut H k s := fun H k s => by
    simp only [simOut, SimTree.run_congr c.base c'.base ha hsg]
  refine ⟨fun H k s hs' => ?_, fun H k E => ?_⟩
  · rw [hp] at hs'
    obtain ⟨g, w, hg⟩ := h.requests H k s hs'
    have hfull : c'.full g = c.full g := by
      show (fun i => some ((c'.baseOf g).1 i, (c'.baseOf g).2 i)) =
        fun i => some ((c.baseOf g).1 i, (c.baseOf g).2 i)
      rw [hbo]
    exact ⟨g, w, by rw [SimTree.run_congr c.base c'.base ha hsg, hfull]; exact hg⟩
  · simpa only [hs, hp, hso] using h.dominates H k E

variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- The probability that the builder `kg`, which may return no key, returns a key and that the
    forger wins in flight against it: `flightAdvantage` with the key from `kg` (the key
    generation of `c.base` is not used); a run that returns `none` gives no win. -/
noncomputable def flightAdvantageOpt (kg : (X → V) → ProbComp (Option K)) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  prEvent ($ᵗ (X → V) >>= fun H => $ᵗ (M × R → W) >>= fun chal => kg H >>= fun o =>
    o.elim (pure False) fun k => adv (c.base.pk k) >>= fun a =>
      (fun ρs => c.flightWins Acc H chal k ρs a) <$> ($ᵗ (Fin T → R)))

/-- The probability that the forger wins in flight against the real builder, the program that
    loops until it accepts: its law is the supremum over the fuel `n` of the law of its
    fuel-`n` program `kg n`, which returns no key when its fuel runs out (`Unbounded.advantageReal`,
    `Chain/RealBasic.lean`). -/
noncomputable def flightAdvantageReal (kg : ℕ → (X → V) → ProbComp (Option K)) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  ⨆ n, c.flightAdvantageOpt (kg n) T Acc adv

/-- Against the builder `untilOk draw ok n` (the real builder run again until `ok` accepts,
    with fuel `n`), a win in flight is a win with an accepted key against a construction whose
    key generation is `retry n draw ok`, which keeps its last draw even if it is refused. -/
theorem flightAdvantageOpt_untilOk_eq (c' : Construction X V K P N S t W G)
    (hs : c'.search = c.search) (hp : ∀ k, c'.base.pk k = c.base.pk k)
    (draw : (X → V) → ProbComp K) (ok : K → Bool) (n : ℕ)
    (hk : ∀ H, c'.base.keygen H = retry n (draw H) ok) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : Adversary X V P M R W G) :
    c.flightAdvantageOpt (fun H => Unbounded.untilOk (draw H) ok n) T Acc adv =
      Pr{let w ← c'.experiment T adv}[
        c'.flightWins Acc w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∧ ok w.2.2.1 = true] := by
  simp only [flightAdvantageOpt, experiment, prEvent_norm, hk, hp, flightWins_congr c c' hs hp]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun chal => ?_
  rw [Unbounded.untilOk_retry]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
  cases ok k <;> simp

/-- A win in flight against the real builder with fuel `n` is a win against the construction
    with the key generation `retry n draw ok`. -/
theorem flightAdvantageOpt_untilOk_le (c' : Construction X V K P N S t W G)
    (hs : c'.search = c.search) (hp : ∀ k, c'.base.pk k = c.base.pk k)
    (draw : (X → V) → ProbComp K) (ok : K → Bool) (n : ℕ)
    (hk : ∀ H, c'.base.keygen H = retry n (draw H) ok) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : Adversary X V P M R W G) :
    c.flightAdvantageOpt (fun H => Unbounded.untilOk (draw H) ok n) T Acc adv ≤
      c'.flightAdvantage T Acc adv := by
  rw [flightAdvantageOpt_untilOk_eq c c' hs hp draw ok n hk T Acc adv]
  exact prEvent_mono _ _ _ fun _ h => h.1

omit [DecidableEq X] [DecidableEq M] [DecidableEq R] in
/-- A bound for every fuel `n ≥ n0` bounds the supremum over the fuel, when more fuel gives more
    wins (as `Unbounded.advantageReal_le`). -/
theorem flightAdvantageReal_le {kg : ℕ → (X → V) → ProbComp (Option K)}
    (hmono : ∀ n H (G : K → ProbComp Prop),
      prEvent (kg n H >>= fun o => o.elim (pure False) G) ≤
        prEvent (kg (n + 1) H >>= fun o => o.elim (pure False) G))
    (T : ℕ) (Acc : (X → V) → P → W → G → Prop) (adv : Adversary X V P M R W G) (n0 : ℕ)
    {β : ℝ≥0∞} (h : ∀ n, n0 ≤ n → c.flightAdvantageOpt (kg n) T Acc adv ≤ β) :
    c.flightAdvantageReal kg T Acc adv ≤ β := by
  have hm : Monotone fun n => c.flightAdvantageOpt (kg n) T Acc adv :=
    monotone_nat_of_le_succ fun n =>
      CommitReveal.prEvent_bind_mono _ _ _ fun H _ =>
        CommitReveal.prEvent_bind_mono _ _ _ fun chal _ => hmono n H _
  exact iSup_le fun n => (hm (le_max_left n n0)).trans (h _ (le_max_right n n0))

end Construction
end Introspection.Script

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- `segwit_at_rest`'s chain scheme with `t` components before the reruns: `segwitBase` without
    its `withRetry`. Its key generation is not used against the real builder, whose keys come
    from `Unbounded.rerunFuel`. -/
noncomputable abbrev segwitChainT {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (t : ℕ) (ht : 0 < t) :=
  Chain.scheme segwitLen (enc segwitTag) (dec segwitTag) (Redraw.oneShot aux (segwitF Lw))
    (t := t) (fun _ _ _ => true) (fun _ => true) ht

/-- Construction 2 on the lock `lock` against the real builder: `lockCon` on `segwitChainT`. -/
noncomputable abbrev lockConReal {W : Type} {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (t : ℕ) (ht : 0 < t) (chk : Checks W)
    (lock : (Fin E → Bytes) → List Script.Op)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitChainT Lw aux t ht).sign H k i ((ext g).1 i)) :=
  Script.Construction.ofLock (segwitChainT Lw aux t ht) (lockFlight chk lock) search ext hs

/-- A lock in flight with the real builder: `lock_in_flight` for the builder run again until
    its commitments are pairwise distinct, with no cap on the runs. -/
theorem lock_in_flight_real {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] {E t : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (ht : 0 < t) (ht10 : t ≤ 2 ^ 10)
    (chk : Checks W) (EnvOk : Script.Env → Prop) (henv : ∀ H w, EnvOk (chk.env H w))
    (lock : (Fin E → Bytes) → List Script.Op)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (hbridge : LockBridge EnvOk E t lock ext)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitChainT Lw aux t ht).sign H k i ((ext g).1 i))
    (sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes t Script.Stack W)
    (α Γ : ℝ≥0∞) (hα : (lockConReal Lw aux t ht chk lock search ext hs).ForgerBound α)
    (hΓ : (lockConReal Lw aux t ht chk lock search ext hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (lockConReal Lw aux t ht chk lock search ext hs).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT Lw aux t ht) fun p => decide (Function.Injective p))
        T (lockFlight chk lock) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  refine Script.Construction.flightAdvantageReal_le _ (fun n H G =>
    Unbounded.untilOk_mono ((segwitChainT Lw aux t ht).keygen H)
      (fun k => decide (Function.Injective ((segwitChainT Lw aux t ht).pk k))) G n)
    T _ adv 1 fun n hn => ?_
  have hs' : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitBase Lw aux n t ht).sign H k i ((ext g).1 i) := hs
  refine (Script.Construction.flightAdvantageOpt_untilOk_le
    (lockConReal Lw aux t ht chk lock search ext hs)
    (lockCon Lw aux n t ht chk lock search ext hs') rfl (fun _ => rfl)
    (segwitChainT Lw aux t ht).keygen
    (fun k => decide (Function.Injective ((segwitChainT Lw aux t ht).pk k))) n
    (fun _ => rfl) T (lockFlight chk lock) adv).trans ?_
  exact lock_in_flight hE4 hE Lw hm aux hn ht ht10 chk EnvOk henv lock ext hbridge search hs'
    sim α Γ hα
    (Script.Construction.simulatable_of_congr
      (lockConReal Lw aux t ht chk lock search ext hs)
      (lockCon Lw aux n t ht chk lock search ext hs') rfl (fun _ => rfl) rfl rfl rfl hΓ)
    T Qc Qh Qs hsim adv hadv

end Introspection.PQSB
