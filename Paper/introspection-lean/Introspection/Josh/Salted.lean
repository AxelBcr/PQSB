import Introspection.Josh.Nonce32
import Introspection.Josh.SaltedStep2

/-! Theorem 2 for a salted signer (question 1 of the comment of 2026-12-10 on issue 7).

    The strong vault of the Favilla KEY draws one keyed value `σ` per payment and counts its rounds
    in a room that the KEY enforces. Round `j` of the signing request uses the nonce `(σ, e j)`:
    the salt `σ`, shared by every round of the request, and the counter `e j`, distinct for
    distinct rounds (`e` injective). Theorem 2 (`Construction.unforgeable`) draws the `T` nonces
    independently, and its Step 1 bounds an event that a salted signer makes certain: after the
    reply the adversary knows `σ` and can query the labels of the failed rounds. This file proves
    the bound for the salted signer with a new Step 1 and Step 3 (`Josh/SaltedSteps.lean`) and a
    new Step 2 (`Josh/SaltedStep2.lean`); the argument of Step 3 carries over unchanged.

    * `saltAdvantage`: the game of `Construction.advantage` with the nonces `saltNonces σ e`, the
      salt uniform in `Sig` and drawn after the adversary's tree.
    * `unforgeable_salted`, `unforgeable_salted_exists`: the advantage is at most
      `Γ Adv(B₁') + Adv(B₂') + Qc / |Sig| + (Qc + 1) α`.
    * `unforgeable_salted_nonce32`: the same at a 32-byte salt, nonce term `Qc / 2^256`.
    * `salt_term_le`: for `T ≥ 1`, the term `Qc / |Sig|` is at most the nonce term
      `(Qc T + T (T - 1)/2) / |Sig|` of Theorem 2.

    How it differs from Theorem 2. The nonce term is `Qc / |Sig|`: only a label queried before the
    signing request can meet the salt, and distinct counters give distinct nonces, so there is no
    collision term. In the ideal game every round's label holds its fresh challenge after the
    request, so the labels of the failed rounds answer as in the real game. The added hypothesis
    `PublicPass` says that whether a round passes is a function of the public key and the
    challenge, for every key in the support of key generation. `B₁'` uses it to find the rounds
    that fail before the simulated one, whose challenges it must give the adversary.

    What stays outside. The keyed HMAC is modelled as a uniform salt drawn after the adversary's
    tree; the step from the HMAC to a uniform salt (a PRF term) is a separate argument. The signer
    returns the first passing round; a searcher that picks among passing answers is outside these
    theorems. The forger is an outsider that names the message of its one signing request and
    makes classical queries to both oracles; quantum queries are outside. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G Sig J : Type} {t T : Nat}

namespace Construction
variable (c : Construction X V K P N S t W G)

/-! ### The salted game and its bound -/

section salted
variable [Fintype M] [Fintype Sig] [Fintype J] [DecidableEq M] [DecidableEq Sig] [DecidableEq J]
  [SampleableType W] [SampleableType Sig]

/-- The three steps for a fixed oracle `H`, key `k` and adversary tree `a`. -/
theorem salt_fixed_bound (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ) (pass : P → W → Bool) (e : Fin T → J)
    (he : Function.Injective e) (Qc : Nat) (H : X → V) (k : K)
    (hpass : ∀ w, (c.search H k w).isSome = pass (c.base.pk k) w)
    (a : Tree X V M (Sig × J) W G) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig}[c.wins H chal k (saltNonces σ e) a] ≤
      Γ * Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let s ← sim (c.base.pk k);
             let ws ← $ᵗ (Fin T → W)}[
        Malleable.wins c.base H k
          (c.simTreeAll (pass (c.base.pk k)) chal (saltNonces σ e) ws s a)] +
      Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
        Malleable.wins c.base H k (c.botTreeAll chal (saltNonces σ e) ws a)] +
      ((Qc : ℝ≥0∞) / Fintype.card Sig + (Qc + 1) * α) := by
  let r (σ : Sig) (ws : Fin T → W) : Option ((Sig × J) × G × W) :=
    c.rounds H k (List.ofFn fun j => (saltNonces σ e j, ws j))
  have h3 :
      Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
        c.varWinAll H chal k a (saltNonces σ e) (r σ ws) ws] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × (Sig × J) → W)) ($ᵗ Sig) ($ᵗ (Fin T → W))
      fun chal σ ws => c.varWinAll H chal k a (saltNonces σ e) (r σ ws) ws]
    exact prEvent_bind_le' _ _ _ fun σ _ => prEvent_bind_le' _ _ _ fun ws _ =>
      c.step3_all α hα H k a Qc ha (saltNonces σ e) ws (r σ ws)
        fun ρ g w h => c.rounds_search H k _ ρ g w h
  have h2 :
      Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
        c.badHAll H chal k a (saltNonces σ e) (r σ ws) ws] ≤
      Γ * Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let s ← sim (c.base.pk k);
             let ws ← $ᵗ (Fin T → W)}[
        Malleable.wins c.base H k
          (c.simTreeAll (pass (c.base.pk k)) chal (saltNonces σ e) ws s a)] +
      Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
        Malleable.wins c.base H k (c.botTreeAll chal (saltNonces σ e) ws a)] + 0 :=
    prEvent_bind_le_combo _ _ _ _ _ _ fun chal _ => prEvent_bind_le_combo _ _ _ _ _ _ fun σ _ => by
      simpa only [add_zero] using
        c.step2_all sim Γ hΓ H k (pass (c.base.pk k)) hpass a chal (saltNonces σ e)
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
          c.idealAll H chal k a (saltNonces σ e) (r σ ws) ws] +
        (Qc : ℝ≥0∞) / Fintype.card Sig := c.step1_salt H k a e he Qc ha
    _ ≤ (Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
          c.badHAll H chal k a (saltNonces σ e) (r σ ws) ws] +
        Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
          c.varWinAll H chal k a (saltNonces σ e) (r σ ws) ws]) +
        (Qc : ℝ≥0∞) / Fintype.card Sig := by
      gcongr
      have h := prEvent_or_le
        (do
          let chal ← $ᵗ (M × (Sig × J) → W)
          let σ ← $ᵗ Sig
          let ws ← $ᵗ (Fin T → W)
          pure (chal, σ, ws) : ProbComp _)
        (fun z => c.badHAll H z.1 k a (saltNonces z.2.1 e) (r z.2.1 z.2.2) z.2.2)
        (fun z => c.varWinAll H z.1 k a (saltNonces z.2.1 e) (r z.2.1 z.2.2) z.2.2)
      refine le_trans ?_ (by simpa only [prEvent_norm] using h)
      exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun σ _ =>
        prEvent_mono _ _ _ fun ws hw => c.idealAll_cover H chal k a _ _ _ hw
    _ ≤ (Γ * Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let s ← sim (c.base.pk k);
                let ws ← $ᵗ (Fin T → W)}[
          Malleable.wins c.base H k
            (c.simTreeAll (pass (c.base.pk k)) chal (saltNonces σ e) ws s a)] +
        Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
          Malleable.wins c.base H k (c.botTreeAll chal (saltNonces σ e) ws a)] + 0 +
        (Qc + 1) * α) + (Qc : ℝ≥0∞) / Fintype.card Sig := by
      gcongr
    _ = _ := by ring

variable [Fintype X] [DecidableEq X] [SampleableType V]

/-- The one-time unforgeability game with a salted signer: sample both oracles, the key, the
    adversary's tree and then the salt. -/
noncomputable def saltExperiment (adv : Adversary X V P M (Sig × J) W G) :
    ProbComp ((X → V) × (M × (Sig × J) → W) × K × Sig × Tree X V M (Sig × J) W G) := do
  let H ← $ᵗ (X → V)
  let chal ← $ᵗ (M × (Sig × J) → W)
  let k ← c.base.keygen H
  let a ← adv (c.base.pk k)
  let σ ← $ᵗ Sig
  return (H, chal, k, σ, a)

/-- The probability that the adversary wins the game of a signer whose round `j` uses the nonce
    `(σ, e j)`, with one uniform salt `σ` for the request. -/
noncomputable def saltAdvantage (e : Fin T → J) (adv : Adversary X V P M (Sig × J) W G) :
    ℝ≥0∞ :=
  Pr{let w ← c.saltExperiment adv}[
    c.wins w.1 w.2.1 w.2.2.1 (saltNonces w.2.2.2.1 e) w.2.2.2.2]

/-- The base adversary `B₁'`: draw the adversary's tree, a table for `chal`, a salt, the
    simulator's tree and fresh challenges, and play `simTreeAll`. -/
noncomputable def saltSimReduction (pass : P → W → Bool) (e : Fin T → J)
    (sim : Simulator X V P N S t G W) (adv : Adversary X V P M (Sig × J) W G) :
    Malleable.Adversary X V P N S t := fun p => do
  let a ← adv p
  let chal ← $ᵗ (M × (Sig × J) → W)
  let σ ← $ᵗ Sig
  let s ← sim p
  let ws ← $ᵗ (Fin T → W)
  return c.simTreeAll (pass p) chal (saltNonces σ e) ws s a

/-- The base adversary `B₂'`: draw the adversary's tree, a table for `chal`, a salt and fresh
    challenges, and play `botTreeAll`. -/
noncomputable def saltBotReduction (e : Fin T → J) (adv : Adversary X V P M (Sig × J) W G) :
    Malleable.Adversary X V P N S t := fun p => do
  let a ← adv p
  let chal ← $ᵗ (M × (Sig × J) → W)
  let σ ← $ᵗ Sig
  let ws ← $ᵗ (Fin T → W)
  return c.botTreeAll chal (saltNonces σ e) ws a

/-- **Theorem 2 for a salted signer.** Let the search be simulatable with loss `Γ` by `sim`, let
    `α` be the forger's bound, and let whether a round passes be decided by `pass` from the public
    key and the challenge. Round `j` of the signer uses the nonce `(σ, e j)` with one uniform salt
    `σ` for the request and distinct counters `e j`. For every adversary that makes at most `Qc`
    queries to `chal`, its probability of winning is at most `Γ` times the advantage of `B₁'`
    against the base scheme, plus the advantage of `B₂'`, plus `Qc / |Sig|`, plus
    `(Qc + 1) * α`. -/
theorem unforgeable_salted (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ) (pass : P → W → Bool)
    (hpass : c.PublicPass pass) (e : Fin T → J) (he : Function.Injective e) (Qc : Nat)
    (adv : Adversary X V P M (Sig × J) W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.saltAdvantage e adv ≤
      Γ * Malleable.advantage c.base (c.saltSimReduction pass e sim adv) +
      Malleable.advantage c.base (c.saltBotReduction e adv) +
      (Qc : ℝ≥0∞) / Fintype.card Sig + (Qc + 1) * α := by
  have hreal : c.saltAdvantage e adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (Sig × J) → W)
      let σ ← $ᵗ Sig
      pure (c.wins H chal k (saltNonces σ e) a)) := by
    simp only [saltAdvantage, saltExperiment, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × (Sig × J) → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun σ => c.wins H chal ka.1 (saltNonces σ e) ka.2) <$> ($ᵗ Sig))
    simpa only [prEvent_norm] using h
  have hsim : Malleable.advantage c.base (c.saltSimReduction pass e sim adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (Sig × J) → W)
      let σ ← $ᵗ Sig
      let s ← sim (c.base.pk k)
      let ws ← $ᵗ (Fin T → W)
      pure (Malleable.wins c.base H k
        (c.simTreeAll (pass (c.base.pk k)) chal (saltNonces σ e) ws s a))) := by
    simp only [Malleable.advantage, Malleable.experiment, saltSimReduction, prEvent_norm]
  have hbot : Malleable.advantage c.base (c.saltBotReduction e adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (Sig × J) → W)
      let σ ← $ᵗ Sig
      let ws ← $ᵗ (Fin T → W)
      pure (Malleable.wins c.base H k (c.botTreeAll chal (saltNonces σ e) ws a))) := by
    simp only [Malleable.advantage, Malleable.experiment, saltBotReduction, prEvent_norm]
  rw [hreal, hsim, hbot, add_assoc]
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun H _ => ?_
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun k hk => ?_
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun a ha => ?_
  have h := c.salt_fixed_bound sim α Γ hα hΓ pass e he Qc H k (hpass H k hk) a (hadv _ a ha)
  simpa only [prEvent_norm] using h

/-- Theorem 2 for a salted signer with the base adversaries quantified. -/
theorem unforgeable_salted_exists (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ) (pass : P → W → Bool)
    (hpass : c.PublicPass pass) (e : Fin T → J) (he : Function.Injective e) (Qc : Nat)
    (adv : Adversary X V P M (Sig × J) W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    ∃ B₁ B₂ : Malleable.Adversary X V P N S t,
      c.saltAdvantage e adv ≤
        Γ * Malleable.advantage c.base B₁ + Malleable.advantage c.base B₂ +
        (Qc : ℝ≥0∞) / Fintype.card Sig + (Qc + 1) * α :=
  ⟨_, _, c.unforgeable_salted sim α Γ hα hΓ pass hpass e he Qc adv hadv⟩

end salted

/-- **Theorem 2 for a salted signer at a 32-byte salt**: `unforgeable_salted` with the salt space
    `Fin 32 → Fin 256`, the nonce term `Qc / 2^256`. -/
theorem unforgeable_salted_nonce32 [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J]
    [SampleableType W] [Fintype X] [DecidableEq X] [SampleableType V]
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (pass : P → W → Bool) (hpass : c.PublicPass pass)
    (e : Fin T → J) (he : Function.Injective e) (Qc : Nat)
    (adv : Adversary X V P M (Josh.Nonce32 × J) W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.saltAdvantage e adv ≤
      Γ * Malleable.advantage c.base (c.saltSimReduction pass e sim adv) +
      Malleable.advantage c.base (c.saltBotReduction e adv) +
      (Qc : ℝ≥0∞) / 2 ^ 256 + (Qc + 1) * α := by
  have h := c.unforgeable_salted sim α Γ hα hΓ pass hpass e he Qc adv hadv
  rwa [Josh.nonce32_card_ennreal] at h

end Construction

/-- For `T ≥ 1` rounds, the nonce term `Qc / |R|` of the salted signer is at most the nonce term
    `(Qc T + T (T - 1)/2) / |R|` of Theorem 2 at the same nonce space. -/
theorem salt_term_le {R : Type} [Fintype R] (T Qc : Nat) (hT : 1 ≤ T) :
    (Qc : ℝ≥0∞) / Fintype.card R ≤ ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R := by
  gcongr
  exact_mod_cast le_add_right (Nat.le_mul_of_pos_right Qc hT)

end Introspection.Script
