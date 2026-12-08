import Introspection.Compose.Generic
import Introspection.Compose.Valid

/-! PQSB-segwit in flight: Theorem 2 composed with `segwit_at_rest` and the lock script.

    The game (`Construction.flightAdvantage`). The forger receives the commitments, makes at
    most `Qc` queries to the challenge oracle (each a candidate transaction: a message and a
    nonce) and `Qh` to the hash oracle, and may ask once for a spend of a message `m` of its
    choice. The signer is Construction 2's (`Construction.sign`): at most `T` rounds, each with
    a nonce drawn uniformly from `R` and its challenge `chal (m, ρ)`, the first round whose
    search succeeds released. The forger wins with a message other than `m`, a nonce and
    witness items that the PQSB-segwit lock (`Script.segwitLock`) accepts, with some
    co-signature, under the oracle and the signature checks of that transaction
    (`segwitFlight`, `Checks`).

    `segwit_lock_in_flight`: for `4 ≤ E ≤ 110` commitments as in `segwit_at_rest`, `h`
    positions and `c` pins (`h + c ≤ 2^10` components), any search `search` whose payload
    carries the honest openings (`hs`), and any challenge structure `chk`, the forger wins with
    probability at most
    `Γ·(Qh + Qs + 1)·2^-152 + (Qh + 1)·2^-152 + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α`.

    Hypotheses of this theorem, each a statement of its own, and where they are discharged:
    * `hbridge : SegwitBridge EnvOk E h c ext`: the pool rule for every position, with the
      tags of the pins (`segwit_bridge`, from `Script.segwit_impl`, with `EnvOk env :=
      Script.KeyLen env.sigOk`, Core's key rule; `Compose/SegwitFlight.lean`);
    * `hα : ForgerBound α`: the puzzle half (Lemma relaxed and the counting of the pool rule,
      proved in `pqsb-lean` on indices, `relaxed_alpha_pinned`, `segwit_forgery_88`;
      `segwit_lock_in_flight_ecdsa`, `Compose/AlphaSegwit.lean`);
    * `hΓ : Simulatable sim Γ`: Proposition sim (`pqsb-lean`, `SimOne.realProb_eq_simProb`),
      with `Qs` queries of the simulator (`Γ = 2^(h+1)`, `Qs = 0` with Core's 256-bit
      digests: `segwit_simulatable`, `Compose/AlphaSim.lean`).

    The signer is the model of the paper's Appendix F: a fresh uniform nonce for every round
    (a 32-byte `OP_RETURN` output, `|R| = 2^256`), at most `T` rounds. The deployed signers
    (the solver, `legacy_four.py`, `pqv.c`) choose `nLockTime` and `nSequence` in a fixed
    public order, which is outside Theorem 2's Appendix F nonce model, so Remark
    `rem:predictable` is unproved for them; a signer that puts a fresh 32-byte `OP_RETURN`
    nonce in each round is an instance of Appendix F. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-- Construction 2 on PQSB-segwit: the base scheme `segwitBase` with `h + c` components, the
    lock in flight as the check, the signer's search `search`, and `ext`, which reads the base
    signature from the witness items. -/
noncomputable abbrev segwitCon {W : Type} {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (chk : Checks W)
    (pub : Bytes) (lims : List ℕ)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitBase Lw aux N (h + c) ht).sign H k i ((ext g).1 i)) :=
  Script.Construction.ofLock (segwitBase Lw aux N (h + c) ht) (segwitFlight chk pub lims c)
    search ext hs

/-- PQSB-segwit in flight: Theorem 2 with `segwit_at_rest` for both base adversaries. -/
theorem segwit_lock_in_flight {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] {E N h c : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (ht : 0 < h + c)
    (ht10 : h + c ≤ 2 ^ 10) (chk : Checks W) (EnvOk : Script.Env → Prop)
    (henv : ∀ H w, EnvOk (chk.env H w)) (pub : Bytes) (lims : List ℕ)
    (hlims : lims.length = h)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hbridge : SegwitBridge EnvOk E h c ext)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitBase Lw aux N (h + c) ht).sign H k i ((ext g).1 i))
    (sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack W)
    (α Γ : ℝ≥0∞) (hα : (segwitCon Lw aux N h c ht chk pub lims search ext hs).ForgerBound α)
    (hΓ : (segwitCon Lw aux N h c ht chk pub lims search ext hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitCon Lw aux N h c ht chk pub lims search ext hs).flightAdvantage T
        (segwitFlight chk pub lims c) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  (segwitCon Lw aux N h c ht chk pub lims search ext hs).flight_le_of_base _
    (fun H k hk => Script.Construction.ofLock_accepts _ _ _ _ _ (fun _ => True)
      (fun H k hk _ => segwit_flight_valid Lw aux N h c ht chk EnvOk henv pub lims hlims ext
        hbridge H k hk) H k hk trivial)
    (fun Q => ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹)
    (fun B Q hB => segwit_at_rest hE4 hE Lw hm aux _ _ ht ht10 hN B Q hB)
    sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv

end Introspection.PQSB
