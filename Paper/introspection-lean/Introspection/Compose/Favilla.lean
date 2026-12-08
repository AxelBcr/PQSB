import Introspection.Compose.Generic
import Introspection.Compose.Valid
import Introspection.Compose.Sim

/-! The Favilla KEY in flight: Theorem 2 composed with `favilla_key_at_rest_joint` and the
    KEY's lock script.

    The spend (`pqv.c`, `pqv_spend`). The phone searches: for a transaction it computes the
    digests and picks a selection (the entries of the positions and their signs) from the
    coarse values of the scalars, which it holds; the KEY opens that selection and adds the
    co-signature, for one request only ("never twice"). In Theorem 2's terms the search is
    `publicSearch base sel fill`: `sel` reads the public key, which here carries the leak
    `keyLeak` (the coarse values and the other items), and the challenge; `fill` writes the
    witness items from the openings. Such a search is `1`-simulatable by a simulator without
    queries (`simulatable_publicSearch`), so `Γ = 1` and `Qs = 0` are proved, not assumed.

    The game is that of `Compose/Segwit.lean` against the KEY's lock (`favillaFlight`), the
    adversary receiving what the adversary of `favilla_key_at_rest_joint` receives (the
    commitments and `keyLeak`), and won jointly with the event that the KEY returns its vault.

    * `favilla_key_lock_in_flight_joint`: for `E ≤ 110` entries, free parts of at least
      `2^200` scalars, words that take each value with probability at most `κ`, `h` positions
      and `c` pins: at most
      `2·(Qh·(κ + 2^-255) + (Qh + 1)·2^-152) + ((Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α)·Pr[made]`.
    * `favilla_key_lock_in_flight`: the KEY as built (79 commitments, `L = 2^247 - 1`, 66
      tries), given that it returns the vault: at most
      `2·(Qh·(κ + 2^-255) + (Qh + 1)·2^-152)·(1 + 2^-81) + (Qc·T + T(T-1)/2)/|R| + (Qc + 1)·α`.

    Hypotheses still to be discharged: `hbridge` (the pool rule for every position, as for
    PQSB-segwit), `hα` (the puzzle half), `hfill` (the witness that the KEY writes for a
    selection of the phone is read back by `ext`) and `hg0` (payloads that `ext` reads back at
    one selection `n0`, which the simulator outputs when no challenge succeeds).
    `Compose/SegwitFlight.lean` discharges `hbridge`, `hfill` and `hg0` for the KEY's witness
    and `ext := segwitExtAll`, and `Compose/FavillaAlpha.lean` discharges `hα`.

    The setting: the phone is honest. A phone that chooses its request (a compromised phone)
    makes the KEY open any selection that passes at the transaction of the request, which is
    then not the output of a search at a fresh challenge, so Theorem 2 does not apply. The
    signer is the model of the paper's Appendix F. The deployed signers (the solver,
    `legacy_four.py`, `pqv.c`) choose `nLockTime` and `nSequence` in a fixed public order, which
    is outside Theorem 2's Appendix F nonce model, so Remark `rem:predictable` is unproved for
    them; a signer that puts a fresh 32-byte `OP_RETURN` nonce in each round is an instance of
    Appendix F. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

/-- What the public key of `favillaBase` carries: the commitments and `keyLeak`. -/
abbrev FavPub (I : Type) (E : ℕ) := (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- Construction 2 on the Favilla KEY: the base scheme `favillaBase` with `h + c` components,
    the lock in flight as the check, the phone's search `sel` with the KEY's witness `fill`,
    and `ext`, which reads the base signature from the witness items (`hfill`, for the
    selections that `sel` returns). -/
noncomputable abbrev favillaCon {W : Type} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (h c : ℕ) (ht : 0 < h + c) (chk : Checks W) (lims : List ℕ)
    (sel : FavPub I E → W → Option (Fin (h + c) → Sel E))
    (fill : FavPub I E → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → Script.Stack)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hfill : ∀ p w n s, sel p w = some n → ext (fill p w n s) = (n, s)) :=
  Script.Construction.ofLock (favillaBase Lw cells ck mnemonic (h + c) ht)
    (favillaFlight chk lims c)
    (Script.Construction.publicSearch (favillaBase Lw cells ck mnemonic (h + c) ht) sel fill)
    ext (Script.Construction.publicSearch_sign _ sel fill ext hfill)

/-- The Favilla KEY in flight, joint form: Theorem 2 with `favilla_key_at_rest_joint` for both
    base adversaries, `Γ = 1` and a simulator without queries. -/
theorem favilla_key_lock_in_flight_joint {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] (hE : E ≤ 110)
    (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (ht : 0 < h + c)
    (chk : Checks W) (EnvOk : Script.Env → Prop) (henv : ∀ H w, EnvOk (chk.env H w))
    (lims : List ℕ) (hlims : lims.length = h)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hbridge : SegwitBridge EnvOk E h c ext)
    (sel : FavPub I E → W → Option (Fin (h + c) → Sel E))
    (fill : FavPub I E → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → Script.Stack)
    (hfill : ∀ p w n s, sel p w = some n → ext (fill p w n s) = (n, s))
    (n0 : Fin (h + c) → Sel E) (g0 : (Fin (h + c) → Bytes) → Script.Stack)
    (hg0 : ∀ s, ext (g0 s) = (n0, s)) (α : ℝ≥0∞)
    (hα : (favillaCon Lw cells ck mnemonic h c ht chk lims sel fill ext hfill).ForgerBound α)
    (T Qc Qh : ℕ)
    (adv : Script.Adversary (FavPoint Mn I E C) Answer (FavPub I E) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaCon Lw cells ck mnemonic h c ht chk lims sel fill ext hfill).flightAdvantageJoint
        Vault.made T (favillaFlight chk lims c) adv ≤
      2 * ((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) *
          madeProb (favillaKey Lw cells ck mnemonic (t := h + c) (fun _ _ _ => true)
            (fun _ => true) ht) := by
  obtain ⟨sim, hΓ, hsim⟩ :=
    (favillaCon Lw cells ck mnemonic h c ht chk lims sel fill ext hfill).simulatable_publicSearch
      sel fill rfl hfill (fun _ _ _ => rfl) n0 g0 hg0
  have key :=
    (favillaCon Lw cells ck mnemonic h c ht chk lims sel fill ext hfill).flight_joint_le_of_base
      Vault.made (favillaFlight chk lims c)
      (Script.Construction.ofLock_accepts _ _ _ _ _ Vault.made fun H k hk _ =>
        favilla_flight_valid Lw cells ck mnemonic h c ht chk EnvOk henv lims hlims ext hbridge
          H k hk)
      (fun Q => (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹)
      (fun B Q hB => (advantageJoint_withLeak
          (favillaKey Lw cells ck mnemonic (t := h + c) (fun _ _ _ => true) (fun _ => true) ht)
          keyLeak Vault.made B).trans_le
        (favilla_key_at_rest_joint hE Lw hm cells ck mnemonic κ hκ _ _ ht B Q hB))
      sim α 1 hα hΓ T Qc Qh 0 hsim adv hadv
  simp only [one_mul, add_zero] at key
  refine key.trans (le_of_eq ?_)
  rw [two_mul]
  rfl

/-- The Favilla KEY as built in flight, given that it returns the vault. -/
theorem favilla_key_lock_in_flight {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R]
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (ht : 0 < h + c)
    (chk : Checks W) (EnvOk : Script.Env → Prop) (henv : ∀ H w, EnvOk (chk.env H w))
    (lims : List ℕ) (hlims : lims.length = h)
    (ext : Script.Stack → (Fin (h + c) → Sel 79) × (Fin (h + c) → Bytes))
    (hbridge : SegwitBridge EnvOk 79 h c ext)
    (sel : FavPub I 79 → W → Option (Fin (h + c) → Sel 79))
    (fill : FavPub I 79 → W → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → Script.Stack)
    (hfill : ∀ p w n s, sel p w = some n → ext (fill p w n s) = (n, s))
    (n0 : Fin (h + c) → Sel 79) (g0 : (Fin (h + c) → Bytes) → Script.Stack)
    (hg0 : ∀ s, ext (g0 s) = (n0, s)) (α : ℝ≥0∞)
    (hα : (favillaCon (2 ^ 247 - 1) cells ck mnemonic h c ht chk lims sel fill ext
      hfill).ForgerBound α)
    (T Qc Qh : ℕ)
    (adv : Script.Adversary (FavPoint Mn I 79 65) Answer (FavPub I 79) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaCon (2 ^ 247 - 1) cells ck mnemonic h c ht chk lims sel fill ext
          hfill).flightAdvantageJoint Vault.made T (favillaFlight chk lims c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) := by
  have hmade := favilla_key_made_key cells ck mnemonic (t := h + c) (fun _ _ _ => true)
    (fun _ => true) ht
  have hr' : (2 ^ 82 : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by norm_num) : 1 < 2 ^ 82))
  have hm0 : madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c)
      (fun _ _ _ => true) (fun _ => true) ht) ≠ 0 :=
    (lt_of_lt_of_le (tsub_pos_of_lt hr') hmade).ne'
  have hmt : madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c)
      (fun _ _ _ => true) (fun _ => true) ht) ≠ ⊤ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  calc _ ≤ (2 * ((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
          (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) *
            madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c)
              (fun _ _ _ => true) (fun _ => true) ht)) /
          madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c)
            (fun _ _ _ => true) (fun _ => true) ht) :=
        ENNReal.div_le_div_right (favilla_key_lock_in_flight_joint (by norm_num) _ hm_key
          cells ck mnemonic κ hκ h c ht chk EnvOk henv lims hlims ext hbridge sel fill hfill n0
          g0 hg0 α hα T Qc Qh adv hadv) _
    _ = 2 * ((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
          madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c)
            (fun _ _ _ => true) (fun _ => true) ht) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) := by
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hm0 hmt]
    _ ≤ 2 * ((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
          (1 - (2 ^ 82 : ℝ≥0∞)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) :=
        add_le_add (ENNReal.div_le_div_left hmade _) le_rfl
    _ ≤ _ := by
        rw [div_eq_mul_inv, mul_assoc]
        gcongr
        exact inv_one_sub_key

end key
end Introspection.PQSB
