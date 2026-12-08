import Introspection.Compose.Segwit
import Introspection.Compose.Favilla
import Introspection.Compose.SegwitBridge

/-! PQSB-segwit and the Favilla KEY in flight with the selection argument proved: the
    headlines of `Compose/Segwit.lean` and `Compose/Favilla.lean` with `SegwitBridge`
    discharged by `segwit_bridge` (the pool rule, `Script.segwit_impl`), and for the KEY the
    reading of its witness proved (`segwitFill_read`, `segwitExtAll_pad`).

    New hypotheses in place of the bridge: the signature checks of every transaction obey
    Core's key rule (`henv`: a check that succeeds had a key of 33 or 65 bytes,
    `Script.KeyLen`), and the layout has a position, at most as many pins as positions and at
    most `E` components (`hh`, `hc`, `hn`), as every layout of the constructions has.

    * `segwit_lock_in_flight_keys`: `segwit_lock_in_flight` with `ext := segwitExtAll`, which
      reads the openings at the entries that the index items select by the pool rule and the
      tags at the entries that the rule takes for the pins.
    * `favilla_key_lock_in_flight_joint_keys`, `favilla_key_lock_in_flight_keys`: the Favilla
      forms for the KEY's spend `favillaConPool`: the phone picks an order of gate entries
      `ord` from the public key (with the leak) and the challenge, the selection is that order
      with the pins that the pool rule takes (`segwitOrderSel`, none when the rule refuses
      it), the KEY writes the witness `segwitFill` (the ranks as index items, the openings,
      the tags, and gate items `B`, `A`, `T` given by any function `gate` of the public data and
      the openings), and `ext := segwitExtAll` reads it back. No hypothesis on `ext`, `fill` or
      the payloads of the simulator is left.

    Hypotheses left here: `hα` and `hΓ` (PQSB-segwit), `hα` (the Favilla KEY). For PQSB-segwit
    `Compose/AlphaSegwit.lean` discharges both (`segwit_lock_in_flight_ecdsa`); for the Favilla
    KEY `Compose/FavillaAlpha.lean` discharges `hα` (`favilla_key_lock_in_flight_keys_ecdsa`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

/-- PQSB-segwit in flight, the selection argument proved: `segwit_lock_in_flight` with
    `ext := segwitExtAll` and signature checks that obey Core's key rule. -/
theorem segwit_lock_in_flight_keys {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R] {E N h c : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (hh : 0 < h) (hc : c ≤ h)
    (hn : h + c ≤ E) (ht : 0 < h + c) (chk : Checks W)
    (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (pub : Bytes) (lims : List ℕ)
    (hlims : lims.length = h)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (hs : ∀ H k w g, search H k w = some g →
      (segwitExtAll (by omega) h c g).2 = fun i =>
        (segwitBase Lw aux N (h + c) ht).sign H k i ((segwitExtAll (by omega) h c g).1 i))
    (sim : Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack W)
    (α Γ : ℝ≥0∞)
    (hα : (segwitCon Lw aux N h c ht chk pub lims search (segwitExtAll (by omega) h c)
      hs).ForgerBound α)
    (hΓ : (segwitCon Lw aux N h c ht chk pub lims search (segwitExtAll (by omega) h c)
      hs).Simulatable sim Γ)
    (T Qc Qh Qs : ℕ) (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (segwitCon Lw aux N h c ht chk pub lims search (segwitExtAll (by omega) h c)
        hs).flightAdvantage T (segwitFlight chk pub lims c) adv ≤
      Γ * (((Qh + Qs + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  segwit_lock_in_flight hE4 hE Lw hm aux hN ht (by omega) chk
    (fun env => Script.KeyLen env.sigOk) (fun _ w => henv w) pub lims hlims _
    (segwit_bridge _ hh hc hn (lt_of_le_of_lt (show E + 3 * h + 1 ≤ 441 by omega)
      (by norm_num))) search hs sim α Γ hα hΓ T Qc Qh Qs hsim adv hadv

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The Favilla KEY's spend as Construction 2: `favillaCon` with the phone's selection
    `segwitOrderSel` from its order `ord`, the KEY's witness `segwitFill` with the gate items
    `gate`, and `ext := segwitExtAll`, which reads that witness back (`segwitFill_read`). -/
noncomputable abbrev favillaConPool {W : Type} (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (h c : ℕ) (hc : c ≤ h) (ht : 0 < h + c) (chk : Checks W)
    (lims : List ℕ) (ord : FavPub I E → W → Option (Fin h → Fin E))
    (gate : FavPub I E → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :=
  favillaCon Lw cells ck mnemonic h c ht chk lims (segwitOrderSel hE0 h c ord)
    (segwitFill hE0 h c gate) (segwitExtAll hE0 h c)
    (segwitFill_read hE0 (lt_of_le_of_lt hE (by norm_num)) hc ord gate)

/-- The Favilla KEY in flight, joint form, the selection argument and the reading of the KEY's
    witness proved: `favilla_key_lock_in_flight_joint` for the spend `favillaConPool` and
    signature checks that obey Core's key rule. -/
theorem favilla_key_lock_in_flight_joint_keys {W M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R] (hE0 : 0 < E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ E) (ht : 0 < h + c) (chk : Checks W)
    (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (lims : List ℕ) (hlims : lims.length = h)
    (ord : FavPub I E → W → Option (Fin h → Fin E))
    (gate : FavPub I E → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (α : ℝ≥0∞)
    (hα : (favillaConPool hE0 hE Lw cells ck mnemonic h c hc ht chk lims ord
      gate).ForgerBound α)
    (T Qc Qh : ℕ)
    (adv : Script.Adversary (FavPoint Mn I E C) Answer (FavPub I E) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConPool hE0 hE Lw cells ck mnemonic h c hc ht chk lims ord
        gate).flightAdvantageJoint Vault.made T (favillaFlight chk lims c) adv ≤
      2 * ((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) *
          madeProb (favillaKey Lw cells ck mnemonic (t := h + c) (fun _ _ _ => true)
            (fun _ => true) ht) :=
  favilla_key_lock_in_flight_joint hE Lw hm cells ck mnemonic κ hκ h c ht chk
    (fun env => Script.KeyLen env.sigOk) (fun _ w => henv w) lims hlims (segwitExtAll hE0 h c)
    (segwit_bridge hE0 hh hc hn (lt_of_le_of_lt (show E + 3 * h + 1 ≤ 441 by omega)
      (by norm_num))) (segwitOrderSel hE0 h c ord) (segwitFill hE0 h c gate)
    (segwitFill_read hE0 (lt_of_le_of_lt hE (by norm_num)) hc ord gate)
    (segwitExtAll hE0 h c []).1 (segwitPad h c) (segwitExtAll_pad hE0 hc) α hα T Qc Qh adv hadv

/-- The Favilla KEY as built in flight, given that it returns the vault, the selection
    argument and the reading of the KEY's witness proved: `favilla_key_lock_in_flight` for the
    spend `favillaConPool` and signature checks that obey Core's key rule. -/
theorem favilla_key_lock_in_flight_keys {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R]
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (chk : Checks W)
    (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (lims : List ℕ) (hlims : lims.length = h)
    (ord : FavPub I 79 → W → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → W → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (α : ℝ≥0∞)
    (hα : (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc
      ht chk lims ord gate).ForgerBound α)
    (T Qc Qh : ℕ)
    (adv : Script.Adversary (FavPoint Mn I 79 65) Answer (FavPub I 79) M R W Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht chk
          lims ord gate).flightAdvantageJoint Vault.made T (favillaFlight chk lims c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) :=
  favilla_key_lock_in_flight cells ck mnemonic κ hκ h c ht chk
    (fun env => Script.KeyLen env.sigOk) (fun _ w => henv w) lims hlims (segwitExtAll _ h c)
    (segwit_bridge _ hh hc hn (lt_of_le_of_lt (show 79 + 3 * h + 1 ≤ 320 by omega)
      (by norm_num))) (segwitOrderSel _ h c ord) (segwitFill _ h c gate)
    (segwitFill_read _ (by norm_num) hc ord gate) (segwitExtAll (by norm_num) h c []).1
    (segwitPad h c) (segwitExtAll_pad _ hc) α hα T Qc Qh adv hadv

end key
end Introspection.PQSB
