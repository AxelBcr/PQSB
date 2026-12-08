import Introspection.Compose.FavillaAlphaForger
import Introspection.Compose.FavillaAbort
import Introspection.Compose.AlphaNum

/-! The Favilla KEY in flight with `α` discharged by `pqsb-lean`, the KEY as its code is written
    (`pqv.c` of favilla-key `09174b0`, with `pqv.h`).

    The spend is `favillaConA` (`Compose/FavillaAlphaForger.lean`): `favillaConPool` with Core's
    ECDSA checks at the transaction digests (`segwitChecks`, as `segwit_lock_in_flight_ecdsa`),
    the lengths `D` of the positions (`pqv_layout`, lines 78-91) and the KEY's refusal
    `pqvOrd c h μ ord` of the phone's order `ord` (lines 465-467: distinct entries, the pool
    rule, at most `μ = PQV_CUTOFF = 120` arrangements, `pqv.h` line 30). The hypothesis `hα`
    of the headlines of `Compose/SegwitFlight.lean` and `Compose/FavillaAbort.lean` is
    discharged with `α = segwitAlpha μ D` (`favilla_forgerBound` for the signer guarded by
    `FavKeyOk`, which every vault of the KEY has: `favKeyOk_of_support`,
    `flightAdvantageJoint_le_guard`), `Γ = 1` as before (`simulatable_publicSearch`).

    * `favilla_key_lock_in_flight_joint_ecdsa`: `favilla_key_lock_in_flight_joint_keys` for
      `favillaConA`, `α = segwitAlpha μ D`.
    * `favilla_key_lock_in_flight_keys_ecdsa`: `favilla_key_lock_in_flight_keys` (the KEY as
      built: 79 commitments, `L = 2^247 - 1`, 66 tries), given that it returns the vault.
    * `favilla_key_lock_in_flight_stop_ecdsa`, `favilla_key_lock_in_flight_stop_num_ecdsa`:
      `favilla_key_lock_in_flight_stop` and `_num` with the stop read at the `SIGHASH_ALL`
      digests of the transaction (`favDig`, `z[i]` of line 451), whose uniformity (`hdig`) is
      proved (`favDig_uniform`).
    * `favilla_key_lock_in_flight_80`, `favilla_key_lock_in_flight_88`: the KEY's two built
      levels (`pqv_layout`: first length 56 or 55, then 59; `segwitD80`, `segwitD88`), 9
      positions, 4 pins, `μ = 120`, with the stop and at most `2^64` rounds:
      `α ≤ 2^-80.093` (`segwit_alpha_80`) and `α ≤ 2^-88.093` (`segwit_alpha_88`).

    The setting, as in `segwit_lock_in_flight_ecdsa`: the curve is a `CurveData` of `pqsb-lean`
    with the secp256k1 constants (`q` prime: `secp256k1_order_prime`), the key decoding `key` is
    any function, the 256-bit digests of the script codes and hash types are uniform and
    independent per label (Theorem 2's `chal`). The cell order `cells` is any function: the
    KEY draws a permutation (`pqv.c` lines 221-227), which the bound does not need. The
    comparison of `pqv.c`'s `arrangements` (lines 328-348) with `pqsb-lean`'s
    `arrangementCount` is by reading the C code (`Compose/FavillaAlphaForger.lean`), not a
    Lean proof about it. The phone's order `ord`, its signs `sgn` and the gate items `gate`
    are any functions of the public data; the deployed phone's choice of `nLockTime` and
    `nSequence`, a compromised phone, and the other caveats of `Compose/Favilla.lean` stay. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- `x ≤ 2 a + b m` with `1 - 2^-82 ≤ m ≤ 1` gives `x / m ≤ 2 a (1 + 2^-81) + b`: the division
    by the probability that the KEY as built returns the vault. -/
theorem div_made_le {x a b m : ℝ≥0∞} (hx : x ≤ 2 * a + b * m)
    (hm : 1 - (2 ^ 82 : ℝ≥0∞)⁻¹ ≤ m) (hm1 : m ≤ 1) :
    x / m ≤ 2 * (a * (1 + (2 ^ 81)⁻¹)) + b := by
  have hr' : (2 ^ 82 : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by norm_num) : 1 < 2 ^ 82))
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (tsub_pos_of_lt hr') hm).ne'
  have hmt : m ≠ ⊤ := (hm1.trans_lt ENNReal.one_lt_top).ne
  calc x / m ≤ (2 * a + b * m) / m := ENNReal.div_le_div_right hx _
    _ = 2 * a / m + b := by rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hm0 hmt]
    _ ≤ 2 * a / (1 - (2 ^ 82 : ℝ≥0∞)⁻¹) + b := add_le_add (ENNReal.div_le_div_left hm _) le_rfl
    _ ≤ _ := by
        rw [div_eq_mul_inv, mul_assoc]
        gcongr
        exact inv_one_sub_key

/-- The `SIGHASH_ALL` digest `z_j` of the script code after `j` separators, as the KEY reads it
    to stop (`z[j]`, `pqv.c` line 451); `0` past the `h + 1` script codes. -/
def favDig (h : ℕ) (w : Digests h) (j : ℕ) : Fin (2 ^ 256) :=
  if hj : j < h + 1 then w ⟨j, hj⟩ 1 else 0

/-- Under uniform digests each `z_j` is uniform on 256 bits. -/
theorem favDig_uniform (h : ℕ) {j : ℕ} (hj : j ≤ h) (z : Fin (2 ^ 256)) :
    Pr{let w ← $ᵗ (Digests h)}[favDig h w j = z] ≤ (2 ^ 256)⁻¹ := by
  classical
  have hj' : j < h + 1 := by omega
  refine Script.prEvent_uniformTable_cell_le (⟨j, hj'⟩ : Fin (h + 1)) _ _ fun g => ?_
  refine Script.prEvent_uniformTable_cell_le (1 : Fin 256) _ _ fun g' => ?_
  simp only [favDig, hj', ↓reduceDIte, Function.update_self]
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin, Finset.filter_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one, one_div,
    Nat.cast_pow, Nat.cast_ofNat, le_refl]

/-- The forgery target of the 80-bit lock (`segwitD80`, 120 arrangements), `α ≤ 2^-80.093`. -/
theorem segwit_alpha_80 :
    segwitAlpha 120 _root_.PQSB.segwitD80 ≤ (2 : ℝ≥0∞) ^ (-(80093 / 1000 : ℝ)) := by
  have h := pow_mul_le_one (_root_.PQSB.arrNum 120 _root_.PQSB.segwitD80) (2 ^ 256 - qS)
    (qS ^ 10) (2 ^ 256) 10 1000 80093 (pow_ne_zero _ _root_.PQSB.secpQ_pos.ne')
    (pow_ne_zero _ two_ne_zero) (by decide +kernel)
  have eQ : ((qS ^ 10 : ℕ) : ℝ≥0∞) = (qS : ℝ≥0∞) ^ (9 + 1) := by rw [Nat.cast_pow]
  have eT : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hα : segwitAlpha 120 _root_.PQSB.segwitD80 =
      ((_root_.PQSB.arrNum 120 _root_.PQSB.segwitD80 : ℕ) : ℝ≥0∞) / ((qS ^ 10 : ℕ) : ℝ≥0∞) +
        ((10 : ℕ) : ℝ≥0∞) * (((2 ^ 256 - qS : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
    rw [eQ, eT]
    rfl
  rw [hα, show (-(80093 / 1000 : ℝ)) = -(((80093 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) by norm_num]
  exact le_two_rpow_neg (by norm_num) h

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- **The Favilla KEY in flight, joint form, `α` discharged**: `favilla_key_lock_in_flight_joint`
    for the spend `favillaConA` (ECDSA checks, the KEY's refusal of the phone's order) with
    `α = segwitAlpha μ D`. The cell order `cells` is any function (the KEY's is a permutation,
    `pqv.c` lines 221-227). -/
theorem favilla_key_lock_in_flight_joint_ecdsa {M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt) (hr : Cv.r.val = _root_.PQSB.secpR)
    (hcv : Cv.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (hE0 : 0 < E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ E) (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59) (ord : FavPub I E → Digests h → Option (Fin h → Fin E))
    (gate : FavPub I E → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (T Qc Qh : ℕ)
    (adv : Script.Adversary (FavPoint Mn I E C) Answer (FavPub I E) M R (Digests h) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConA Cv key hE0 hE Lw cells ck mnemonic h c hc ht μ D ord gate).flightAdvantageJoint
        Vault.made T
        (favillaFlight (segwitChecks Cv key h (Script.gatePc E c (List.ofFn D))) (List.ofFn D) c)
        adv ≤
      2 * ((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D) *
          madeProb (favillaKey Lw cells ck mnemonic (t := h + c) (fun _ _ _ => true)
            (fun _ => true) ht) := by
  have hchk := segwitChecks_keyLen Cv key h (Script.gatePc E c (List.ofFn D))
  obtain ⟨sim, hΓ, hsim⟩ := (favillaConA Cv key hE0 hE Lw cells ck mnemonic h c hc ht μ D ord
    gate).simulatable_publicSearch (segwitOrderSel hE0 h c (pqvOrd c h μ ord))
    (segwitFill hE0 h c gate) rfl
    (segwitFill_read hE0 (lt_of_le_of_lt hE (by norm_num)) hc _ gate) (fun _ _ _ => rfl)
    (segwitExtAll hE0 h c []).1 (segwitPad h c) (segwitExtAll_pad hE0 hc)
  refine ((favillaConA Cv key hE0 hE Lw cells ck mnemonic h c hc ht μ D ord
    gate).flightAdvantageJoint_le_guard _ (favKeyOk_of_support Lw cells ck mnemonic (h + c) ht)
    Vault.made T _ adv).trans ?_
  have hj := ((favillaConA Cv key hE0 hE Lw cells ck mnemonic h c hc ht μ D ord gate).guard
    fun _ v => FavKeyOk v).flight_joint_le_of_base Vault.made
    (favillaFlight (segwitChecks Cv key h (Script.gatePc E c (List.ofFn D))) (List.ofFn D) c)
    (fun G v hv _ w g hw => ⟨favilla_flight_valid Lw cells ck mnemonic h c ht
      (segwitChecks Cv key h (Script.gatePc E c (List.ofFn D)))
      (fun env => Script.KeyLen env.sigOk) (fun _ w => hchk w) (List.ofFn D) List.length_ofFn
      (segwitExtAll hE0 h c) (segwit_bridge hE0 hh hc hn (lt_of_le_of_lt
        (show E + 3 * h + 1 ≤ 441 by omega) (by norm_num))) G v hv w g hw,
      @decide_eq_true _ (Classical.propDecidable _) ⟨G, hw⟩⟩)
    (fun Q => (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹)
    (fun B Q hB => (advantageJoint_withLeak
        (favillaKey Lw cells ck mnemonic (t := h + c) (fun _ _ _ => true) (fun _ => true) ht)
        keyLeak Vault.made B).trans_le
      (favilla_key_at_rest_joint hE Lw hm cells ck mnemonic κ hκ _ _ ht B Q hB))
    sim (segwitAlpha μ D) 1
    (favilla_forgerBound Cv hr hcv key hE0 hE Lw cells ck mnemonic h c hh hc hn ht μ D hD ord
      gate)
    (Script.Construction.simulatable_guard _ _ sim 1 hΓ) T Qc Qh 0 hsim adv hadv
  simp only [one_mul, add_zero] at hj
  refine hj.trans (le_of_eq ?_)
  rw [two_mul]
  rfl

/-- **The Favilla KEY as built in flight, `α` discharged**, given that it returns the vault:
    `favilla_key_lock_in_flight_keys` for the spend `favillaConA` with
    `α = segwitAlpha μ D`, for any cell order `cells`. -/
theorem favilla_key_lock_in_flight_keys_ecdsa {M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt) (hr : Cv.r.val = _root_.PQSB.secpR)
    (hcv : Cv.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59) (ord : FavPub I 79 → Digests h → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → Digests h → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (T Qc Qh : ℕ)
    (adv : Script.Adversary (FavPoint Mn I 79 65) Answer (FavPub I 79) M R (Digests h)
      Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConA Cv key (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht μ D
          ord gate).flightAdvantageJoint Vault.made T
          (favillaFlight (segwitChecks Cv key h (Script.gatePc 79 c (List.ofFn D)))
            (List.ofFn D) c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D) :=
  div_made_le (favilla_key_lock_in_flight_joint_ecdsa Cv hr hcv key (by norm_num) (by norm_num)
      (2 ^ 247 - 1) hm_key cells ck mnemonic κ hκ h c hh hc hn ht μ D hD ord gate T Qc Qh adv
      hadv)
    (favilla_key_made_key cells ck mnemonic (t := h + c) _ _ ht) (prEvent_le_one _)

/-- **The Favilla KEY as built in flight, with its stop, `α` discharged**, given that it
    returns the vault: `favilla_key_lock_in_flight_stop` for the spend `favillaConA` with
    `α = segwitAlpha μ D`, the stop read at the `SIGHASH_ALL` digests of the transaction
    (`favDig`; `hdig` proved), for any cell order `cells`. -/
theorem favilla_key_lock_in_flight_stop_ecdsa {M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt) (hr : Cv.r.val = _root_.PQSB.secpR)
    (hcv : Cv.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59) (ord : FavPub I 79 → Digests h → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → Digests h → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → Digests h → ℕ → Bool) (T Qc Qh : ℕ)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R
      (Digests h) Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConA Cv key (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht μ D
          ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht (favDig h) sgn) Vault.made T
          (favillaFlight (segwitChecks Cv key h (Script.gatePc 79 c (List.ofFn D)))
            (List.ofFn D) c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D) +
        T * (((h + 1 : ℕ) : ℝ≥0∞) * ((2 * 79 : ℕ) * (2 * (2 ^ 256)⁻¹)) +
          (Qc : ℝ≥0∞) / Fintype.card R) * (1 + (2 ^ 81)⁻¹) := by
  have hj := (favillaConA Cv key (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c
    hc ht μ D ord gate).flightAdvantageJointAbort_le
    (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht (favDig h) sgn) Vault.made T
    (favillaFlight (segwitChecks Cv key h (Script.gatePc 79 c (List.ofFn D))) (List.ofFn D) c)
    adv _
    (fun G v => favillaStop_le (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c
      hc ht (segwitChecks Cv key h (Script.gatePc 79 c (List.ofFn D))) (List.ofFn D)
      (pqvOrd c h μ ord) gate (favDig h)
      (fun _ hj z => favDig_uniform h hj z) sgn G v) Qc fun p a ha => (hadv p a ha).1
  have hk := favilla_key_lock_in_flight_keys_ecdsa Cv hr hcv key cells ck mnemonic κ hκ h c hh
    hc hn ht μ D hD ord gate T Qc Qh (fun p => Script.AbortTree.toTree <$> adv p)
    fun p a ha => by
      simp only [support_map, Set.mem_image] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact ⟨Script.AbortTree.toTree_within (hadv p a' ha').1,
        Script.AbortTree.toTree_hashWithin (hadv p a' ha').2⟩
  refine (ENNReal.div_le_div_right hj _).trans ?_
  rw [ENNReal.add_div]
  refine add_le_add hk ?_
  rw [div_eq_mul_inv]
  gcongr
  exact (ENNReal.inv_le_inv.mpr (favilla_key_made_key cells ck mnemonic (t := h + c) _ _
    ht)).trans inv_one_sub_key

/-- `favilla_key_lock_in_flight_stop_ecdsa` at most `2^64` rounds: the stop adds less than
    `2^-177 + 2·Qc·T/|R|`. -/
theorem favilla_key_lock_in_flight_stop_num_ecdsa {M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt) (hr : Cv.r.val = _root_.PQSB.secpR)
    (hcv : Cv.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59) (ord : FavPub I 79 → Digests h → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → Digests h → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → Digests h → ℕ → Bool) (T Qc Qh : ℕ)
    (hT : T ≤ 2 ^ 64)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R
      (Digests h) Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConA Cv key (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht μ D
          ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht (favDig h) sgn) Vault.made T
          (favillaFlight (segwitChecks Cv key h (Script.gatePc 79 c (List.ofFn D)))
            (List.ofFn D) c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D) +
        ((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R) :=
  (favilla_key_lock_in_flight_stop_ecdsa Cv hr hcv key cells ck mnemonic κ hκ h c hh hc hn ht μ
    D hD ord gate sgn T Qc Qh adv hadv).trans
    (add_le_add le_rfl (favilla_stop_num h T Qc (by omega) hT))

/-- **The Favilla KEY at level 88** (`pqv_layout(88)`: lengths `(55, 59, ..., 59)`, 9
    positions, 4 pins, `PQV_CUTOFF = 120`) in flight with its stop, at most `2^64` rounds,
    given that it returns the vault: `α ≤ 2^-88.093`, for any cell order `cells`. -/
theorem favilla_key_lock_in_flight_88 {M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt) (hr : Cv.r.val = _root_.PQSB.secpR)
    (hcv : Cv.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (ord : FavPub I 79 → Digests 9 → Option (Fin 9 → Fin 79))
    (gate : FavPub I 79 → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → Digests 9 → ℕ → Bool) (T Qc Qh : ℕ)
    (hT : T ≤ 2 ^ 64)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R
      (Digests 9) Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConA Cv key (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic 9 4
          (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD88 ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic 9 4 (by norm_num) (favDig 9) sgn)
          Vault.made T
          (favillaFlight (segwitChecks Cv key 9 (Script.gatePc 79 4
            (List.ofFn _root_.PQSB.segwitD88))) (List.ofFn _root_.PQSB.segwitD88) 4) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := 9 + 4) (fun _ _ _ => true)
          (fun _ => true) (by norm_num)) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
          (Qc + 1) * (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ))) +
        ((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R) := by
  refine (favilla_key_lock_in_flight_stop_num_ecdsa Cv hr hcv key cells ck mnemonic κ hκ 9 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD88
    (by decide) ord gate sgn T Qc Qh hT adv hadv).trans ?_
  gcongr
  exact segwit_alpha_88

/-- **The Favilla KEY at level 80** (`pqv_layout(80)`: lengths `(56, 59, ..., 59)`, 9
    positions, 4 pins, `PQV_CUTOFF = 120`) in flight with its stop, at most `2^64` rounds,
    given that it returns the vault: `α ≤ 2^-80.093`, for any cell order `cells`. -/
theorem favilla_key_lock_in_flight_80 {M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt) (hr : Cv.r.val = _root_.PQSB.secpR)
    (hcv : Cv.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (ord : FavPub I 79 → Digests 9 → Option (Fin 9 → Fin 79))
    (gate : FavPub I 79 → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → Digests 9 → ℕ → Bool) (T Qc Qh : ℕ)
    (hT : T ≤ 2 ^ 64)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R
      (Digests 9) Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConA Cv key (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic 9 4
          (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD80 ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic 9 4 (by norm_num) (favDig 9) sgn)
          Vault.made T
          (favillaFlight (segwitChecks Cv key 9 (Script.gatePc 79 4
            (List.ofFn _root_.PQSB.segwitD80))) (List.ofFn _root_.PQSB.segwitD80) 4) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := 9 + 4) (fun _ _ _ => true)
          (fun _ => true) (by norm_num)) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
          (Qc + 1) * (2 : ℝ≥0∞) ^ (-(80093 / 1000 : ℝ))) +
        ((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R) := by
  refine (favilla_key_lock_in_flight_stop_num_ecdsa Cv hr hcv key cells ck mnemonic κ hκ 9 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD80
    (by decide) ord gate sgn T Qc Qh hT adv hadv).trans ?_
  gcongr
  exact segwit_alpha_80

end key
end Introspection.PQSB
