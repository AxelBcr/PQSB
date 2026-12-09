import Introspection.Script.Main
import Introspection.Compose.TagsLevels
import Introspection.Compose.FavillaAlpha

/-! Theorem 2 at a 32-byte `OP_RETURN` nonce (answer 3 of the reply to issue 7).

    The nonce of one signing round is 32 independent uniform bytes: `Nonce32 = Fin 32 → Fin 256`,
    a type with `2^256` values (`nonce32_card`) and a uniform sampler (`SampleableType`, the
    instance of `Fin n → α` of VCVio). The signer of Theorem 2 draws one such nonce per round,
    `T` rounds independently and uniformly (`ρs ← $ᵗ (Fin T → R)` in `Construction.experiment`),
    after the adversary's tree, so after its message is fixed. The theorems here are those of
    Theorem 2 and of the lock in flight at `R := Nonce32`, with the nonce term written over
    `2^256`:

    * `unforgeable_nonce32`: `Construction.unforgeable` at `Nonce32`.
    * `tags_lock_in_flight_real_80_nonce32`, `_88_nonce32`: the lock with tags at levels 80 and 88
      (`tags_lock_in_flight_real_80`, `_88`), nonce term `(Qc T + T (T - 1)/2) / 2^256`.
    * `favilla_key_lock_in_flight_80_nonce32`, `_88_nonce32`: the Favilla KEY at its two built
      levels (`favilla_key_lock_in_flight_80`, `_88`), the two nonce terms over `2^256`.
    * `nonce_term_ge_one_of_small_room`: the other direction. A nonce set that the signer can
      exhaust (`|R| ≤ T`, `T ≥ 3`) makes the nonce term at least one, so Theorem 2 says nothing:
      a capped room of about `2^30` nonces is not an instance of Appendix F as it stands.
    * `tagsAimOk_never`: a signer that never returns (`aim` gives no tags) satisfies
      `TagsAimOk`, so the in-flight bounds are safety bounds: they hold for a signer that never
      lets the owner spend. That the signer returns (`solve_tags`) is not part of them.

    What stays outside, as in Theorem 2: the nonces are uniform and independent of each other and
    of the message; a counter known in advance, or nonces that the forger chooses, are not. -/
namespace Introspection.Josh
open scoped ENNReal

/-- The nonce of the `OP_RETURN` output of a signing round: 32 bytes. -/
abbrev Nonce32 : Type := Fin 32 → Fin 256

/-- A 32-byte nonce takes `2^256` values. -/
theorem nonce32_card : Fintype.card Nonce32 = 2 ^ 256 := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- `nonce32_card` in `ℝ≥0∞`, the form of the nonce term. -/
theorem nonce32_card_ennreal : ((Fintype.card Nonce32 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by
  rw [nonce32_card, Nat.cast_pow, Nat.cast_ofNat]

/-- The nonce term of Theorem 2 is at least one when the nonce set can be exhausted: with
    `|R| ≤ T` rounds and `T ≥ 3`, `(Qc T + T (T - 1)/2) / |R| ≥ 1`. -/
theorem nonce_term_ge_one_of_small_room {R : Type} [Fintype R] (T Qc : ℕ) (hT : 3 ≤ T)
    (hR : Fintype.card R ≤ T) :
    1 ≤ ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R := by
  have hTT : T ≤ T * (T - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    exact Nat.mul_le_mul_left T (by omega)
  have hle : Fintype.card R ≤ Qc * T + T * (T - 1) / 2 := by omega
  have hb0 : ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Qc * T + T * (T - 1) / 2 := by omega
    exact_mod_cast this.ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inr hb0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hle

end Introspection.Josh

namespace Introspection.Script.Construction
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M W G : Type} {t : Nat}

/-- **Theorem 2 at a 32-byte nonce.** `Construction.unforgeable` with the nonce space
    `Fin 32 → Fin 256`: the nonce term is `(Qc T + T (T - 1)/2) / 2^256`. -/
theorem unforgeable_nonce32 [Fintype M] [DecidableEq M] [SampleableType W] [Fintype X]
    [DecidableEq X] [SampleableType V] (c : Construction X V K P N S t W G)
    (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc : Nat) (adv : Adversary X V P M Josh.Nonce32 W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.advantage T adv ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      Malleable.advantage c.base (c.botReduction adv) +
      ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 + (Qc + 1) * α := by
  have h := c.unforgeable sim α Γ hα hΓ T Qc adv hadv
  rwa [Josh.nonce32_card_ennreal] at h

end Introspection.Script.Construction

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- A signer that never returns, `aim` giving no tags, satisfies `TagsAimOk`: the hypothesis
    of the in-flight theorems for the lock with tags constrains what the signer may release,
    not that it releases anything. -/
theorem tagsAimOk_never {E : ℕ} (L : Script.TagLayout) (h : ℕ) :
    TagsAimOk (E := E) L h (fun _ => none) := fun _ _ hts => by simp at hts

/-- **Level 80 of the lock with tags in flight at a 32-byte nonce**: `tags_lock_in_flight_real_80`
    with the nonce space `Fin 32 → Fin 256`, the nonce term over `2^256`. -/
theorem tags_lock_in_flight_real_80_nonce32 {M : Type} [Fintype M] [DecidableEq M] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M Josh.Nonce32 (Digests 8)
      Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 56) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L422))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 56)) Script.L422) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ)) := by
  have h := tags_lock_in_flight_real_80 (R := Josh.Nonce32) C hr hc key aux gate pub aim haim
    T Qc Qh adv hadv
  rwa [Josh.nonce32_card_ennreal] at h

/-- **Level 88 of the lock with tags in flight at a 32-byte nonce**: `tags_lock_in_flight_real_88`
    with the nonce space `Fin 32 → Fin 256`, the nonce term over `2^256`. -/
theorem tags_lock_in_flight_real_88_nonce32 {M : Type} [Fintype M] [DecidableEq M] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M Josh.Nonce32 (Digests 8)
      Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 55) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L422))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 55)) Script.L422) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(87999 / 1000 : ℝ)) := by
  have h := tags_lock_in_flight_real_88 (R := Josh.Nonce32) C hr hc key aux gate pub aim haim
    T Qc Qh adv hadv
  rwa [Josh.nonce32_card_ennreal] at h

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I]

/-- **The Favilla KEY at level 80 in flight at a 32-byte nonce**: `favilla_key_lock_in_flight_80`
    with the nonce space `Fin 32 → Fin 256`, both nonce terms over `2^256`. -/
theorem favilla_key_lock_in_flight_80_nonce32 {M : Type} [Fintype M] [DecidableEq M] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt)
    (hr : Cv.r.val = _root_.PQSB.secpR) (hcv : Cv.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (ord : FavPub I 79 → Digests 9 → Option (Fin 9 → Fin 79))
    (gate : FavPub I 79 → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → Digests 9 → ℕ → Bool) (T Qc Qh : ℕ)
    (hT : T ≤ 2 ^ 64)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M Josh.Nonce32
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
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
          (Qc + 1) * (2 : ℝ≥0∞) ^ (-(80093 / 1000 : ℝ))) +
        ((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have h := favilla_key_lock_in_flight_80 (R := Josh.Nonce32) Cv hr hcv key cells ck mnemonic κ
    hκ ord gate sgn T Qc Qh hT adv hadv
  rwa [Josh.nonce32_card_ennreal] at h

/-- **The Favilla KEY at level 88 in flight at a 32-byte nonce**: `favilla_key_lock_in_flight_88`
    with the nonce space `Fin 32 → Fin 256`, both nonce terms over `2^256`. -/
theorem favilla_key_lock_in_flight_88_nonce32 {M : Type} [Fintype M] [DecidableEq M] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (Cv : _root_.PQSB.CurveData qS Pt)
    (hr : Cv.r.val = _root_.PQSB.secpR) (hcv : Cv.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (ord : FavPub I 79 → Digests 9 → Option (Fin 9 → Fin 79))
    (gate : FavPub I 79 → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → Digests 9 → ℕ → Bool) (T Qc Qh : ℕ)
    (hT : T ≤ 2 ^ 64)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M Josh.Nonce32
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
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
          (Qc + 1) * (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ))) +
        ((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have h := favilla_key_lock_in_flight_88 (R := Josh.Nonce32) Cv hr hcv key cells ck mnemonic κ
    hκ ord gate sgn T Qc Qh hT adv hadv
  rwa [Josh.nonce32_card_ennreal] at h

end key
end Introspection.PQSB
