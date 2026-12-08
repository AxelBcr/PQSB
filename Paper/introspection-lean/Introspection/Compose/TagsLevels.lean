import Introspection.Compose.TagsFlight

/-! The levels of the lock with tags in flight (`p2wsh_tags.LEVELS`), the real builder: the
    builder of `p2wsh_tags.TagLock.level` (`p2wsh.Lock.generate` at the longest length,
    `L = 2^247 - 1`, run again until its commitments are pairwise distinct, no cap), Core's
    ECDSA checks, the signer with any tags that the rule accepts (`TagsAimOk`; `solve_tags`
    is one) and the level's cap on the pairs of an order and an aim (`tagPairCount`).

    `tags_lock_in_flight_real_<b>`: `tags_lock_in_flight_real_ecdsa` at the level's layout,
    lengths and cap, with `α ≤ 2^-(b - 0.001)` (`tags_alpha_<b>`, `TagsNum.lean`):

      `(2^(h+1) + 1) (Qh + 1) 2^-152 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) 2^-(b - 0.001)`.

    | level | layout | commitments | positions | `T` of position 0 | cap |
    | 64, 72, 80, 88 | `AllBlCllllf 422` | 113 | 8 | 58, 57, 56, 55 | 1 |
    | 79, 87, 95 | `AlBllCllllf 224` | 113 | 8 | 56, 55, 54 | 2 |
    | 77, 85, 93 | `AllBlClllllf 424` | 82 | 9 | 57, 56, 55 | 4 |

    `tags_lock_in_flight_80`: level 80 (the default of `p2wsh new`) for the builder run at most
    `N + 1` times. The paper's 96-bit row (`tab:segwit-levels`) has no level in the code; its
    `α` is `tags_alpha_96`. Not proved: the part of the signer's draws that a cap keeps and its
    tries (simulated, `p2wsh_tags.DRAWS`), `solve_tags` itself. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- **Level 64 of the lock with tags in flight, real builder**: `AllBlCllllf 422`, 113
    commitments, 8 positions, 3 groups, lengths `(58, 59, ..., 59)`, cap 1:
    `α ≤ 2^-63.999`. -/
theorem tags_lock_in_flight_real_64 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 58) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L422))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 58)) Script.L422) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(63999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux Script.L422 Script.L422_ok Script.L422_h Script.L422_c
    (by norm_num) (by norm_num) 1 (tagsD8 58) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_64

/-- **Level 72 of the lock with tags in flight, real builder**: `AllBlCllllf 422`, 113
    commitments, 8 positions, 3 groups, lengths `(57, 59, ..., 59)`, cap 1:
    `α ≤ 2^-71.999`. -/
theorem tags_lock_in_flight_real_72 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 57) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L422))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 57)) Script.L422) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(71999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux Script.L422 Script.L422_ok Script.L422_h Script.L422_c
    (by norm_num) (by norm_num) 1 (tagsD8 57) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_72

/-- **Level 77 of the lock with tags in flight, real builder**: `AllBlClllllf 424`, 82
    commitments, 9 positions, 3 groups, lengths `(57, 59, ..., 59)`, cap 4:
    `α ≤ 2^-76.999`. -/
theorem tags_lock_in_flight_real_77 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 82)))
    (gate : (Fin 82 → Bytes) → Digests 9 → (Fin (9 + 3) → Sel 82) → (Fin (9 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 82) → Option (List (Fin 82)))
    (haim : TagsAimOk Script.L424 9 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 82 → Bytes) M R (Digests 9) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L424 Script.L424_ok 9 3
        Script.L424_h Script.L424_c (by norm_num) (by norm_num) 4 (tagsD9 57) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (9 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 9 (Script.tagsGatePc 82 Script.L424))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD9 57)) Script.L424) adv ≤
      (2 ^ 10 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(76999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 82) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_82 aux Script.L424 Script.L424_ok Script.L424_h Script.L424_c
    (by norm_num) (by norm_num) 4 (tagsD9 57) (tagsD9_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (9 + 1)) = 2 ^ 10 by norm_num]
  gcongr
  exact tags_alpha_77

/-- **Level 79 of the lock with tags in flight, real builder**: `AlBllCllllf 224`, 113
    commitments, 8 positions, 3 groups, lengths `(56, 59, ..., 59)`, cap 2:
    `α ≤ 2^-78.999`. -/
theorem tags_lock_in_flight_real_79 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L224 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L224 Script.L224_ok 8 3
        Script.L224_h Script.L224_c (by norm_num) (by norm_num) 2 (tagsD8 56) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L224))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 56)) Script.L224) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(78999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux Script.L224 Script.L224_ok Script.L224_h Script.L224_c
    (by norm_num) (by norm_num) 2 (tagsD8 56) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_79

/-- **Level 80 of the lock with tags in flight, real builder**: `AllBlCllllf 422`, 113
    commitments, 8 positions, 3 groups, lengths `(56, 59, ..., 59)`, cap 1:
    `α ≤ 2^-79.999`. -/
theorem tags_lock_in_flight_real_80 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 56) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L422))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 56)) Script.L422) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux Script.L422 Script.L422_ok Script.L422_h Script.L422_c
    (by norm_num) (by norm_num) 1 (tagsD8 56) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_80

/-- **Level 85 of the lock with tags in flight, real builder**: `AllBlClllllf 424`, 82
    commitments, 9 positions, 3 groups, lengths `(56, 59, ..., 59)`, cap 4:
    `α ≤ 2^-84.999`. -/
theorem tags_lock_in_flight_real_85 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 82)))
    (gate : (Fin 82 → Bytes) → Digests 9 → (Fin (9 + 3) → Sel 82) → (Fin (9 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 82) → Option (List (Fin 82)))
    (haim : TagsAimOk Script.L424 9 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 82 → Bytes) M R (Digests 9) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L424 Script.L424_ok 9 3
        Script.L424_h Script.L424_c (by norm_num) (by norm_num) 4 (tagsD9 56) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (9 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 9 (Script.tagsGatePc 82 Script.L424))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD9 56)) Script.L424) adv ≤
      (2 ^ 10 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(84999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 82) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_82 aux Script.L424 Script.L424_ok Script.L424_h Script.L424_c
    (by norm_num) (by norm_num) 4 (tagsD9 56) (tagsD9_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (9 + 1)) = 2 ^ 10 by norm_num]
  gcongr
  exact tags_alpha_85

/-- **Level 87 of the lock with tags in flight, real builder**: `AlBllCllllf 224`, 113
    commitments, 8 positions, 3 groups, lengths `(55, 59, ..., 59)`, cap 2:
    `α ≤ 2^-86.999`. -/
theorem tags_lock_in_flight_real_87 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L224 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L224 Script.L224_ok 8 3
        Script.L224_h Script.L224_c (by norm_num) (by norm_num) 2 (tagsD8 55) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L224))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 55)) Script.L224) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(86999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux Script.L224 Script.L224_ok Script.L224_h Script.L224_c
    (by norm_num) (by norm_num) 2 (tagsD8 55) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_87

/-- **Level 88 of the lock with tags in flight, real builder**: `AllBlCllllf 422`, 113
    commitments, 8 positions, 3 groups, lengths `(55, 59, ..., 59)`, cap 1:
    `α ≤ 2^-87.999`. -/
theorem tags_lock_in_flight_real_88 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 55) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L422))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 55)) Script.L422) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(87999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux Script.L422 Script.L422_ok Script.L422_h Script.L422_c
    (by norm_num) (by norm_num) 1 (tagsD8 55) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_88

/-- **Level 93 of the lock with tags in flight, real builder**: `AllBlClllllf 424`, 82
    commitments, 9 positions, 3 groups, lengths `(55, 59, ..., 59)`, cap 4:
    `α ≤ 2^-92.999`. -/
theorem tags_lock_in_flight_real_93 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 82)))
    (gate : (Fin 82 → Bytes) → Digests 9 → (Fin (9 + 3) → Sel 82) → (Fin (9 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 82) → Option (List (Fin 82)))
    (haim : TagsAimOk Script.L424 9 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 82 → Bytes) M R (Digests 9) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L424 Script.L424_ok 9 3
        Script.L424_h Script.L424_c (by norm_num) (by norm_num) 4 (tagsD9 55) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (9 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 9 (Script.tagsGatePc 82 Script.L424))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD9 55)) Script.L424) adv ≤
      (2 ^ 10 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(92999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 82) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_82 aux Script.L424 Script.L424_ok Script.L424_h Script.L424_c
    (by norm_num) (by norm_num) 4 (tagsD9 55) (tagsD9_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (9 + 1)) = 2 ^ 10 by norm_num]
  gcongr
  exact tags_alpha_93

/-- **Level 95 of the lock with tags in flight, real builder**: `AlBllCllllf 224`, 113
    commitments, 8 positions, 3 groups, lengths `(54, 59, ..., 59)`, cap 2:
    `α ≤ 2^-94.999`. -/
theorem tags_lock_in_flight_real_95 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L224 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L224 Script.L224_ok 8 3
        Script.L224_h Script.L224_c (by norm_num) (by norm_num) 2 (tagsD8 54) gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT (2 ^ 247 - 1) aux (8 + 3) (by norm_num))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L224))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 54)) Script.L224) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(94999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_real_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux Script.L224 Script.L224_ok Script.L224_h Script.L224_c
    (by norm_num) (by norm_num) 2 (tagsD8 54) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_95

/-- **Level 80 of the lock with tags in flight** (the default of `p2wsh new`): `AllBlCllllf
    422`, 113 commitments, 8 positions, 3 groups, lengths `(56, 59, ..., 59)`, cap 1, the
    builder run at most `N + 1` times: `α ≤ 2^-79.999`. -/
theorem tags_lock_in_flight_80 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {N : ℕ} (aux : ProbComp (Equiv.Perm (Fin 113))) (hN : 1 ≤ N)
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin 113 → Bytes) M R (Digests 8) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConA C key (by norm_num) (2 ^ 247 - 1) aux N Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 56) gate pub aim
        haim).flightAdvantage T
        (lockFlight (segwitChecks C key 8 (Script.tagsGatePc 113 Script.L422))
          fun p => Script.tagsLock p pub (List.ofFn (tagsD8 56)) Script.L422) adv ≤
      (2 ^ 9 + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R +
        (Qc + 1) * (2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ)) := by
  refine (tags_lock_in_flight_ecdsa (E := 113) C hr hc key (by norm_num) (by norm_num)
    (2 ^ 247 - 1) hm_tags_113 aux hN Script.L422 Script.L422_ok Script.L422_h Script.L422_c
    (by norm_num) (by norm_num) 1 (tagsD8 56) (tagsD8_le (by norm_num)) gate pub aim haim T Qc
    Qh adv hadv).trans ?_
  rw [show ((2 : ℝ≥0∞) ^ (8 + 1)) = 2 ^ 9 by norm_num]
  gcongr
  exact tags_alpha_80

end Introspection.PQSB
