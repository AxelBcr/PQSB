import Introspection.Josh.Union
import Introspection.Compose.TagsLevels
import Introspection.Compose.RealEcdsaSegwit
import Introspection.Compose.FavillaAlpha

/-! `ForgerBound` of the locks of the reply to issue 7 (answers 4 and 6), as statements.

    In `tags_lock_in_flight_real_80` and its siblings the forger's bound `α` of Theorem 2 is an
    argument of the proof: `pool_forgerBound` gives `ForgerBound (segwitAlpha μ D)` and
    `tags_alpha_80` bounds that number. Here the bound is a theorem about the construction of the
    level: for the lock with tags (113 commitments, 8 positions, 3 groups, cap 1) and the lock
    with pins (79 commitments, 9 positions, 4 pins, at most 120 arrangements), against the real
    builder, for a signer whose tags the rule accepts (`TagsAimOk`, the lock with tags):

    * `tags_forgerBound_real_80`, `_88`: `ForgerBound (2^-79.999)` and `ForgerBound (2^-87.999)`.
    * `segwit_forgerBound_real_80`, `_88`: `ForgerBound (2^-80.093)` and `ForgerBound (2^-88.093)`.

    `ForgerBound α` says that, for one released payload, a uniform challenge admits a passing
    variant of it with probability at most `α`: the success of one try. With
    `ForgerBound.union` it gives `n * α` for a searcher that may release any of `n` payloads:
    * `tags_pick_real_80`, `_88`, `segwit_pick_real_80`, `_88`: that statement at the four levels.
    These are bounds on the signer's payloads as the model builds them (`poolSearch`), whatever
    the owner's search does; that the search returns a payload (`θ`) is not part of them. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- **`ForgerBound` of the lock with tags against the real builder**, `α = segwitAlpha μ D`:
    the part of `tags_lock_in_flight_real_ecdsa` that bounds the forger's success per try. -/
theorem tags_forgerBound_real {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) {E h c : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E)))
    (L : Script.TagLayout) (hL : L.Ok) (hLh : L.h = h) (hLc : L.c = c) (hh : 0 < h)
    (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin E) → Option (List (Fin E)))
    (haim : TagsAimOk L h aim) :
    (tagsConRealA C key (by omega) Lw aux L hL h c hLh hLc (by omega)
        (lt_of_le_of_lt (show E + 5 * h + c ≤ 900 by omega) (by norm_num)) μ D gate pub aim
        haim).ForgerBound (segwitAlpha μ D) :=
  pool_forgerBound C hr hc key (by omega) Lw aux 0 h c (by omega) μ D hD gate
    (tagsPool (by omega) L h c pub (List.ofFn D) aim)
    (tags_impl_pool (by omega) L hL h c hLh hLc hh hhc
      (lt_of_le_of_lt (show E + 5 * h + c + 2 ≤ 900 by omega) (by norm_num)) pub (List.ofFn D)
      List.length_ofFn aim)
    (tags_aimOk (by omega) L h c hLc pub (List.ofFn D) aim haim)
    (tags_reads (by omega) L hL h c hLh hLc
      (lt_of_le_of_lt (show E + 5 * h + c ≤ 900 by omega) (by norm_num)) pub (List.ofFn D) aim
      haim)
    (tagPairCount L h c)
    (fun G Tg => tags_orderCount_le (by omega) L h c hLc pub (List.ofFn D) aim G Tg)

/-- **Level 80 of the lock with tags, `ForgerBound (2^-79.999)`**: `AllBlCllllf 422`, 113
    commitments, 8 positions, 3 groups, lengths `(56, 59, ..., 59)`, cap 1. -/
theorem tags_forgerBound_real_80 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 56) gate pub aim
        haim).ForgerBound ((2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ))) :=
  fun H k g₀ hg =>
    (tags_forgerBound_real (E := 113) C hr hc key (by norm_num) (by norm_num) (2 ^ 247 - 1) aux
      Script.L422 Script.L422_ok Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1
      (tagsD8 56) (tagsD8_le (by norm_num)) gate pub aim haim H k g₀ hg).trans tags_alpha_80

/-- **Level 88 of the lock with tags, `ForgerBound (2^-87.999)`**: `AllBlCllllf 422`, 113
    commitments, 8 positions, 3 groups, lengths `(55, 59, ..., 59)`, cap 1. -/
theorem tags_forgerBound_real_88 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) :
    (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
        Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 55) gate pub aim
        haim).ForgerBound ((2 : ℝ≥0∞) ^ (-(87999 / 1000 : ℝ))) :=
  fun H k g₀ hg =>
    (tags_forgerBound_real (E := 113) C hr hc key (by norm_num) (by norm_num) (2 ^ 247 - 1) aux
      Script.L422 Script.L422_ok Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1
      (tagsD8 55) (tagsD8_le (by norm_num)) gate pub aim haim H k g₀ hg).trans tags_alpha_88

/-- **`ForgerBound` of the lock with pins against the real builder**, `α = segwitAlpha μ D`. -/
theorem segwit_forgerBound_real {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) {E h c : ℕ} (hE4 : 4 ≤ E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E)))
    (hh : 0 < h) (hch : c ≤ h) (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) :
    (segwitConRealA C key (by omega) (by omega) Lw aux h c hch (by omega) μ D gate
        pub).ForgerBound (segwitAlpha μ D) := by
  have hE0 : 0 < E := by omega
  have hEb : E < 256 ^ 3 := by omega
  have ht : 0 < h + c := by omega
  have e : segwitConRealA C key hE0 hEb Lw aux h c hch ht μ D gate pub =
      poolConRealA C key hE0 Lw aux h c ht μ D gate (pinsLock hE0 h c pub (List.ofFn D))
        (_root_.PQSB.arrangementCount E c h) (pins_reads hE0 hEb h c hch pub (List.ofFn D)) := by
    unfold segwitConRealA poolConRealA segwitConReal lockConReal
    congr 1
    exact segwitSearch_eq_poolSearch hE0 Lw aux 0 h c ht μ D gate pub (List.ofFn D)
  rw [e]
  exact pool_forgerBound C hr hc key hE0 Lw aux 0 h c ht μ D hD gate _
    (pins_impl hE0 hh hch hhc
      (lt_of_le_of_lt (show E + 3 * h + 1 ≤ 441 by omega) (by norm_num)) pub _ List.length_ofFn)
    (pins_aimOk hE0 h c hch pub _) (pins_reads hE0 hEb h c hch pub _)
    (_root_.PQSB.arrangementCount E c h) (fun G Tg => (pins_orderCount hE0 h c pub _ G Tg).le)

/-- **The 80-bit lock with pins, `ForgerBound (2^-80.093)`**: 79 commitments, 9 positions, 4
    pins, the lengths `(56, 59, ..., 59)` and at most 120 arrangements. -/
theorem segwit_forgerBound_real_80 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (Lw : ℕ)
    [NeZero (freeWidth Lw 79)] (aux : ProbComp (Equiv.Perm (Fin 79)))
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) :
    (segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4 (by norm_num) (by norm_num)
        120 _root_.PQSB.segwitD80 gate pub).ForgerBound
      ((2 : ℝ≥0∞) ^ (-(80093 / 1000 : ℝ))) :=
  fun H k g₀ hg =>
    (segwit_forgerBound_real (E := 79) (h := 9) (c := 4) C hr hc key (by norm_num)
      (by norm_num) Lw aux (by norm_num) (by norm_num) (by norm_num) 120
      _root_.PQSB.segwitD80 (by decide) gate pub H k g₀ hg).trans segwit_alpha_80

/-- **The 88-bit lock with pins, `ForgerBound (2^-88.093)`**: 79 commitments, 9 positions, 4
    pins, the lengths `(55, 59, ..., 59)` and at most 120 arrangements. -/
theorem segwit_forgerBound_real_88 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (Lw : ℕ)
    [NeZero (freeWidth Lw 79)] (aux : ProbComp (Equiv.Perm (Fin 79)))
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) :
    (segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4 (by norm_num) (by norm_num)
        120 _root_.PQSB.segwitD88 gate pub).ForgerBound
      ((2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ))) :=
  fun H k g₀ hg =>
    (segwit_forgerBound_real (E := 79) (h := 9) (c := 4) C hr hc key (by norm_num)
      (by norm_num) Lw aux (by norm_num) (by norm_num) (by norm_num) 120
      _root_.PQSB.segwitD88 (by decide) gate pub H k g₀ hg).trans segwit_alpha_88

/-- **A searcher that picks among `n` answers, the lock with tags at level 80**: with the
    candidates `gs` fixed, each of them released by the search at some challenge, a uniform
    challenge admits a passing variant of one of them with probability at most `n * α`,
    `α = 2^-79.999` (`tags_forgerBound_real_80`, `ForgerBound.union`). -/
theorem tags_pick_real_80 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (H : Point → Answer)
    (k : (Fin 113 → Bytes) × (Fin 113 → Bytes)) {n : ℕ} (gs : Fin n → Script.Stack)
    (hgs : ∀ i, ∃ w, (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422
      Script.L422_ok 8 3 Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 56)
      gate pub aim haim).search H k w = some (gs i)) :
    Pr{let w ← $ᵗ (Digests 8)}[(tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422
        Script.L422_ok 8 3 Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1
        (tagsD8 56) gate pub aim haim).PicksWin H k gs w] ≤
      n * (2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ)) :=
  (tags_forgerBound_real_80 C hr hc key aux gate pub aim haim).union_picksWin H k gs hgs

/-- **A searcher that picks among `n` answers, the lock with tags at level 88**: with the
    candidates `gs` fixed, each of them released by the search at some challenge, a uniform
    challenge admits a passing variant of one of them with probability at most `n * α`,
    `α = 2^-87.999` (`tags_forgerBound_real_88`, `ForgerBound.union`). -/
theorem tags_pick_real_88 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (H : Point → Answer)
    (k : (Fin 113 → Bytes) × (Fin 113 → Bytes)) {n : ℕ} (gs : Fin n → Script.Stack)
    (hgs : ∀ i, ∃ w, (tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422
      Script.L422_ok 8 3 Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 55)
      gate pub aim haim).search H k w = some (gs i)) :
    Pr{let w ← $ᵗ (Digests 8)}[(tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422
        Script.L422_ok 8 3 Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1
        (tagsD8 55) gate pub aim haim).PicksWin H k gs w] ≤
      n * (2 : ℝ≥0∞) ^ (-(87999 / 1000 : ℝ)) :=
  (tags_forgerBound_real_88 C hr hc key aux gate pub aim haim).union_picksWin H k gs hgs

/-- **A searcher that picks among `n` answers, the lock with pins at level 80**: with the
    candidates `gs` fixed, each of them released by the search at some challenge, a uniform
    challenge admits a passing variant of one of them with probability at most `n * α`,
    `α = 2^-80.093` (`segwit_forgerBound_real_80`, `ForgerBound.union`). -/
theorem segwit_pick_real_80 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (Lw : ℕ)
    [NeZero (freeWidth Lw 79)] (aux : ProbComp (Equiv.Perm (Fin 79)))
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (H : Point → Answer)
    (k : (Fin 79 → Bytes) × (Fin 79 → Bytes)) {n : ℕ} (gs : Fin n → Script.Stack)
    (hgs : ∀ i, ∃ w, (segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4
      (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD80 gate pub).search H k w =
        some (gs i)) :
    Pr{let w ← $ᵗ (Digests 9)}[(segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4
        (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD80 gate pub).PicksWin H k gs w] ≤
      n * (2 : ℝ≥0∞) ^ (-(80093 / 1000 : ℝ)) :=
  (segwit_forgerBound_real_80 C hr hc key Lw aux gate pub).union_picksWin H k gs hgs

/-- **A searcher that picks among `n` answers, the lock with pins at level 88**: with the
    candidates `gs` fixed, each of them released by the search at some challenge, a uniform
    challenge admits a passing variant of one of them with probability at most `n * α`,
    `α = 2^-88.093` (`segwit_forgerBound_real_88`, `ForgerBound.union`). -/
theorem segwit_pick_real_88 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (Lw : ℕ)
    [NeZero (freeWidth Lw 79)] (aux : ProbComp (Equiv.Perm (Fin 79)))
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (H : Point → Answer)
    (k : (Fin 79 → Bytes) × (Fin 79 → Bytes)) {n : ℕ} (gs : Fin n → Script.Stack)
    (hgs : ∀ i, ∃ w, (segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4
      (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD88 gate pub).search H k w =
        some (gs i)) :
    Pr{let w ← $ᵗ (Digests 9)}[(segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4
        (by norm_num) (by norm_num) 120 _root_.PQSB.segwitD88 gate pub).PicksWin H k gs w] ≤
      n * (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ)) :=
  (segwit_forgerBound_real_88 C hr hc key Lw aux gate pub).union_picksWin H k gs hgs

end Introspection.PQSB
