import Introspection.Josh.Pick
import Introspection.Josh.UnionLock

/-! A searcher that picks among the passing answers of a signer at the real locks of the reply to
    issue 7 (answer 6). `Pick.lean` states for any construction with `ForgerBound α`, for any
    oracle table and any nonces of a signer that runs `T` rounds on the message `m`:

    * the answer of the first passing round is satisfied by a fresh uniform challenge with
      probability at most `α` (`ForgerBound.sign_le`);
    * a searcher that picks among the `N` passing rounds is satisfied with probability at most
      `N * α` (`ForgerBound.pick_le`).

    Here the two statements side by side for the lock with tags at levels 80 and 88 (113
    commitments, 8 positions, 3 groups, cap 1; `α = 2^-79.999` and `2^-87.999`) and for the lock
    with pins at levels 80 and 88 (79 commitments, 9 positions, 4 pins, at most 120
    arrangements; `α = 2^-80.093` and `2^-88.093`): `tags_rounds_real_80`, `_88`,
    `segwit_rounds_real_80`, `_88`. They differ from `tags_pick_real_80` and its siblings of
    `UnionLock.lean` in the candidates: there the `n` candidate payloads are given, here they are
    the passing rounds of a signer, whatever nonces it drew and whatever the oracle is, and the
    answer of Theorem 2 is one of them. The bound is an upper bound; that a picker reaches `N * α`
    at these locks is not proved (`PickToy` shows it for a toy). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Script
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- **The lock with tags at level 80, the first passing round and a pick.** For any oracle
    table `chal` and nonces `ρs` of a signer on the message `m`: the answer of the first passing
    round is satisfied by a fresh uniform challenge with probability at most `α = 2^-79.999`,
    a pick among the passing rounds with probability at most `N * α`. -/
theorem tags_rounds_real_80 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (H : Point → Answer)
    (k : (Fin 113 → Bytes) × (Fin 113 → Bytes)) {M R : Type} {T : ℕ}
    (chal : M × R → Digests 8) (m : M) (ρs : Fin T → R) :
    let c := tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
      Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 56) gate pub aim haim
    (∀ ρ g, c.sign H chal k m ρs = some (ρ, g) →
        Pr{let w ← $ᵗ (Digests 8)}[c.Opens H k g w] ≤ (2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ))) ∧
      Pr{let w ← $ᵗ (Digests 8)}[c.PickOpens H k chal m ρs w] ≤
        (c.passing H k chal m ρs).card * (2 : ℝ≥0∞) ^ (-(79999 / 1000 : ℝ)) :=
  ⟨fun _ _ hs => (tags_forgerBound_real_80 C hr hc key aux gate pub aim haim).sign_le H k chal
      m ρs hs,
    (tags_forgerBound_real_80 C hr hc key aux gate pub aim haim).pick_le H k chal m ρs⟩

/-- **The lock with tags at level 88, the first passing round and a pick**, `α = 2^-87.999`. -/
theorem tags_rounds_real_88 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt)
    (aux : ProbComp (Equiv.Perm (Fin 113)))
    (gate : (Fin 113 → Bytes) → Digests 8 → (Fin (8 + 3) → Sel 113) → (Fin (8 + 3) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin 113) → Option (List (Fin 113)))
    (haim : TagsAimOk Script.L422 8 aim) (H : Point → Answer)
    (k : (Fin 113 → Bytes) × (Fin 113 → Bytes)) {M R : Type} {T : ℕ}
    (chal : M × R → Digests 8) (m : M) (ρs : Fin T → R) :
    let c := tagsConRealA C key (by norm_num) (2 ^ 247 - 1) aux Script.L422 Script.L422_ok 8 3
      Script.L422_h Script.L422_c (by norm_num) (by norm_num) 1 (tagsD8 55) gate pub aim haim
    (∀ ρ g, c.sign H chal k m ρs = some (ρ, g) →
        Pr{let w ← $ᵗ (Digests 8)}[c.Opens H k g w] ≤ (2 : ℝ≥0∞) ^ (-(87999 / 1000 : ℝ))) ∧
      Pr{let w ← $ᵗ (Digests 8)}[c.PickOpens H k chal m ρs w] ≤
        (c.passing H k chal m ρs).card * (2 : ℝ≥0∞) ^ (-(87999 / 1000 : ℝ)) :=
  ⟨fun _ _ hs => (tags_forgerBound_real_88 C hr hc key aux gate pub aim haim).sign_le H k chal
      m ρs hs,
    (tags_forgerBound_real_88 C hr hc key aux gate pub aim haim).pick_le H k chal m ρs⟩

/-- **The lock with pins at level 80, the first passing round and a pick**, `α = 2^-80.093`. -/
theorem segwit_rounds_real_80 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (Lw : ℕ)
    [NeZero (freeWidth Lw 79)] (aux : ProbComp (Equiv.Perm (Fin 79)))
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (H : Point → Answer)
    (k : (Fin 79 → Bytes) × (Fin 79 → Bytes)) {M R : Type} {T : ℕ}
    (chal : M × R → Digests 9) (m : M) (ρs : Fin T → R) :
    let c := segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4 (by norm_num)
      (by norm_num) 120 _root_.PQSB.segwitD80 gate pub
    (∀ ρ g, c.sign H chal k m ρs = some (ρ, g) →
        Pr{let w ← $ᵗ (Digests 9)}[c.Opens H k g w] ≤ (2 : ℝ≥0∞) ^ (-(80093 / 1000 : ℝ))) ∧
      Pr{let w ← $ᵗ (Digests 9)}[c.PickOpens H k chal m ρs w] ≤
        (c.passing H k chal m ρs).card * (2 : ℝ≥0∞) ^ (-(80093 / 1000 : ℝ)) :=
  ⟨fun _ _ hs => (segwit_forgerBound_real_80 C hr hc key Lw aux gate pub).sign_le H k chal m ρs hs,
    (segwit_forgerBound_real_80 C hr hc key Lw aux gate pub).pick_le H k chal m ρs⟩

/-- **The lock with pins at level 88, the first passing round and a pick**, `α = 2^-88.093`. -/
theorem segwit_rounds_real_88 {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (Lw : ℕ)
    [NeZero (freeWidth Lw 79)] (aux : ProbComp (Equiv.Perm (Fin 79)))
    (gate : (Fin 79 → Bytes) → Digests 9 → (Fin (9 + 4) → Sel 79) → (Fin (9 + 4) → Bytes) →
      ℕ → Bytes × Bytes × Bytes) (pub : Bytes) (H : Point → Answer)
    (k : (Fin 79 → Bytes) × (Fin 79 → Bytes)) {M R : Type} {T : ℕ}
    (chal : M × R → Digests 9) (m : M) (ρs : Fin T → R) :
    let c := segwitConRealA C key (by norm_num) (by norm_num) Lw aux 9 4 (by norm_num)
      (by norm_num) 120 _root_.PQSB.segwitD88 gate pub
    (∀ ρ g, c.sign H chal k m ρs = some (ρ, g) →
        Pr{let w ← $ᵗ (Digests 9)}[c.Opens H k g w] ≤ (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ))) ∧
      Pr{let w ← $ᵗ (Digests 9)}[c.PickOpens H k chal m ρs w] ≤
        (c.passing H k chal m ρs).card * (2 : ℝ≥0∞) ^ (-(88093 / 1000 : ℝ)) :=
  ⟨fun _ _ hs => (segwit_forgerBound_real_88 C hr hc key Lw aux gate pub).sign_le H k chal m ρs hs,
    (segwit_forgerBound_real_88 C hr hc key Lw aux gate pub).pick_le H k chal m ρs⟩

end Introspection.PQSB
