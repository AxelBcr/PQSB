import Introspection.Josh.Key113
import Introspection.Josh.Key113x64
import Introspection.PQSB.FavillaKeyLock
import Introspection.PQSB.FavillaKey64Lock
import Introspection.PQSB.TagsAtRest
import Introspection.Compose.TagsNum

/-! The lock with tags against the Favilla KEY at rest, 113 commitments: the composition of
    `PQSB/TagsAtRest.lean` (the selection argument of the lock with tags, `tags_valid_keys`)
    with `Josh/Key113.lean` and `Josh/Key113x64.lean`, as `PQSB/FavillaKeyLock.lean` and
    `PQSB/FavillaKey64Lock.lean` do for the lock with pins.

    The lock is `Script.tagsLock` of the vault's commitments, a co-signature key `pub` and the
    lengths `lims` of `T`, with a layout `L` that is `Ok` (`L422` for levels 64 to 88: schedule
    `AllBlCllllf`, joins `422`, 8 positions, 3 groups), run under the oracle read at the hash
    points of the KEY (`fun x => G (.inl x)`), for signature checks that obey Core's key rule
    (`tagsAcceptsKeys`: there is no form for every signature check, see `TagsAtRest.lean`).
    The forger receives what the adversary of `favilla_key_at_rest_113` receives, queries any
    point of the KEY's oracle, outputs witness items, and wins when the lock accepts them and
    the KEY returns the vault. The first position's opening, at the entry that the selection
    rule takes for it (`tagsExt`), is then a valid opening in the chain game of the KEY.

    * `favilla_key_tags_lock_at_rest_joint`: for `1 ≤ E ≤ 126`, any layout `L` that is `Ok` with
      `h + c ≤ E`, any `lims` with `L.h` lengths: `Q·(κ + 2^-255) + (Q + 1)·2^-152`.
    * `favilla_key_tags_lock_at_rest_113`: 113 commitments, `L = 2^247 - 1`, 66 tries, `L422`,
      given that the KEY returns the vault: `(Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-125)`;
      `_80` and `_88` are its instances at the lengths `tagsD8 56` and `tagsD8 55` of the levels
      80 and 88.
    * `favilla_key64_tags_lock_at_rest_joint_125`, `favilla_key64_tags_lock_at_rest_113`: the
      same with the seed and the root of 64 bytes (the forger of the code, one query returns both
      halves), `Q·(κ + 2^-511) + (Q + 1)·2^-152` for `E ≤ 125`, and at 113 the factor
      `1 + 2^-125`.

    At rest only. A spend of the lock with tags that the KEY answers (its three tags and its
    openings) and the lock in flight against KEY-derived scalars at 113 are not covered: the
    in-flight KEY theorems (`favilla_key_lock_in_flight_*`) still have `E ≤ 110`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-- The lock with tags accepts the witness items `w` under the KEY's oracle `G`, read at the
    hash points, for some co-signature key and some signature checks that obey Core's key
    rule. -/
def favillaTagsAccepts {Mn I : Type} {E C : ℕ} (lims : List ℕ) (L : Script.TagLayout)
    (G : FavPoint Mn I E C → Answer) (p : Fin E → Bytes) (w : Script.Stack) : Prop :=
  ∃ pub, tagsAcceptsKeys pub lims L (fun x => G (.inl x)) p w

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- A stack that the lock with tags accepts gives a pair that the KEY verifies. -/
theorem favilla_tags_hext (hE0 : 0 < E) (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (lims : List ℕ) (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h)
    (hh0 : 0 < L.h) (hn : L.h + L.c ≤ E)
    (G : FavPoint Mn I E C → Answer) (v : Vault E Bytes (I → Answer))
    (hv : v ∈ support ((favillaLockKey Lw cells ck mnemonic).keygen G)) (w : Script.Stack)
    (hw : favillaTagsAccepts lims L G ((favillaLockKey Lw cells ck mnemonic).pk v) w) :
    (favillaLockKey Lw cells ck mnemonic).verify G ((favillaLockKey Lw cells ck mnemonic).pk v)
      (tagsExt hE0 L w).1 (tagsExt hE0 L w).2 = true := by
  obtain ⟨pub, hw⟩ := hw
  show (true && decide (Chain.Valid segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G
    ((favillaLockKey Lw cells ck mnemonic).pk v) (tagsExt hE0 L w).1 (tagsExt hE0 L w).2)) =
      true
  rw [Bool.true_and, decide_eq_true_eq]
  exact tags_valid_keys hE0 hE _ G _ (walk_favilla G) pub lims L hL hh hh0 hn _
    (fun e => favilla_pk_length Lw cells ck mnemonic G hv e) w hw

/-- The Favilla KEY at rest against the lock with tags, joint form: the forger wins and the KEY
    returns the vault with probability at most `Q·(κ + 2^-255) + (Q + 1)·2^-152`.

    For `1 ≤ E ≤ 126` entries, free parts of at least `2^200` scalars, any cell order, any
    number `C + 1` of tries, any co-signature key items `ck`, words that take each value with
    probability at most `κ`, any layout `L` that is `Ok` with `h` positions and `c` groups,
    `h + c ≤ E`, any lengths `lims` of `T` (one per position), and every forger that receives
    the commitments, `s >> 204` of every scalar and the values of all the items other than the
    vault's scalar items, makes at most `Q` queries, and wins when the lock accepts its witness
    items for some co-signature key and some signature checks that obey Core's key rule. -/
theorem favilla_key_tags_lock_at_rest_joint (hE0 : 0 < E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ)
    (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h) (hh0 : 0 < L.h)
    (hn : L.h + L.c ≤ E)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I E C)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMade (favillaLockKey Lw cells ck mnemonic) keyLeak (favillaTagsAccepts lims L)
        adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ :=
  (lockAdvantageMade_le (favillaLockKey Lw cells ck mnemonic) keyLeak _ (tagsExt hE0 L)
    (favilla_tags_hext hE0 hE Lw cells ck mnemonic lims L hL hh hh0 hn) adv).trans
    (favilla_key_at_rest_joint_126 hE Lw hm cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q
      (Forger.within_map _ adv hQ))

/-- The Favilla KEY at 113 commitments (`L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest against the lock with tags `L422`, given that it returns the
    vault: `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-125)`. The lengths
    `lims` are any `8` (levels 80 and 88: `_80`, `_88`); the forger is that of
    `favilla_key_tags_lock_at_rest_joint`. -/
theorem favilla_key_tags_lock_at_rest_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) (hh : lims.length = 8)
    (adv : (Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I 113 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMade (favillaLockKey (2 ^ 247 - 1) cells ck mnemonic) keyLeak
        (favillaTagsAccepts lims Script.L422) adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) := by
  have hh' : lims.length = Script.L422.h := hh.trans Script.L422_h.symm
  refine (lockAdvantageGivenMade_le (favillaLockKey (2 ^ 247 - 1) cells ck mnemonic) keyLeak _
    (tagsExt (by norm_num) Script.L422) (favilla_tags_hext (by norm_num) (by norm_num) _ cells ck
      mnemonic lims Script.L422 Script.L422_ok hh' (by rw [Script.L422_h]; norm_num)
      (by rw [Script.L422_h, Script.L422_c]; norm_num)) adv).trans ?_
  exact (favilla_key_at_rest_113 cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q
    (Forger.within_map _ adv hQ))

/-- Level 80 of the lock with tags: lengths `tagsD8 56` (`56`, then `59` seven times). -/
theorem favilla_key_tags_lock_at_rest_80 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (adv : (Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I 113 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMade (favillaLockKey (2 ^ 247 - 1) cells ck mnemonic) keyLeak
        (favillaTagsAccepts (List.ofFn (tagsD8 56)) Script.L422) adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) :=
  favilla_key_tags_lock_at_rest_113 cells ck mnemonic κ hκ _ (List.length_ofFn) adv Q hQ

/-- Level 88 of the lock with tags: lengths `tagsD8 55` (`55`, then `59` seven times). -/
theorem favilla_key_tags_lock_at_rest_88 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (adv : (Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (Forger (FavPoint Mn I 113 65)))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMade (favillaLockKey (2 ^ 247 - 1) cells ck mnemonic) keyLeak
        (favillaTagsAccepts (List.ofFn (tagsD8 55)) Script.L422) adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) :=
  favilla_key_tags_lock_at_rest_113 cells ck mnemonic κ hκ _ (List.length_ofFn) adv Q hQ

/-! ## The seed and the root of 64 bytes -/

omit [Fintype Mn] [DecidableEq Mn] [DecidableEq I] in
/-- A stack that the lock with tags accepts gives a pair that the KEY with 64-byte values
    verifies. -/
theorem favilla64_tags_hext (hE0 : 0 < E) (hE : E ≤ 126) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (lims : List ℕ) (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h)
    (hh0 : 0 < L.h) (hn : L.h + L.c ≤ E)
    (G : FavPoint64 Mn I E C → Answer) (v : Vault E Bytes (I → Answer))
    (hv : v ∈ support ((favillaLockKey64 Lw cells ck mnemonic).keygen G)) (w : Script.Stack)
    (hw : favillaTagsAccepts lims L G ((favillaLockKey64 Lw cells ck mnemonic).pk v) w) :
    (favillaLockKey64 Lw cells ck mnemonic).verify G
      ((favillaLockKey64 Lw cells ck mnemonic).pk v) (tagsExt hE0 L w).1
      (tagsExt hE0 L w).2 = true := by
  obtain ⟨pub, hw⟩ := hw
  show (true && decide (Chain.Valid segwitLen (chainPt (enc segwitTag)) (dec segwitTag) G
    ((favillaLockKey64 Lw cells ck mnemonic).pk v) (tagsExt hE0 L w).1 (tagsExt hE0 L w).2)) =
      true
  rw [Bool.true_and, decide_eq_true_eq]
  exact tags_valid_keys hE0 hE _ G _ (walk_favilla G) pub lims L hL hh hh0 hn _
    (fun e => favilla64_pk_length Lw cells ck mnemonic G hv e) w hw

/-- The Favilla KEY with the seed and the root of 64 bytes at rest against the lock with tags,
    joint form, for `1 ≤ E ≤ 125`: at most `Q·(κ + 2^-511) + (Q + 1)·2^-152` for every forger
    of the code that makes at most `Q` queries (one query returns both halves of a 64-byte
    value). -/
theorem favilla_key64_tags_lock_at_rest_joint_125 (hE0 : 0 < E) (hE : E ≤ 125) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ)
    (L : Script.TagLayout) (hL : L.Ok) (hh : lims.length = L.h) (hh0 : 0 < L.h)
    (hn : L.h + L.c ≤ E)
    (adv : (Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (PairForger (CodePt64 Point Mn Answer (Item I E C))))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageMadePair (favillaLockKey64 Lw cells ck mnemonic) keyLeak
        (favillaTagsAccepts lims L) halves adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨h2, hR⟩ := PairForger.toTree_map whole halves whole_halves (tagsExt hE0 L) adv hQ
  rw [lockAdvantageMadePair_eq]
  exact (lockAdvantageMade_le (favillaLockKey64 Lw cells ck mnemonic) keyLeak _ (tagsExt hE0 L)
    (favilla64_tags_hext hE0 (hE.trans (by norm_num)) Lw cells ck mnemonic lims L hL hh hh0 hn)
    _).trans
    (favilla_key64_at_rest_joint_125 hE Lw hm cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q h2 hR)

/-- The Favilla KEY at 113 commitments, with the seed and the root of 64 bytes, at rest against
    the lock with tags `L422`, given that it returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-511) + (Q + 1)·2^-152)·(1 + 2^-125)`, for every forger of the
    code that makes at most `Q` queries. -/
theorem favilla_key64_tags_lock_at_rest_113 (cells : (I → Answer) → Fin 113 → Fin 113)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (lims : List ℕ) (hh : lims.length = 8)
    (adv : (Fin 113 → Bytes) × ((Fin 113 → Fin (2 ^ 52)) × (I → Answer)) →
      ProbComp (PairForger (CodePt64 Point Mn Answer (Item I 113 65))))
    (Q : ℕ) (hQ : ∀ p, ∀ f ∈ support (adv p), f.Within Q) :
    lockAdvantageGivenMadePair (favillaLockKey64 (2 ^ 247 - 1) cells ck mnemonic) keyLeak
        (favillaTagsAccepts lims Script.L422) halves adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 511)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 125)⁻¹) := by
  have hh' : lims.length = Script.L422.h := hh.trans Script.L422_h.symm
  obtain ⟨h2, hR⟩ := PairForger.toTree_map whole halves whole_halves
    (tagsExt (E := 113) (by norm_num) Script.L422) adv hQ
  rw [lockAdvantageGivenMadePair_eq]
  refine (lockAdvantageGivenMade_le (favillaLockKey64 (2 ^ 247 - 1) cells ck mnemonic) keyLeak _
    (tagsExt (by norm_num) Script.L422) (favilla64_tags_hext (by norm_num) (by norm_num) _ cells
      ck mnemonic lims Script.L422 Script.L422_ok hh' (by rw [Script.L422_h]; norm_num)
      (by rw [Script.L422_h, Script.L422_c]; norm_num)) _).trans ?_
  exact favilla_key64_at_rest_113 cells ck mnemonic κ hκ _ _ Nat.one_pos _ Q h2 hR

end key

end Introspection.PQSB
