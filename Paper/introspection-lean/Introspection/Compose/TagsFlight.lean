import Introspection.Compose.PoolEcdsa
import Introspection.Compose.TagsBridge
import Introspection.Compose.TagsNum

/-! The lock with tags in flight (`Script.tagsLock`, `qsb2/p2wsh_tags.py`, the lock a new SegWit
    vault gets), `α` and `Γ` discharged.

    The game (`Construction.flightAdvantage`, as `segwit_lock_in_flight_ecdsa`): the forger
    receives the commitments, makes at most `Qc` challenge and `Qh` hash queries, may ask once
    for a spend of a message of its choice, and wins with another message, a nonce and witness
    items that the lock with tags accepts, with some co-signature, under Core's ECDSA checks at
    that transaction's digests (`lockFlight`, `segwitChecks` from `Script.tagsGatePc`). The
    signer is that of Proposition 3, case 1: the orders of gate entries whose tags (`aim`) the
    rule accepts and whose disclosure leaves at most `μ` pairs of an order and an aim
    (`tagPairCount`, the code's cap), the witness `tagsPool`'s `fill`.

    * `tags_lock_in_flight_ecdsa`: for `4 ≤ E ≤ 126` commitments and any layout with `L.Ok`,
      at most `(2^(h+1) + 1) (Qh + 1) 2^-152 + (Qc T + T (T - 1)/2) / |R| + (Qc + 1) α`,
      `α = segwitAlpha μ D`, for the builder run at most `N + 1` times.
    * `tags_lock_in_flight_real_ecdsa`: the same for the real builder (no cap on its runs).

    `pool_lock_in_flight_ecdsa` at `tagsPool`: `Impl` from the selection argument
    (`Script.tags_impl`, `tags_impl_pool`), the count of orders below that of pairs
    (`tags_orderCount_le`), and the reading of the signer's witness (`tags_reads`,
    `tags_pads`).

    The signer's tags are any function `aim` of the order that the rule accepts
    (`TagsAimOk`): `p2wsh_tags.solve_tags` (the first fit) is one; it is not formalized. The
    level theorems are in `TagsLevels.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-- Construction 2 on the lock with tags: `poolConA` at `tagsPool`, the signer's cap on
    `tagPairCount`. -/
noncomputable abbrev tagsConA {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ)
    (L : Script.TagLayout) (hL : L.Ok) (h c : ℕ) (hLh : L.h = h) (hLc : L.c = c)
    (ht : 0 < h + c) (hE3 : E + 5 * h + c < 256 ^ 3) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin E) → Option (List (Fin E)))
    (haim : TagsAimOk L h aim) :=
  poolConA C key hE Lw aux N h c ht μ D gate (tagsPool hE L h c pub (List.ofFn D) aim)
    (tagPairCount L h c) (tags_reads hE L hL h c hLh hLc hE3 pub (List.ofFn D) aim haim)

/-- `tagsConA` against the real builder. -/
noncomputable abbrev tagsConRealA {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) {E : ℕ} (hE : 0 < E) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (aux : ProbComp (Equiv.Perm (Fin E)))
    (L : Script.TagLayout) (hL : L.Ok) (h c : ℕ) (hLh : L.h = h) (hLc : L.c = c)
    (ht : 0 < h + c) (hE3 : E + 5 * h + c < 256 ^ 3) (μ : ℕ) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin E) → Option (List (Fin E)))
    (haim : TagsAimOk L h aim) :=
  poolConRealA C key hE Lw aux h c ht μ D gate (tagsPool hE L h c pub (List.ofFn D) aim)
    (tagPairCount L h c) (tags_reads hE L hL h c hLh hLc hE3 pub (List.ofFn D) aim haim)

/-- **The lock with tags in flight, `α` and `Γ` discharged.** -/
theorem tags_lock_in_flight_ecdsa {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {E N h c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (hN : 1 ≤ N) (L : Script.TagLayout) (hL : L.Ok)
    (hLh : L.h = h) (hLc : L.c = c) (hh : 0 < h) (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin E) → Option (List (Fin E)))
    (haim : TagsAimOk L h aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R (Digests h) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConA C key (by omega) Lw aux N L hL h c hLh hLc (by omega)
        (lt_of_le_of_lt (show E + 5 * h + c ≤ 900 by omega) (by norm_num)) μ D gate pub aim
        haim).flightAdvantage T
        (lockFlight (segwitChecks C key h (Script.tagsGatePc E L))
          fun p => Script.tagsLock p pub (List.ofFn D) L) adv ≤
      (2 ^ (h + 1) + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D :=
  pool_lock_in_flight_ecdsa C hr hc key hE4 hE Lw hm aux hN (by omega) hhc μ D hD gate
    (tagsPool (by omega) L h c pub (List.ofFn D) aim)
    (tags_impl_pool (by omega) L hL h c hLh hLc hh hhc
      (lt_of_le_of_lt (show E + 5 * h + c + 2 ≤ 900 by omega) (by norm_num)) pub (List.ofFn D)
      List.length_ofFn aim)
    (tags_aimOk (by omega) L h c hLc pub (List.ofFn D) aim haim)
    (tags_reads (by omega) L hL h c hLh hLc
      (lt_of_le_of_lt (show E + 5 * h + c ≤ 900 by omega) (by norm_num)) pub (List.ofFn D) aim
      haim)
    (tags_pads (by omega) L hL h c hLh pub (List.ofFn D) aim) (tagPairCount L h c)
    (fun G Tg => tags_orderCount_le (by omega) L h c hLc pub (List.ofFn D) aim G Tg)
    T Qc Qh adv hadv

/-- **The lock with tags in flight with the real builder, `α` and `Γ` discharged.** -/
theorem tags_lock_in_flight_real_ecdsa {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] {Pt : Type}
    [AddCommGroup Pt] [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS)
    (key : Bytes → Option Pt) {E h c : ℕ} (hE4 : 4 ≤ E) (hE : E ≤ 126) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (aux : ProbComp (Equiv.Perm (Fin E))) (L : Script.TagLayout) (hL : L.Ok)
    (hLh : L.h = h) (hLc : L.c = c) (hh : 0 < h) (hhc : h + c ≤ E) (μ : ℕ) (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (aim : List (Fin E) → Option (List (Fin E)))
    (haim : TagsAimOk L h aim) (T Qc Qh : ℕ)
    (adv : Script.Adversary Point Answer (Fin E → Bytes) M R (Digests h) Script.Stack)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (tagsConRealA C key (by omega) Lw aux L hL h c hLh hLc (by omega)
        (lt_of_le_of_lt (show E + 5 * h + c ≤ 900 by omega) (by norm_num)) μ D gate pub aim
        haim).flightAdvantageReal
        (Unbounded.rerunFuel (segwitChainT Lw aux (h + c) (by omega))
          fun p => decide (Function.Injective p))
        T (lockFlight (segwitChecks C key h (Script.tagsGatePc E L))
          fun p => Script.tagsLock p pub (List.ofFn D) L) adv ≤
      (2 ^ (h + 1) + 1) * (((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * segwitAlpha μ D :=
  pool_lock_in_flight_real_ecdsa C hr hc key hE4 hE Lw hm aux (by omega) hhc μ D hD gate
    (tagsPool (by omega) L h c pub (List.ofFn D) aim)
    (tags_impl_pool (by omega) L hL h c hLh hLc hh hhc
      (lt_of_le_of_lt (show E + 5 * h + c + 2 ≤ 900 by omega) (by norm_num)) pub (List.ofFn D)
      List.length_ofFn aim)
    (tags_aimOk (by omega) L h c hLc pub (List.ofFn D) aim haim)
    (tags_reads (by omega) L hL h c hLh hLc
      (lt_of_le_of_lt (show E + 5 * h + c ≤ 900 by omega) (by norm_num)) pub (List.ofFn D) aim
      haim)
    (tags_pads (by omega) L hL h c hLh pub (List.ofFn D) aim) (tagPairCount L h c)
    (fun G Tg => tags_orderCount_le (by omega) L h c hLc pub (List.ofFn D) aim G Tg)
    T Qc Qh adv hadv

end Introspection.PQSB
