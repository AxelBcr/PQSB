import Introspection.Compose.FavillaAbortGame
import Introspection.Compose.FavillaAbortPqv

/-! The Favilla KEY's signer that stops (`pqv.c`, `pqv_spend`): when a gate key would be the
    point at infinity, `key_of` refuses it (line 433) and the KEY returns an error (lines
    495-496) before it writes its record (line 505), so it releases nothing.

    Generic part (`Script`).
    * `AbortMove`, `AbortTree`: adversaries whose signing request is answered by `none` when the
      signer stopped, and by `some r` with the reply `r` of `Construction.sign` otherwise: the
      stop is visible.
    * `Construction.signAbort`: the signer of `Construction.sign` that stops at the released
      round when `ab` holds at its challenge and payload; `flightWinsAbort`,
      `flightAdvantageJointAbort`: the game of `flightAdvantageJoint` with this signer, a stop
      counted as a forgery.
    * `flightAdvantageJointAbort_le`: a win or a stop has probability at most that of a win of
      the same adversary without the stop (`AbortTree.toTree`, the reply `r` read as `some r`)
      plus `T·(β + Qc/|R|)`, where `β` bounds the probability that the search succeeds at a
      uniform challenge with a payload at which the signer stops. The two games are identical
      until the signer stops (`flightWinsAbort_cover`). The stop has probability at most `β` at
      each round whose label the adversary did not query (the table is exchanged at that label
      with a fresh challenge, `exchange`, as in Step 1 of Theorem 2), and the label of round
      `j` was queried with probability at most `Qc/|R|` (`aborted_le`).

    The KEY (`PQSB`).
    * `keyStops`, `favStops`, `favillaStop`: the KEY stops at a position `i < h` when
      `c - z1 = 0` or `-c - z0 = 0` modulo the group order, with `c = e·s·(n + 1)/2`, `s` the
      scalar of the position's opening, `e` the sign of the phone's request (`sgn`, any
      function of the public key and the challenge, like the order `ord`), `z1 = z_i` and
      `z0 = z_(i+1)` the digests of the transaction (`dig`).
    * `pqv_loop_iff`, `favStops_eq_false_iff`: `keyStops` is the whole stop of the loop. Its
      other two errors, `exact_test` (line 490) and the length of `T` (line 492), never happen
      once the coarse test of the position has passed (`pqvExact_of_coarse`,
      `pqv_len_of_exact`), and `key_of` refuses exactly `x = 0` (`pqv_mul_rinv_ne_zero`).
    * `favillaStop_le`: with each digest uniform on 256 bits (`hdig`, the paper's random-oracle
      model of the BIP 143 digests), a round stops with probability at most
      `(h + 1)·2E·2·2^-256`: a stop puts one of the `h + 1` digests at one of the `2E` values
      `±s·k` of the vault's scalars. The selection depends on the digests, so the bound takes
      every scalar, not only the selected ones.
    * `favilla_key_lock_in_flight_stop`, `favilla_key_lock_in_flight_stop_num`: the KEY as built
      (`favilla_key_lock_in_flight_keys`) with this signer; at `T ≤ 2^64` the stop adds less
      than `2^-177 + 2·Qc·T/|R|`.

    A stop counts as a loss, so what the phone does after a stop, such as a second request (the
    KEY writes no record), does not affect the bound.

    The steps are in `FavillaAbortStrategy.lean`, `FavillaAbortLabel.lean`,
    `FavillaAbortGame.lean`, `FavillaAbortPqv.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

/-- **`keyStops` is the whole stop.** When every position of the request has passed the
    coarse test (line 461; otherwise the KEY answers `PQV_E_UNDECIDED` and opens nothing), the
    loop of lines 488-496 goes through every position exactly when no position stops. -/
theorem pqv_loop_iff (h : ℕ) (z s D : ℕ → ℕ) (e : ℕ → Bool)
    (hco : ∀ i < h, pqvCoarse curveOrder (pqvD curveOrder (z (i + 1)) (z i)) (s i) (D i) (e i)) :
    (∀ i < h, pqvStep curveOrder (z (i + 1)) (z i) (s i) (D i) (e i)) ↔
      ¬ ∃ i < h, keyStops curveOrder (z (i + 1)) (z i) (s i) (e i) := by
  simp only [not_exists, not_and]
  exact forall₂_congr fun i hi => pqvStep_iff (hco i hi)

/-- `favStops` is the whole stop of the KEY's loop at the request whose witness is `g`, with
    the lengths `D` of the layout, once the coarse test has passed at every position. -/
theorem favStops_eq_false_iff {P W : Type} (h c : ℕ) (dig : W → ℕ → Fin (2 ^ 256))
    (sgn : P → W → ℕ → Bool) (p : P) (w : W) (g : Script.Stack) (D : ℕ → ℕ)
    (hco : ∀ i < h, pqvCoarse curveOrder (pqvD curveOrder (dig w (i + 1)) (dig w i))
      (unopen (g.getD (Script.grp c i + 2) Script.empty)) (D i) (sgn p w i)) :
    favStops curveOrder h c dig sgn p w g = false ↔
      ∀ i < h, pqvStep curveOrder (dig w (i + 1)) (dig w i)
        (unopen (g.getD (Script.grp c i + 2) Script.empty)) (D i) (sgn p w i) := by
  rw [pqv_loop_iff h (fun i => dig w i) _ D (sgn p w) hco]
  simp only [favStops, decide_eq_false_iff_not]

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The stop of the KEY's spend `favillaConPool`, at the public key of the vault. -/
noncomputable abbrev favillaStop {W : Type} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (h c : ℕ) (ht : 0 < h + c) (dig : W → ℕ → Fin (2 ^ 256))
    (sgn : FavPub I E → W → ℕ → Bool) (v : Vault E Bytes (I → Answer)) (w : W)
    (g : Script.Stack) : Bool :=
  favStops curveOrder h c dig sgn ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) w g

/-- The KEY stops at a uniform challenge with probability at most `(h + 1)·2E·2·2^-256`: a
    stop puts one of the `h + 1` digests, modulo `n`, at one of the `2E` values `±s·k` of
    the vault's scalars `s`, since the opening of each position is that of a scalar. -/
theorem favillaStop_le {W : Type} [SampleableType W] (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (h c : ℕ) (hc : c ≤ h) (ht : 0 < h + c) (chk : Checks W)
    (lims : List ℕ) (ord : FavPub I E → W → Option (Fin h → Fin E))
    (gate : FavPub I E → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (dig : W → ℕ → Fin (2 ^ 256))
    (hdig : ∀ j ≤ h, ∀ z, Pr{let w ← $ᵗ W}[dig w j = z] ≤ (2 ^ 256)⁻¹)
    (sgn : FavPub I E → W → ℕ → Bool) (G : FavPoint Mn I E C → Answer)
    (v : Vault E Bytes (I → Answer)) :
    Pr{let w ← $ᵗ W}[(favillaConPool hE0 hE Lw cells ck mnemonic h c hc ht chk lims ord
      gate).abortsAt (favillaStop Lw cells ck mnemonic h c ht dig sgn) G v w] ≤
      ((h + 1 : ℕ) : ℝ≥0∞) * ((2 * E : ℕ) * (2 * (2 ^ 256)⁻¹)) := by
  classical
  have : NeZero curveOrder := ⟨by norm_num [curveOrder]⟩
  -- the values `±s·k` of the vault's scalars
  let B : Finset (ZMod curveOrder) := Finset.univ.image fun x : Bool × Fin E =>
    keyC curveOrder (unopen (v.key.1 x.2)) x.1
  have hB : B.card ≤ 2 * E := Finset.card_image_le.trans (by simp)
  calc
    _ ≤ Pr{let w ← $ᵗ W}[∃ j ∈ Finset.range (h + 1), ∃ z ∈ B,
          ((dig w j : ℕ) : ZMod curveOrder) = z] := by
      refine prEvent_mono _ _ _ fun w hw => ?_
      obtain ⟨g, hg, hab⟩ := hw
      obtain ⟨nsel, hsel, rfl⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨o, -, hn⟩ := Option.bind_eq_some_iff.mp hsel
      obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp hn
      simp only [favillaStop, favStops, decide_eq_true_eq] at hab
      obtain ⟨i, hi, hst⟩ := hab
      -- the opening of position `i` is the secret of its entry
      have hop : (segwitFill hE0 h c gate ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) w
          (segwitSel hE0 h c (List.ofFn o) r.1)
          fun j => (favillaBase Lw cells ck mnemonic (h + c) ht).sign G v j
            (segwitSel hE0 h c (List.ofFn o) r.1 j)).getD (Script.grp c i + 2) Script.empty =
          v.key.1 ((List.ofFn o).getD i ⟨0, hE0⟩) := by
        rw [segwitFill, segwitItems_getD _ _ _ hi (by split <;> omega)]
        simp only [segwitOps, show i < h + c by omega, ↓reduceDIte, segwitSel, hi, ↓reduceIte]
        rfl
      rw [hop] at hst
      generalize sgn ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) w i = e at hst
      rcases hst with hA | hB'
      · exact ⟨i, Finset.mem_range.mpr (by omega), _,
          Finset.mem_image.mpr ⟨(e, (List.ofFn o).getD i ⟨0, hE0⟩), Finset.mem_univ _,
            rfl⟩, (sub_eq_zero.mp hA).symm⟩
      · refine ⟨i + 1, Finset.mem_range.mpr (by omega), _,
          Finset.mem_image.mpr ⟨(!e, (List.ofFn o).getD i ⟨0, hE0⟩),
            Finset.mem_univ _, rfl⟩, ?_⟩
        rw [← sub_eq_zero.mp hB']
        cases e <;> simp [keyC]
    _ ≤ ((h + 1 : ℕ) : ℝ≥0∞) * ((2 * E : ℕ) * (2 * (2 ^ 256)⁻¹)) := by
      have h1 := prEvent_exists_finset_le_card_mul (Finset.range (h + 1)) ($ᵗ W)
        (fun j w => ∃ z ∈ B, ((dig w j : ℕ) : ZMod curveOrder) = z)
        (ε := (2 * E : ℕ) * (2 * (2 ^ 256)⁻¹)) fun j hj => by
          refine (prEvent_exists_finset_le_card_mul B ($ᵗ W)
            (fun z w => ((dig w j : ℕ) : ZMod curveOrder) = z) fun z _ =>
              prEvent_digest_mod_le (by norm_num [curveOrder]) (fun w => dig w j)
                (hdig j (by simpa [Nat.lt_succ_iff] using hj)) z).trans ?_
          gcongr
      simpa using h1

/-- **The Favilla KEY as built in flight, with its stop**, given that it returns the vault:
    `favilla_key_lock_in_flight_keys` for the signer that stops when a gate key would be the
    point at infinity (`favillaStop`, `pqv.c` lines 433, 495-496; the whole stop of its loop,
    `favStops_eq_false_iff`), the stop visible to the adversary and counted as a loss, for the
    phone's signs `sgn` and the digests `dig` of each transaction uniform on 256 bits (`hdig`,
    the paper's random-oracle model of the BIP 143 digests). The stop adds
    `T·((h + 1)·2·79·2·2^-256 + Qc/|R|)·(1 + 2^-81)`. -/
theorem favilla_key_lock_in_flight_stop {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R]
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (chk : Checks W)
    (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (lims : List ℕ) (hlims : lims.length = h)
    (ord : FavPub I 79 → W → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → W → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → W → ℕ → Bool)
    (dig : W → ℕ → Fin (2 ^ 256))
    (hdig : ∀ j ≤ h, ∀ z, Pr{let w ← $ᵗ W}[dig w j = z] ≤ (2 ^ 256)⁻¹) (α : ℝ≥0∞)
    (hα : (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc
      ht chk lims ord gate).ForgerBound α)
    (T Qc Qh : ℕ)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R W
      Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht chk
          lims ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht dig sgn) Vault.made T
          (favillaFlight chk lims c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
        T * (((h + 1 : ℕ) : ℝ≥0∞) * ((2 * 79 : ℕ) * (2 * (2 ^ 256)⁻¹)) +
          (Qc : ℝ≥0∞) / Fintype.card R) * (1 + (2 ^ 81)⁻¹) := by
  have hmade := favilla_key_made_key cells ck mnemonic (t := h + c) (fun _ _ _ => true)
    (fun _ => true) ht
  have hj := (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c
    hc ht chk lims ord gate).flightAdvantageJointAbort_le
    (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht dig sgn) Vault.made T
    (favillaFlight chk lims c) adv _
    (fun G v => favillaStop_le (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c
      hc ht chk lims ord gate dig hdig sgn G v) Qc fun p a ha => (hadv p a ha).1
  have hk := favilla_key_lock_in_flight_keys cells ck mnemonic κ hκ h c hh hc hn ht chk henv
    lims hlims ord gate α hα T Qc Qh (fun p => Script.AbortTree.toTree <$> adv p)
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
  exact (ENNReal.inv_le_inv.mpr hmade).trans inv_one_sub_key

/-- The term of the stop for the KEY as built (`h ≤ 79` positions) and at most `2^64` rounds:
    below `2^-177`, plus `2·Qc·T/|R|`. -/
theorem favilla_stop_num {R : Type} [Fintype R] (h T Qc : ℕ) (hh : h ≤ 79) (hT : T ≤ 2 ^ 64) :
    (T : ℝ≥0∞) * (((h + 1 : ℕ) : ℝ≥0∞) * ((2 * 79 : ℕ) * (2 * (2 ^ 256)⁻¹)) +
        (Qc : ℝ≥0∞) / Fintype.card R) * (1 + (2 ^ 81)⁻¹) ≤
      (2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R := by
  rw [mul_add (T : ℝ≥0∞), add_mul]
  gcongr
  · calc
      _ ≤ ((2 ^ 64 : ℕ) : ℝ≥0∞) * (((79 + 1 : ℕ) : ℝ≥0∞) * ((2 * 79 : ℕ) * (2 * (2 ^ 256)⁻¹))) *
          (1 + (2 ^ 81)⁻¹) := by
        gcongr
      _ ≤ _ := by toReal_le
  · calc
      _ ≤ (T : ℝ≥0∞) * ((Qc : ℝ≥0∞) / Fintype.card R) * 2 := by
        gcongr
        calc 1 + (2 ^ 81 : ℝ≥0∞)⁻¹ ≤ 1 + 1 := by
              gcongr
              exact ENNReal.inv_le_one.mpr (one_le_pow₀ one_le_two)
          _ = 2 := one_add_one_eq_two
      _ = _ := by
        rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- `favilla_key_lock_in_flight_stop` at most `2^64` rounds: the stop adds less than
    `2^-177 + 2·Qc·T/|R|`. -/
theorem favilla_key_lock_in_flight_stop_num {W M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R]
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (chk : Checks W)
    (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (lims : List ℕ) (hlims : lims.length = h)
    (ord : FavPub I 79 → W → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → W → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → W → ℕ → Bool)
    (dig : W → ℕ → Fin (2 ^ 256))
    (hdig : ∀ j ≤ h, ∀ z, Pr{let w ← $ᵗ W}[dig w j = z] ≤ (2 ^ 256)⁻¹) (α : ℝ≥0∞)
    (hα : (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc
      ht chk lims ord gate).ForgerBound α)
    (T Qc Qh : ℕ) (hT : T ≤ 2 ^ 64)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R W
      Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht chk
          lims ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht dig sgn) Vault.made T
          (favillaFlight chk lims c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
        ((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R) :=
  (favilla_key_lock_in_flight_stop cells ck mnemonic κ hκ h c hh hc hn ht chk henv lims hlims
    ord gate sgn dig hdig α hα T Qc Qh adv hadv).trans
    (add_le_add le_rfl (favilla_stop_num h T Qc (by omega) hT))

end key
end Introspection.PQSB
