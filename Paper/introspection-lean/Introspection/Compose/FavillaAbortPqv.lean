import Introspection.Compose.SegwitFlight

/-! The Favilla KEY's signer that stops, step 4: `pqv.c` read as numbers (`pqvStep`,
    `pqvExact_of_coarse`, `pqv_len_of_exact`) and the stop `keyStops`. Used by
    `FavillaAbort.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

/-! ## The stop of the Favilla KEY -/

/-- `c = e·s·k` of `pqv_spend` (`pqv.c` line 494) modulo the group order `n`, with the scalar
    `s`, the sign `e` (`-1` when `true`, line 385) and `k = (n + 1) / 2`. -/
def keyC (n s : ℕ) (e : Bool) : ZMod n :=
  (if e then -1 else 1) * (s : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n)

/-- The KEY stops at a position: `key_of` (lines 431-438) refuses `x = 0` for the key `A`
    (`x = c - z1`, line 495) or `B` (`x = -c - z0`, line 496), where `z1` and `z0` are the
    digests of the position reduced modulo `n` (lines 492-493). -/
def keyStops (n z0 z1 s : ℕ) (e : Bool) : Prop :=
  keyC n s e - (z1 : ZMod n) = 0 ∨ -keyC n s e - (z0 : ZMod n) = 0

/-- The KEY stops at the request whose witness is `g` at the challenge `w`: some position
    `i < h` stops with the scalar of the opening that `g` carries for it (`unopen`), the sign
    `sgn p w i` of the phone's request and the digests `dig w i` (`z1`) and `dig w (i + 1)`
    (`z0`) of the transaction (lines 451, 458). -/
noncomputable def favStops {P W : Type} (n h c : ℕ) (dig : W → ℕ → Fin (2 ^ 256))
    (sgn : P → W → ℕ → Bool) (p : P) (w : W) (g : Script.Stack) : Bool :=
  @decide (∃ i < h, keyStops n (dig w (i + 1)) (dig w i)
      (unopen (g.getD (Script.grp c i + 2) Script.empty)) (sgn p w i))
    (Classical.propDecidable _)

/-- A digest that takes each of the `2^256` values with probability at most `2^-256` takes
    each residue modulo `n ≥ 2^255` with probability at most `2·2^-256`. -/
theorem prEvent_digest_mod_le {W : Type} [SampleableType W] {n : ℕ} [NeZero n]
    (hn : 2 ^ 256 ≤ 2 * n) (d : W → Fin (2 ^ 256))
    (hd : ∀ z, Pr{let w ← $ᵗ W}[d w = z] ≤ (2 ^ 256)⁻¹) (v : ZMod n) :
    Pr{let w ← $ᵗ W}[((d w : ℕ) : ZMod n) = v] ≤ 2 * (2 ^ 256)⁻¹ := by
  have hone (a : ℕ) : Pr{let w ← $ᵗ W}[(d w : ℕ) = a] ≤ (2 ^ 256)⁻¹ := by
    by_cases ha : a < 2 ^ 256
    · exact le_of_eq_of_le (prEvent_congr _ _ _ fun w => by rw [Fin.ext_iff]) (hd ⟨a, ha⟩)
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun w h =>
        ha (h ▸ (d w).isLt)) zero_le
  calc
    _ ≤ Pr{let w ← $ᵗ W}[(d w : ℕ) = v.val ∨ (d w : ℕ) = v.val + n] := by
      refine prEvent_mono _ _ _ fun w h => ?_
      have hm : (d w : ℕ) % n = v.val := by rw [← ZMod.val_natCast, h]
      have h2 : (d w : ℕ) / n < 2 := Nat.div_lt_of_lt_mul (by have := (d w).isLt; omega)
      have hdm := Nat.div_add_mod (d w : ℕ) n
      rw [hm] at hdm
      generalize (d w : ℕ) / n = q at h2 hdm
      interval_cases q <;> omega
    _ ≤ _ := (prEvent_or_le _ _ _).trans (by rw [two_mul]; exact add_le_add (hone _) (hone _))

/-! ## The two other errors of the loop

The loop of `pqv_spend` (`pqv.c` lines 488-496) returns an error at three places: `exact_test`
(line 490), the length of `T` (line 492) and `key_of` (lines 495-496). The first two never
happen once the coarse test of the same position has passed (line 461), and `key_of` refuses
exactly `x = 0`, so `keyStops` is the whole stop (`pqv_loop_iff`). The functions below read the
32-byte arrays of `pqv.c` as big-endian numbers. The proofs use only `2^255 < n`,
`RX·RINV = 1` modulo `n` and the coarse value `s >> 204` of the scalar itself: nothing of the
cells of the vault (`lo`, `hi`, `width`, `spread`). -/

/-- `RX` (`pqv.c` line 13): `r = X(kG)`, 21 bytes. -/
def pqvRX : ℕ := 0x3b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63

/-- `RINV` (lines 15-17): the inverse of `RX` modulo `n`. -/
def pqvRINV : ℕ := 0x8eb3eaf183366f8dec875d3d1a86c367b75ca84a06febfc7bd1b542981399a44

/-- `a = 2^(8b - 9)` of `bounds` (lines 70-75), with `b = D - 28`. -/
def pqvA (D : ℕ) : ℕ := 2 ^ (8 * (D - 28) - 9)

/-- `L = 2^(8b - 1) - 1` of `bounds` (lines 70-75), with `b = D - 28`. -/
def pqvL (D : ℕ) : ℕ := 2 ^ (8 * (D - 28) - 1) - 1

/-- `d` of `pqv_spend` (lines 458-459): `2·(z0 - z1)` modulo `n`, `z0` and `z1` reduced. -/
def pqvD (n z0 z1 : ℕ) : ℕ := 2 * ((z0 % n + n - z1 % n) % n) % n

/-- `t = d + e·s` modulo `n` (`m_add`, `m_sub`, lines 32-35), `e = -1` when `true`. -/
def pqvT (n d s : ℕ) (e : Bool) : ℕ := if e then (d + n - s) % n else (d + s) % n

/-- `u = min(t, n - t)` of `exact_test` (lines 297-304), with `m_neg 0 = 0` (lines 36-39). -/
def pqvU (n d s : ℕ) (e : Bool) : ℕ := min (pqvT n d s e) ((n - pqvT n d s e) % n)

/-- `exact_test` (lines 297-304) holds: `a ≤ u ≤ L`. -/
def pqvExact (n d s D : ℕ) (e : Bool) : Prop := pqvA D ≤ pqvU n d s e ∧ pqvU n d s e ≤ pqvL D

/-- `slo = (s >> 204)·2^204` of `pqv_coarse_test` (lines 281-282), from the coarse value
    `s >> 204` of the scalar (`pqv_coarse`, lines 261-265; line 460). -/
def pqvSlo (s : ℕ) : ℕ := s / 2 ^ 204 * 2 ^ 204

/-- `tlo` of `pqv_coarse_test` (line 286): `d + slo`, or `d - shi` with
    `shi = slo + 2^204 - 1`, modulo `n`. -/
def pqvTlo (n d s : ℕ) (e : Bool) : ℕ :=
  if e then (d + n - (pqvSlo s + (2 ^ 204 - 1))) % n else (d + pqvSlo s) % n

/-- `pqv_coarse_test` (lines 278-294) answers `1`: `55 ≤ D ≤ 59`, `shi < n`, the values of `t`
    for the scalars from `slo` to `shi` run from `tlo` to `thi = tlo + 2^204 - 1` without
    passing `n`, and lie all in `[a, L]` or all in `[n - L, n - a]`. -/
def pqvCoarse (n d s D : ℕ) (e : Bool) : Prop :=
  55 ≤ D ∧ D ≤ 59 ∧ pqvSlo s + (2 ^ 204 - 1) < n ∧ pqvTlo n d s e + (2 ^ 204 - 1) < n ∧
    (pqvA D ≤ pqvTlo n d s e ∧ pqvTlo n d s e + (2 ^ 204 - 1) ≤ pqvL D ∨
      n - pqvL D ≤ pqvTlo n d s e ∧ pqvTlo n d s e + (2 ^ 204 - 1) ≤ n - pqvA D)

/-- Bytes of `der_int` (lines 94-99) for the number `v`: its minimal big-endian bytes, with a
    zero byte in front when the first has its top bit set. -/
def derIntLen (v : ℕ) : ℕ :=
  Nat.log 256 v + 1 + if 128 ≤ v / 256 ^ Nat.log 256 v then 1 else 0

/-- Bytes of `der_sig` (lines 100-107) for the pair `(r, u)`, with the type byte. -/
def derSigLen (r u : ℕ) : ℕ := 7 + derIntLen r + derIntLen u

/-- One position of the loop goes through: `exact_test` holds (line 490), `T` has `D` bytes
    (line 492), and `key_of` accepts `x = c - z1` (line 495) and `x = -c - z0` (line 496).
    `key_of` refuses `x = 0` (line 433), and libsecp256k1 refuses `x·RINV` (lines 434-435)
    when it is zero (`x` and `RINV` lie below `n`). -/
def pqvStep (n z0 z1 s D : ℕ) (e : Bool) : Prop :=
  pqvExact n (pqvD n z0 z1) s D e ∧ derSigLen pqvRX (pqvU n (pqvD n z0 z1) s e) = D ∧
    (keyC n s e - (z1 : ZMod n) ≠ 0 ∧ (keyC n s e - (z1 : ZMod n)) * (pqvRINV : ZMod n) ≠ 0) ∧
    (-keyC n s e - (z0 : ZMod n) ≠ 0 ∧ (-keyC n s e - (z0 : ZMod n)) * (pqvRINV : ZMod n) ≠ 0)

/-- A number with `2^(8j + 7) ≤ v < 2^(8j + 15)` takes `j + 2` bytes in DER: `T = (r, u)` has
    exactly `D` bytes when `a ≤ u ≤ L` (line 70). -/
theorem derIntLen_eq {j v : ℕ} (h1 : 2 ^ (8 * j + 7) ≤ v) (h2 : v < 2 ^ (8 * j + 15)) :
    derIntLen v = j + 2 := by
  have q0 : (256 : ℕ) ^ j = 2 ^ (8 * j) := by rw [pow_mul]; norm_num
  have q1 : (256 : ℕ) ^ (j + 1) = 2 ^ (8 * j) * 256 := by rw [pow_succ, q0]
  have q2 : (256 : ℕ) ^ (j + 1 + 1) = 2 ^ (8 * j) * 65536 := by
    rw [pow_succ, q1]; ring
  have e7 : (2 : ℕ) ^ (8 * j + 7) = 2 ^ (8 * j) * 128 := by rw [pow_add]; norm_num
  have e15 : (2 : ℕ) ^ (8 * j + 15) = 2 ^ (8 * j) * 32768 := by rw [pow_add]; norm_num
  rw [e7] at h1
  rw [e15] at h2
  have hX : 0 < 2 ^ (8 * j) := by positivity
  have hv : v ≠ 0 := by omega
  unfold derIntLen
  by_cases hs : v < 2 ^ (8 * j) * 256
  · have hl : Nat.log 256 v = j := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hv⟩), q0, q1]
      omega
    have ht : 128 ≤ v / 256 ^ j := by
      rw [Nat.le_div_iff_mul_le (by positivity), q0]
      omega
    rw [hl, ite_eq_left ht]
  · have hl : Nat.log 256 v = j + 1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hv⟩), q1, q2]
      omega
    have ht : ¬ 128 ≤ v / 256 ^ (j + 1) := by
      rw [not_le, Nat.div_lt_iff_lt_mul (by positivity), q1]
      omega
    rw [hl, ite_eq_right ht]

/-- `RX` takes 21 bytes in DER. -/
theorem derIntLen_rx : derIntLen pqvRX = 21 :=
  derIntLen_eq (j := 19) (by norm_num [pqvRX]) (by norm_num [pqvRX])

/-- Between `slo` and `shi`, `t` runs from `tlo` up without passing `n`: `t = tlo + δ` with
    `δ ≤ 2^204 - 1`. -/
theorem pqvT_eq {n d s : ℕ} (e : Bool) (hshi : pqvSlo s + (2 ^ 204 - 1) < n)
    (hthi : pqvTlo n d s e + (2 ^ 204 - 1) < n) :
    ∃ δ ≤ 2 ^ 204 - 1, pqvT n d s e = pqvTlo n d s e + δ := by
  have hsm := Nat.div_add_mod s (2 ^ 204)
  have hr : s % 2 ^ 204 < 2 ^ 204 := Nat.mod_lt _ (by positivity)
  have hslo : pqvSlo s = 2 ^ 204 * (s / 2 ^ 204) := Nat.mul_comm _ _
  cases e
  · refine ⟨s % 2 ^ 204, by omega, ?_⟩
    simp only [pqvT, pqvTlo, Bool.false_eq_true, ↓reduceIte] at hthi ⊢
    rw [← Nat.mod_eq_of_lt (show (d + pqvSlo s) % n + s % 2 ^ 204 < n by omega),
      Nat.mod_add_mod]
    congr 1
    omega
  · refine ⟨2 ^ 204 - 1 - s % 2 ^ 204, by omega, ?_⟩
    simp only [pqvT, pqvTlo, ↓reduceIte] at hthi ⊢
    rw [← Nat.mod_eq_of_lt (show (d + n - (pqvSlo s + (2 ^ 204 - 1))) % n
      + (2 ^ 204 - 1 - s % 2 ^ 204) < n by omega), Nat.mod_add_mod]
    congr 1
    omega

/-- **Line 490 never returns.** `exact_test` holds once the coarse test has passed: `t` lies in
    the window that the coarse test found, `[a, L]` or `[n - L, n - a]`, and `2L < n`. -/
theorem pqvExact_of_coarse {n d s D : ℕ} {e : Bool} (hn : 2 ^ 255 < n)
    (hco : pqvCoarse n d s D e) : pqvExact n d s D e := by
  obtain ⟨hD1, hD2, hshi, hthi, hw⟩ := hco
  have hL : 2 * pqvL D < n := by
    have hp : 2 ^ (8 * (D - 28) - 1) ≤ 2 ^ 247 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : 0 < 2 ^ (8 * (D - 28) - 1) := by positivity
    have h255 : (2 : ℕ) ^ 255 = 2 ^ 247 * 256 := by norm_num
    unfold pqvL
    omega
  have hA : 0 < pqvA D := by unfold pqvA; positivity
  obtain ⟨δ, hδ, ht⟩ := pqvT_eq e hshi hthi
  have ht0 : 0 < pqvT n d s e := by rcases hw with h | h <;> omega
  have hm : (n - pqvT n d s e) % n = n - pqvT n d s e := Nat.mod_eq_of_lt (by omega)
  unfold pqvExact pqvU
  rw [hm]
  rcases hw with h | h <;> omega

/-- **Line 492 never returns.** When `exact_test` holds, `T` has `D` bytes:
    `7 + 21 + (D - 28)`. -/
theorem pqv_len_of_exact {n d s D : ℕ} {e : Bool} (hD1 : 55 ≤ D) (hD2 : D ≤ 59)
    (hx : pqvExact n d s D e) : derSigLen pqvRX (pqvU n d s e) = D := by
  obtain ⟨h1, h2⟩ := hx
  unfold pqvA at h1
  unfold pqvL at h2
  rw [show 8 * (D - 28) - 9 = 8 * (D - 30) + 7 by omega] at h1
  rw [show 8 * (D - 28) - 1 = 8 * (D - 30) + 15 by omega] at h2
  have h0 : 0 < 2 ^ (8 * (D - 30) + 15) := by positivity
  unfold derSigLen
  rw [derIntLen_rx, derIntLen_eq h1 (by omega)]
  omega

/-- `RX·RINV = 1` modulo `n` (lines 13-17). -/
theorem pqv_rx_rinv : (pqvRX : ZMod curveOrder) * (pqvRINV : ZMod curveOrder) = 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  norm_num [pqvRX, pqvRINV, curveOrder]

/-- `key_of` refuses exactly `x = 0`: `x·RINV` is not zero when `x` is not. -/
theorem pqv_mul_rinv_ne_zero {x : ZMod curveOrder} (hx : x ≠ 0) :
    x * (pqvRINV : ZMod curveOrder) ≠ 0 := by
  intro h
  apply hx
  calc x = x * (pqvRINV : ZMod curveOrder) * pqvRX := by
        rw [mul_assoc, mul_comm (pqvRINV : ZMod curveOrder), pqv_rx_rinv, mul_one]
    _ = 0 := by rw [h, zero_mul]

/-- One position goes through exactly when it does not stop, once its coarse test has
    passed. -/
theorem pqvStep_iff {z0 z1 s D : ℕ} {e : Bool}
    (hco : pqvCoarse curveOrder (pqvD curveOrder z0 z1) s D e) :
    pqvStep curveOrder z0 z1 s D e ↔ ¬ keyStops curveOrder z0 z1 s e := by
  have hx := pqvExact_of_coarse (by norm_num [curveOrder]) hco
  have hl := pqv_len_of_exact hco.1 hco.2.1 hx
  unfold pqvStep keyStops
  constructor
  · rintro ⟨-, -, ⟨h1, -⟩, ⟨h2, -⟩⟩ (h | h)
    exacts [h1 h, h2 h]
  · intro h
    obtain ⟨h1, h2⟩ := not_or.mp h
    exact ⟨hx, hl, ⟨h1, pqv_mul_rinv_ne_zero h1⟩, ⟨h2, pqv_mul_rinv_ne_zero h2⟩⟩

end Introspection.PQSB
