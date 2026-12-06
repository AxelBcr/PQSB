import Introspection.PQSB.Bytes
import Mathlib.Data.Nat.Digits.Lemmas

/-! DER signatures in the PQSB instance (`qsb2/ecc.py`, `qsb2/script.py`).

    * `der r s` is `ecc.der(r, s)`: the signature `(r, s)` in DER with the hash
      type byte `SIGHASH_ALL`, which the builders use. With the fixed `r` of
      `predicate.py` (`rFix`, 21 bytes) an opening `Σ = (r, s)` has at least 29
      bytes (`length_opening`), and `der r` is injective (`der_injective`), so
      the openings of the scalars below `2^256` are pairwise distinct
      (`opening_injOn`).
    * `isStrictDer` is `script.is_strict_der`, BIP 66's
      `IsValidSignatureEncoding`. `Dset` is the 20-byte strings that pass it:
      the commitments that the PQSB-legacy builder refuses. Such a string starts
      with `0x30 0x11 0x02`, so `|Dset| ≤ 256^17` (`card_Dset_le`) and
      `|Dset|·2^96/2^256 ≤ 2^-24` (`card_Dset_mul_le`). -/
namespace Introspection.PQSB
open scoped ENNReal

/-! ## DER encoding -/

/-- `v.to_bytes(max(1, ⌈bitlen(v)/8⌉), 'big')`: the big-endian bytes of `v`, at least one. -/
def toBytesBE (v : ℕ) : List Byte :=
  if v = 0 then [0] else ((Nat.digits 256 v).map (Fin.ofNat 256)).reverse

/-- `ecc.der_int`: the bytes of a number in a signature, with a zero byte in front
    when the first byte has its top bit set. -/
def derInt (v : ℕ) : List Byte :=
  if 128 ≤ ((toBytesBE v).headD 0).val then 0 :: toBytesBE v else toBytesBE v

/-- `ecc.der(r, s)`: the signature `(r, s)` in DER, with the hash type `SIGHASH_ALL`. -/
def der (r s : ℕ) : List Byte :=
  let a := derInt r
  let b := derInt s
  let body := [2, Fin.ofNat 256 a.length] ++ a ++ [2, Fin.ofNat 256 b.length] ++ b
  [0x30, Fin.ofNat 256 body.length] ++ body ++ [1]

/-- The number that big-endian bytes stand for. -/
def ofBytesBE (l : List Byte) : ℕ := l.foldl (fun acc b => 256 * acc + b.val) 0

private theorem foldr_digits (ds : List ℕ) (h : ∀ d ∈ ds, d < 256) :
    (ds.map (Fin.ofNat 256)).foldr (fun b acc => 256 * acc + b.val) 0 =
      Nat.ofDigits 256 ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.foldr_cons, ih fun d' hd' => h d' (List.mem_cons_of_mem d hd'),
      Nat.ofDigits_cons, Fin.val_ofNat, Nat.mod_eq_of_lt (h d List.mem_cons_self)]
    ring

theorem ofBytesBE_toBytesBE (v : ℕ) : ofBytesBE (toBytesBE v) = v := by
  unfold toBytesBE ofBytesBE
  split_ifs with hv
  · simp [hv]
  · rw [List.foldl_reverse, foldr_digits _ fun d hd => Nat.digits_lt_base (by norm_num) hd,
      Nat.ofDigits_digits]

theorem ofBytesBE_derInt (v : ℕ) : ofBytesBE (derInt v) = v := by
  unfold derInt
  split_ifs
  · simpa [ofBytesBE] using ofBytesBE_toBytesBE v
  · exact ofBytesBE_toBytesBE v

theorem derInt_injective : Function.Injective derInt :=
  Function.LeftInverse.injective ofBytesBE_derInt

theorem length_toBytesBE_pos (v : ℕ) : 0 < (toBytesBE v).length := by
  unfold toBytesBE
  split_ifs with hv
  · simp
  · simpa [List.length_pos_iff, Nat.digits_ne_nil_iff_ne_zero] using hv

theorem length_derInt_pos (v : ℕ) : 0 < (derInt v).length := by
  unfold derInt
  split_ifs
  · simp
  · exact length_toBytesBE_pos v

/-- A number below `2^256` takes at most 33 bytes in a signature. -/
theorem length_derInt_le {v : ℕ} (hv : v < 2 ^ 256) : (derInt v).length ≤ 33 := by
  have h : (toBytesBE v).length ≤ 32 := by
    unfold toBytesBE
    split_ifs
    · simp
    · simpa using (Nat.digits_length_le_iff (by norm_num : 1 < 256) v (k := 32)).mpr
        (by simpa [show (256 : ℕ) ^ 32 = 2 ^ 256 by norm_num] using hv)
  unfold derInt
  split_ifs <;> simp <;> omega

theorem length_der (r s : ℕ) : (der r s).length = (derInt r).length + (derInt s).length + 7 := by
  simp [der]
  omega

theorem der_injective (r : ℕ) : Function.Injective (der r) := by
  intro s s' h
  have hd : ∀ s, (der r s).drop ((derInt r).length + 4) = 2 :: Fin.ofNat 256 (derInt s).length ::
      (derInt s ++ [1]) := by
    intro s
    simp [der]
  have h' := congrArg (List.drop ((derInt r).length + 4)) h
  rw [hd, hd] at h'
  simp only [List.cons.injEq, true_and] at h'
  exact derInt_injective (List.append_cancel_right h'.2)

/-! ## The openings -/

/-- `predicate.r`: the `x`-coordinate of `((q + 1)/2)·G` modulo `q`, the value that
    `predicate.py` asserts. -/
def rFix : ℕ := 0x3b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63

theorem length_derInt_rFix : (derInt rFix).length = 21 := by
  have h : Nat.digits 256 rFix = [99, 156, 95, 121, 214, 150, 13, 173, 40, 170, 245, 20, 148,
      237, 160, 137, 63, 86, 206, 120, 59] := by
    norm_num [rFix]
  have h0 : rFix ≠ 0 := by norm_num [rFix]
  simp only [derInt, toBytesBE, h0, ite_false, h]
  decide

/-- The opening `Σ = (r, s)` of the scalar `s`: `ecc.der(predicate.r, s)`. -/
def opening (s : ℕ) : Bytes := Bytes.ofList (der rFix s)

theorem length_opening (s : ℕ) : 29 ≤ (opening s).val.length := by
  have := length_derInt_pos s
  simp only [opening, Bytes.ofList, List.length_take, length_der, length_derInt_rFix]
  omega

/-- The openings of the scalars below `2^256` are pairwise distinct. -/
theorem opening_injOn : Set.InjOn opening (Set.Iio (2 ^ 256)) := by
  have hfit : ∀ s : ℕ, s < 2 ^ 256 → (opening s).val = der rFix s := fun s hs => by
    have := length_derInt_le hs
    simp only [opening, Bytes.ofList]
    exact List.take_of_length_le (by rw [length_der, length_derInt_rFix]; omega)
  intro s hs s' hs' h
  exact der_injective rFix ((hfit s hs).symm.trans ((congrArg Subtype.val h).trans (hfit s' hs')))

/-! ## Strict DER -/

/-- `script.is_strict_der`: BIP 66's `IsValidSignatureEncoding`, whether Bitcoin
    Core reads the bytes, hash type included, as a strict DER signature. -/
def isStrictDer (sig : List Byte) : Bool :=
  let n := sig.length
  let at' (i : ℕ) : ℕ := (sig.getD i 0).val
  if n < 9 ∨ 73 < n ∨ at' 0 ≠ 0x30 ∨ at' 1 ≠ n - 3 then false else
  let lr := at' 3
  if n ≤ 5 + lr then false else
  let ls := at' (5 + lr)
  if lr + ls + 7 ≠ n ∨ at' 2 ≠ 0x02 ∨ lr = 0 ∨ 128 ≤ at' 4 then false else
  if 1 < lr ∧ at' 4 = 0 ∧ at' 5 < 128 then false else
  if at' (lr + 4) ≠ 0x02 ∨ ls = 0 ∨ 128 ≤ at' (lr + 6) then false else
  if 1 < ls ∧ at' (lr + 6) = 0 ∧ at' (lr + 7) < 128 then false else
  true

/-- A strict DER signature starts with `0x30`, its length minus 3, and `0x02`. -/
theorem isStrictDer_prefix {sig : List Byte} (h : isStrictDer sig = true) :
    (sig.getD 0 0).val = 0x30 ∧ (sig.getD 1 0).val = sig.length - 3 ∧
      (sig.getD 2 0).val = 2 := by
  dsimp only [isStrictDer] at h
  split_ifs at h with h1 h2 h3
  · simp only [not_or, not_not] at h1 h3
    exact ⟨h1.2.2.1, h1.2.2.2, h3.2.1⟩

/-- The 20-byte strings that read as a strict DER signature: the commitments that
    the PQSB-legacy builder refuses. -/
noncomputable def Dset : Finset Bytes :=
  Finset.univ.filter fun b => b.val.length = 20 ∧ isStrictDer b.val = true

private theorem getElem?_eq_getD {l : List Byte} {i : ℕ} (h : i < l.length) :
    l[i]? = some (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- A string of `Dset` is fixed by its last 17 bytes. -/
theorem card_Dset_le : Dset.card ≤ 256 ^ 17 := by
  have h := Finset.card_le_card_of_injOn (s := Dset) (t := Finset.univ)
    (fun b : Bytes => fun i : Fin 17 => b.val.getD (i + 3) 0) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro b hb b' hb' heq
  simp only [Dset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
  obtain ⟨p0, p1, p2⟩ := isStrictDer_prefix hb.2
  obtain ⟨p0', p1', p2'⟩ := isStrictDer_prefix hb'.2
  refine Subtype.ext (List.ext_getElem? fun i => ?_)
  by_cases hi : i < 20
  · rw [getElem?_eq_getD (by omega), getElem?_eq_getD (by omega)]
    congr 1
    by_cases hi3 : i < 3
    · apply Fin.ext
      interval_cases i <;> omega
    · have := congrFun heq ⟨i - 3, by omega⟩
      simpa [show i - 3 + 3 = i by omega] using this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- `ρ`'s first term for PQSB-legacy: `|Dset|·F/|Y| ≤ 2^-24` with `F = 2^96`. -/
theorem card_Dset_mul_le :
    (Dset.card : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / (Fintype.card Answer : ℝ≥0∞) ≤
      (2 ^ 24 : ℝ≥0∞)⁻¹ := by
  rw [card_answer]
  refine ENNReal.div_le_of_le_mul ?_
  have h2 : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 24 * 2 ^ 232 := by
    rw [← pow_add]; norm_num
  rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have hc : Dset.card * 2 ^ 96 ≤ 2 ^ 232 :=
    (Nat.mul_le_mul_right _ card_Dset_le).trans (by norm_num)
  exact_mod_cast hc

end Introspection.PQSB
