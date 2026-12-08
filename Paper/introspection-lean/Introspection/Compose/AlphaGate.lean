import Introspection.Compose.AlphaBasic

/-! A gate of the PQSB-segwit lock that passes the ECDSA checks of `segwitChecks` gives the
    relaxed predicate of `pqsb-lean` at its two digests (slice D).

    * `length_derSig`: a strict DER signature of `(x, t)` has `Len(x) + Len(t) + 7` bytes, with
      `pqsb-lean`'s `derLen` (`Len(x) = bitlength(x)/8 + 1`).
    * `derSig_inj`: the encoding determines `(x, t, v)`.
    * `opening_val`: the opening `(r, s)` of a scalar is `derSig rFix s 1` (`SIGHASH_ALL`).
    * `gate_relaxed`: if the gate of position `i` (first opcode `g + 14 i`) passes on
      `B, Σ, A, T` with `Σ` the opening of `s`, then `RelaxedAccepts C lim s` holds at the
      digests `z0 = z_{i+1}`, `z1 = z_i` of `zOf w`, with the other hash types' digests
      `digAt w (i + 1)` and `digAt w i`: the order of `relaxed_alpha_pinned`.

    Proof. `length_derSig`: `length_der` (Der.lean) and `(derInt v).length = derLen v`
    for `0 < v` (`toBytesBE v` has `(Nat.size v + 7) / 8` bytes, `Nat.digits_length_le_iff`,
    `Nat.lt_digits_length_iff`; its top byte is `v / 256 ^ (bytes - 1)` (`Nat.getD_digits`),
    which has its top bit set exactly when `8 ∣ Nat.size v`, the case where `derInt` adds a zero
    byte). `derSig_inj`: the last byte is `v`; the rest is `der x t` without its last byte,
    whose first integer is read through its length byte (as in `der_injective`).
    `opening_val`: `Bytes.ofList` does not truncate (`length_der`, `length_derInt_le`: at most
    73 bytes). `gate_relaxed`: `segOf h g (g + 14 i + 3) = segOf h g (g + 14 i + 10) =
    i.castSucc` and `segOf h g (g + 14 i + 12) = segOf h g (g + 14 i + 13) = i.succ` (`omega`
    on `(14 i + 5) / 14 = i`, ...); unfold `GateOk` and `EcdsaOk` (`of_decide_eq_true` with
    `Classical.propDecidable`); `Σ = derSig rFix s 1` and `derSig_inj` give the scalars
    `(rFix, s)` and the byte 1 of both checks of `Σ`, so they read `zOf w`; `(rFix : ZMod q) =
    C.r` from `hr` (`secpR = rFix`, `rfl`; `ZMod.natCast_zmod_val`); the two checks of `T`
    have the same `(x, t, v)` (`derSig_inj`) and read `digAt w i v` and `digAt w (i + 1) v`,
    which is `dig (digAt w i) v (zOf w i)` (`_root_.PQSB.dig`: `v = 1` gives `zOf`); the keys
    `A`, `B` are the decodings of `a`, `b` (`key` is a function);
    `lim = |T| = derLen x + derLen t + 7`. The bounds `x, t < 2^256` of `length_derSig`, those
    of `t, t'` in `derSig_inj` and `0 < s` in `gate_relaxed` are part of the statements but not
    needed (`derLen` has no cap; `der_injective` reads the second integer; `ECV` gives
    `s ≠ 0`). -/
namespace Introspection.PQSB

local notation "qS" => _root_.PQSB.secpQ

/-! ## DER integers and signatures -/

/-- The leading byte of `toBytesBE v` is the top base-256 digit of `v`. -/
private theorem head_toBytesBE {v : ℕ} (hv : v ≠ 0) :
    ((toBytesBE v).headD 0).val = v / 256 ^ ((Nat.digits 256 v).length - 1) := by
  have hne : Nat.digits 256 v ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv
  have hL : 0 < (Nat.digits 256 v).length := List.length_pos_iff.mpr hne
  have hlt : (Nat.digits 256 v).length - 1 < (Nat.digits 256 v).length := by omega
  have h2 : v < 256 ^ (Nat.digits 256 v).length :=
    (Nat.digits_length_le_iff (by norm_num) v).mp le_rfl
  have hg := Nat.getD_digits v ((Nat.digits 256 v).length - 1) (b := 256) (by norm_num)
  have hdiv : v / 256 ^ ((Nat.digits 256 v).length - 1) < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
    rwa [Nat.sub_add_cancel hL]
  unfold toBytesBE
  simp only [hv, ↓reduceIte]
  rw [List.headD_eq_head?_getD, List.head?_reverse, List.getLast?_map,
    List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
  simp only [Option.map_some, Option.getD_some, Fin.val_ofNat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hg
  rw [hg, Nat.mod_mod, Nat.mod_eq_of_lt hdiv]

/-- A positive number takes `Nat.size v / 8 + 1` bytes in a DER integer. -/
private theorem length_derInt_eq {v : ℕ} (hv : 0 < v) :
    (derInt v).length = _root_.PQSB.derLen v := by
  have hv0 : v ≠ 0 := hv.ne'
  have hL : 0 < (Nat.digits 256 v).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hv0)
  have hlenT : (toBytesBE v).length = (Nat.digits 256 v).length := by
    simp [toBytesBE, hv0]
  have hhead := head_toBytesBE hv0
  generalize hLd : (Nat.digits 256 v).length = L at hL hlenT hhead
  have h1 : 256 ^ (L - 1) ≤ v := hLd ▸ (Nat.lt_digits_length_iff (by norm_num) v).mp (by omega)
  have h2 : v < 256 ^ L := hLd ▸ (Nat.digits_length_le_iff (by norm_num) v).mp le_rfl
  have e1 : (256 : ℕ) ^ (L - 1) = 2 ^ (8 * (L - 1)) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  have e2 : (256 : ℕ) ^ L = 2 ^ (8 * L) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  have hs1 : 8 * (L - 1) < Nat.size v := Nat.lt_size.mpr (e1 ▸ h1)
  have hs2 : Nat.size v ≤ 8 * L := Nat.size_le.mpr (e2 ▸ h2)
  have hs3 : 128 ≤ v / 256 ^ (L - 1) ↔ 8 * (L - 1) + 7 < Nat.size v := by
    have e3 : 2 ^ (8 * (L - 1) + 7) = 128 * 2 ^ (8 * (L - 1)) := by rw [pow_add]; ring
    rw [Nat.le_div_iff_mul_le (by positivity), Nat.lt_size, e1, e3]
  unfold derInt _root_.PQSB.derLen
  rw [hhead]
  split_ifs with hge
  · have := hs3.mp hge
    simp only [List.length_cons, hlenT]
    omega
  · have := mt hs3.mpr hge
    omega

private theorem der_eq_dropLast (x t : ℕ) : der x t = (der x t).dropLast ++ [1] := by
  obtain ⟨P, hP⟩ : ∃ P, der x t = P ++ [1] := ⟨_, rfl⟩
  rw [hP, List.dropLast_concat]

/-- The first integer of a DER signature, read through its length byte, and then the second. -/
private theorem der_inj {x t x' t' : ℕ} (hx : x < 2 ^ 256) (hx' : x' < 2 ^ 256)
    (h : der x t = der x' t') : x = x' ∧ t = t' := by
  have hd : ∀ x t : ℕ, (der x t).drop 3 = Fin.ofNat 256 (derInt x).length ::
      (derInt x ++ 2 :: Fin.ofNat 256 (derInt t).length :: (derInt t ++ [1])) := by
    intro x t
    simp [der]
  have h' := congrArg (List.drop 3) h
  rw [hd, hd] at h'
  simp only [List.cons.injEq] at h'
  obtain ⟨hlen, hbody⟩ := h'
  have e1 := length_derInt_le hx
  have e2 := length_derInt_le hx'
  have hlen' : (derInt x).length = (derInt x').length := by
    have := congrArg Fin.val hlen
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
  obtain ⟨hxx, -⟩ := List.append_inj hbody hlen'
  have hxe := derInt_injective hxx
  subst hxe
  exact ⟨rfl, der_injective x h⟩

theorem length_derSig {x t : ℕ} (hx : 0 < x) (ht : 0 < t) (hx' : x < 2 ^ 256)
    (ht' : t < 2 ^ 256) (v : Byte) :
    (derSig x t v).length = _root_.PQSB.derLen x + _root_.PQSB.derLen t + 7 := by
  have _ := And.intro hx' ht' -- `derLen` has no cap: the bounds are not needed
  have h1 := length_der x t
  simp only [derSig, List.length_append, List.length_dropLast, List.length_singleton]
  rw [← length_derInt_eq hx, ← length_derInt_eq ht]
  omega

theorem derSig_inj {x t x' t' : ℕ} {v v' : Byte} (hx : x < 2 ^ 256) (ht : t < 2 ^ 256)
    (hx' : x' < 2 ^ 256) (ht' : t' < 2 ^ 256) (h : derSig x t v = derSig x' t' v') :
    x = x' ∧ t = t' ∧ v = v' := by
  have _ := And.intro ht ht' -- the second integer is read by `der_injective`
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  have hder : der x t = der x' t' := by rw [der_eq_dropLast x t, der_eq_dropLast x' t', h1]
  obtain ⟨hxe, hte⟩ := der_inj hx hx' hder
  exact ⟨hxe, hte, List.singleton_inj.mp h2⟩

theorem opening_val {s : ℕ} (hs : s < 2 ^ 256) : (opening s).val = derSig rFix s 1 := by
  have hfit : (der rFix s).length ≤ 520 := by
    have := length_derInt_le hs
    rw [length_der, length_derInt_rFix]
    omega
  show (der rFix s).take 520 = (der rFix s).dropLast ++ [1]
  rw [List.take_of_length_le hfit]
  exact der_eq_dropLast _ _

/-! ## The gate -/

/-- A check that succeeds is Core's ECDSA check at the digest of its script code. -/
private theorem ecdsaOk_of_sigOk {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt)
    {h : ℕ} (g : ℕ) (H' : Point → Answer) (w : Digests h) {pc : ℕ} {sig pub : Bytes}
    (hs : ((segwitChecks hq C key h g).env H' w).sigOk pc sig pub = true) :
    EcdsaOk hq C key (digAt w (segOf h g pc)) sig pub :=
  @of_decide_eq_true _ (Classical.propDecidable _) hs

/-- The digest read through `dig` at the byte `v` is the digest of that byte. -/
private theorem dig_digAt {h : ℕ} (w : Digests h) (j : Fin (h + 1)) (v : Byte) :
    _root_.PQSB.dig (digAt w j) v (zOf w j) = digAt w j v := by
  unfold _root_.PQSB.dig
  split_ifs with hv
  · subst hv
    rfl
  · rfl

/-- A gate that passes gives the relaxed predicate at its two digests. -/
theorem gate_relaxed (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (key : Bytes → Option Pt) {h : ℕ} (g : ℕ) (H' : Point → Answer) (w : Digests h) (i : Fin h)
    (lim s : ℕ) (hs0 : 0 < s) (hsq : s < qS) (b a t : Bytes)
    (hgate : Script.GateOk ((segwitChecks hq C key h g).env H' w) (g + 14 * i) lim b
      (opening s) a t) :
    _root_.PQSB.RelaxedAccepts C lim (s : ZMod qS) (digAt w i.succ) (digAt w i.castSucc)
      (zOf w i.succ) (zOf w i.castSucc) := by
  have _ := hs0 -- `ECV` already gives `s ≠ 0`
  obtain ⟨c1, hlen, c2, c3, c4⟩ := hgate
  have hq256 : qS < 2 ^ 256 := _root_.PQSB.secpQ_range.2
  have hs256 : s < 2 ^ 256 := hsq.trans hq256
  have hr256 : rFix < 2 ^ 256 := (_root_.PQSB.secpR_lt : rFix < qS).trans hq256
  have hrC : ((rFix : ℕ) : ZMod qS) = C.r := by
    rw [← ZMod.natCast_zmod_val C.r, hr]
    rfl
  have hi := i.isLt
  have p1 : segOf h g (g + 14 * i + 3) = i.castSucc := by
    apply Fin.ext
    simp only [segOf, Fin.val_castSucc]
    omega
  have p2 : segOf h g (g + 14 * i + 10) = i.castSucc := by
    apply Fin.ext
    simp only [segOf, Fin.val_castSucc]
    omega
  have p3 : segOf h g (g + 14 * i + 12) = i.succ := by
    apply Fin.ext
    simp only [segOf, Fin.val_succ]
    omega
  have p4 : segOf h g (g + 14 * i + 13) = i.succ := by
    apply Fin.ext
    simp only [segOf, Fin.val_succ]
    omega
  have e1 := ecdsaOk_of_sigOk hq C key g H' w c1
  have e2 := ecdsaOk_of_sigOk hq C key g H' w c2
  have e3 := ecdsaOk_of_sigOk hq C key g H' w c3
  have e4 := ecdsaOk_of_sigOk hq C key g H' w c4
  rw [p1] at e1
  rw [p2] at e2
  rw [p3] at e3
  rw [p4] at e4
  obtain ⟨-, -, A, x1, s1, v1, hA, hσ1, -, hx1q, -, hs1q, hv1⟩ := e1
  obtain ⟨-, -, B', x2, t2, v2, hB', hT2, hx2, hx2q, ht2, ht2q, hv2⟩ := e2
  obtain ⟨-, -, B, x3, s3, v3, hB, hσ3, -, hx3q, -, hs3q, hv3⟩ := e3
  obtain ⟨-, -, A', x4, t4, v4, hA', hT4, -, hx4q, -, ht4q, hv4⟩ := e4
  have hop := opening_val hs256
  obtain ⟨hx1e, hs1e, hv1e⟩ := derSig_inj (hx1q.trans hq256) (hs1q.trans hq256) hr256 hs256
    (hσ1.symm.trans hop)
  obtain ⟨hx3e, hs3e, hv3e⟩ := derSig_inj (hx3q.trans hq256) (hs3q.trans hq256) hr256 hs256
    (hσ3.symm.trans hop)
  obtain ⟨hx24, ht24, hv24⟩ := derSig_inj (hx2q.trans hq256) (ht2q.trans hq256)
    (hx4q.trans hq256) (ht4q.trans hq256) (hT2.symm.trans hT4)
  have hAA : A' = A := Option.some.inj (hA'.symm.trans hA)
  have hBB : B' = B := Option.some.inj (hB'.symm.trans hB)
  rw [hx1e, hs1e, hv1e, hrC] at hv1
  rw [hx3e, hs3e, hv3e, hrC] at hv3
  rw [← hx24, ← ht24, ← hv24, hAA] at hv4
  rw [hBB] at hv2
  have hlen2 := length_derSig hx2 ht2 (hx2q.trans hq256) (ht2q.trans hq256) v2
  rw [← hT2] at hlen2
  refine ⟨A, B, x2, t2, v2, hx2, hx2q, ht2, ht2q, by omega, hv1, hv3, ?_, ?_⟩
  · rw [dig_digAt]
    exact hv2
  · rw [dig_digAt]
    exact hv4

end Introspection.PQSB
