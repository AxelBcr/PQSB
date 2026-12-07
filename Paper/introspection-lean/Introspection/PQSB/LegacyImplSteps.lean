import Introspection.PQSB.LegacyImplBasic

/-! One selector of slot `i` from each state (paper, `lem:impl`: "Collected signatures cannot be
    removed", "The retained signatures prevent selection from the witness", "The selected
    entries are genuine and distinct").

    Write `A` for the items down to `Λ` (the last retained item) and `n` for the index that the
    selector reads (`SelRun`). The target is item `n - 1` of `A` (or below `Λ`), the item taken
    is item `n`.
    * `honest_step`: from `Honest k`, the fetches take `idx_k` and `open_k` (below `Λ`, at
      `t - k - 1` and `2t - 2k - 2` of what is below). If `n ≤ k + 1` the item taken is in the
      top `k + 2` (the dummies taken, `σ`, the empty item): the empty item stays in the top
      `k + 2`, `Doom`. `n = k + 2` makes the empty item the target: no 20-byte digest. Item
      `n` in the region, `p0` or the retained items and strict DER: `AdjProp` (at position
      `n - k - 3`) makes it a dummy `J_e` below `C_e`, `e` the entry `listTake` reads, and
      `Open_i(open_k) = C_e`: `Honest (k + 1)`. Not strict DER: `Doom`. Below `Λ` and strict
      DER: `Shift (k + 1)` with `r = 1`, or `Doom` if a dummy taken before is not strict DER.
    * `doom_step`: the fetches are below the top `k + 1` items (`t_i + 1 ≤ ζ_i`), which stay in
      the top `k + 2`.
    * `shift_step`: `d = t - k - r`. If `d ≤ 0`, `<d1> ROLL` takes `Λ` or the item above it
      (`d1 ≥ |A| - 2` by `k + r ≤ t + 1`); both have more than 4 bytes (`RetOK`), so the index
      is no number: impossible. Otherwise as `honest_step`, `r` grows by one when the item
      taken is from below `Λ`. -/
namespace Introspection.PQSB.Script
open Impl

private theorem fld_eq (l : Stack) (j : ℕ) : fld l j = (l[j]?).getD empty :=
  List.getD_eq_getElem?_getD

private theorem fld_of_lt {l : Stack} {j : ℕ} (h : j < l.length) : fld l j = l[j] := by
  rw [fld_eq, List.getElem?_eq_getElem h]
  rfl

private theorem fld_append_left {A B : Stack} {j : ℕ} (h : j < A.length) :
    fld (A ++ B) j = fld A j := by
  rw [fld_eq, fld_eq, List.getElem?_append_left h]

private theorem fld_append_right {A B : Stack} {j : ℕ} (h : A.length ≤ j) :
    fld (A ++ B) j = fld B (j - A.length) := by
  rw [fld_eq, fld_eq, List.getElem?_append_right h]

private theorem fld_cons_succ (x : Bytes) (l : Stack) (j : ℕ) : fld (x :: l) (j + 1) = fld l j :=
  List.getD_cons_succ

private theorem fld_last (l : Stack) : fld l (l.length - 1) = l.getLastD empty := by
  simp [fld_eq, List.getLast?_eq_getElem?]

private theorem openHash_length (H : Point → Answer) (i : ℕ) (x : Bytes) :
    (openHash H i x).val.length = 20 := by
  unfold openHash
  split <;> exact length_read_of_ne (by decide) _

private theorem empty_not_der : isStrictDer empty.val = false := by
  simp [isStrictDer, empty]

/-- The retained items hold `Λ` and the item above it. -/
private theorem ret_two {ret : Stack} (h : RetOK ret) : 2 ≤ ret.length := by
  obtain ⟨-, hh, hl, -⟩ := h
  match ret, hh, hl with
  | [], _, hl => simp [empty_not_der] at hl
  | [x], hh, hl =>
    simp only [List.getLastD_eq_getLast?, List.getLast?_singleton, Option.getD_some] at hl
    rw [hh x rfl] at hl
    cases hl
  | _ :: _ :: _, _, _ => simp

private theorem eraseIdx_take_succ {l : Stack} {m : ℕ} (h : m < l.length) :
    (l.take (m + 1)).eraseIdx m = l.take m := by
  rw [List.take_succ_eq_append_getElem h,
    List.eraseIdx_append_of_length_le (by simp only [List.length_take]; omega)]
  simp only [List.length_take, Nat.min_eq_left h.le, Nat.sub_self]
  simp

private theorem get_empty {Z Y : Stack} {σ x : Bytes} {k : ℕ} (hZ : Z.length = k) :
    (Z ++ σ :: x :: Y)[k + 1]? = some x := by
  rw [List.getElem?_append_right (by omega : Z.length ≤ k + 1),
    show k + 1 - Z.length = 1 by omega]
  rfl

private theorem get_top {Z Y : Stack} {σ x : Bytes} {k j : ℕ} (hZ : Z.length = k) :
    (Z ++ σ :: x :: Y)[k + 2 + j]? = Y[j]? := by
  rw [List.getElem?_append_right (by omega : Z.length ≤ k + 2 + j),
    show k + 2 + j - Z.length = j + 1 + 1 by omega]
  rfl

private theorem erase_top {Z Y : Stack} {σ x : Bytes} {k j : ℕ} (hZ : Z.length = k) :
    (Z ++ σ :: x :: Y).eraseIdx (k + 2 + j) = Z ++ σ :: x :: Y.eraseIdx j := by
  rw [List.eraseIdx_append_of_length_le (by omega : Z.length ≤ k + 2 + j),
    show k + 2 + j - Z.length = j + 1 + 1 by omega]
  simp only [List.eraseIdx_cons_succ]

/-- Item `j` of `l` stays in the top `m` items when item `n` moves to the top. -/
private theorem roll_mem {l : Stack} {j n m : ℕ} {x : Bytes} (hx : l[j]? = some x)
    (hn : n < l.length) (hm : j < m) (hjn : j < n → j + 1 < m) :
    x ∈ (fld l n :: l.eraseIdx n).take m := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hlen := List.length_eraseIdx_of_lt hn
  rw [List.mem_take_iff_getElem]
  rcases lt_trichotomy j n with h | rfl | h
  · refine ⟨j + 1, by simp only [List.length_cons, hlen]; omega, ?_⟩
    rw [List.getElem_cons_succ]
    exact List.getElem_eraseIdx_of_lt _ h
  · refine ⟨0, by simp only [List.length_cons]; omega, ?_⟩
    rw [List.getElem_cons_zero, fld_of_lt hj]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨j' + 1, by simp only [List.length_cons, hlen]; omega, ?_⟩
    rw [List.getElem_cons_succ]
    exact List.getElem_eraseIdx_of_ge _ (by omega)

private theorem head_doom {x : Bytes} {l : Stack} {k : ℕ} (h : isStrictDer x.val = false) :
    Doom k (x :: l) :=
  ⟨x, by simp, h⟩

/-- A selector on `T ++ M` whose two fetches lie in `M`. -/
private theorem selRun_split {H : Point → Answer} {i d1 d2 : ℕ} {T M s' : Stack}
    (h : SelRun H i d1 d2 (T ++ M) s') (h1 : T.length ≤ d1) (h2 : T.length ≤ d2 - 2) :
    ∃ m : ℕ, ∃ M1 M2 : Stack, M1 = M.eraseIdx (d1 - T.length) ∧
      M2 = M1.eraseIdx (d2 - 2 - T.length) ∧
      decode (fld M (d1 - T.length)) = some ((m + 1 : ℕ) : ℤ) ∧ m + 1 < (T ++ M2).length ∧
      openHash H i (fld M1 (d2 - 2 - T.length)) = fld (T ++ M1) m ∧
      s' = fld (T ++ M2) (m + 1) :: (T ++ M2).eraseIdx (m + 1) := by
  obtain ⟨n, -, hdec, hn1, -, hn, hop, rfl⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 := List.eraseIdx_append_of_length_le h1 M
  have e2 := List.eraseIdx_append_of_length_le h2 (M.eraseIdx (d1 - T.length))
  rw [e1] at hop hn ⊢
  rw [e2] at hn ⊢
  rw [fld_append_right h1] at hdec
  rw [fld_append_right h2, fld_cons_succ] at hop
  exact ⟨m, _, _, rfl, rfl, hdec, hn, hop, rfl⟩

namespace Legacy
variable (L : Legacy)

private theorem Xof_get {p : Fin (L.S + L.K) → Bytes} {J : Fin L.K → Bytes} {u sc : List ℕ}
    {p0 ret : Stack} {j : ℕ} {a : Item} (h : (auxTags L.K u)[j]? = some a) :
    (L.Xof p J u sc p0 ret)[j]? = some (L.val p J a) := by
  have hj : j < (auxTags L.K u).length := (List.getElem?_eq_some_iff.mp h).1
  simp only [Xof, region, List.map_append, List.append_assoc]
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, h]
  rfl

/-- One selector, its fetches below `Z, σ, empty, X` (`|Z| = k`): the item taken is in the top
    `k + 2` (`Doom`), or a dummy `J_e` below its commitment `C_e` in `X` (the target), or an
    item below `X`. -/
private theorem step_cases (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes)
    {u' sc : List ℕ} {p0 ret Z M1 M2 s' : Stack} {σ O : Bytes} {H : Point → Answer}
    {i k m : ℕ} (hadj : L.AdjProp p J sc p0 ret) (hZ : Z.length = k)
    (hlt : m + 1 < (Z ++ σ :: empty :: L.Xof p J u' sc p0 ret ++ M2).length)
    (hop : openHash H i O = fld (Z ++ σ :: empty :: L.Xof p J u' sc p0 ret ++ M1) m)
    (hs' : s' = fld (Z ++ σ :: empty :: L.Xof p J u' sc p0 ret ++ M2) (m + 1) ::
      (Z ++ σ :: empty :: L.Xof p J u' sc p0 ret ++ M2).eraseIdx (m + 1)) :
    Doom (k + 1) s' ∨
      (∃ e j, m = k + 2 + j ∧ e < L.K ∧ e ∉ u' ∧ (auxTags L.K u')[j]? = some (.com e) ∧
        isStrictDer (L.JAt J e).val = true ∧
        (L.Xof p J (u' ++ [e]) sc p0 ret).length + 1 = (L.Xof p J u' sc p0 ret).length ∧
        openHash H i O = L.pAt p (L.S + e) ∧
        s' = L.JAt J e :: Z ++ σ :: empty :: L.Xof p J (u' ++ [e]) sc p0 ret ++ M2) ∨
      ∃ q, isStrictDer (fld M2 q).val = true ∧
        s' = fld M2 q :: Z ++ σ :: empty :: L.Xof p J u' sc p0 ret ++ M2.eraseIdx q := by
  simp only [List.append_assoc, List.cons_append] at hlt hop hs'
  rcases Nat.lt_or_ge m (k + 1) with hm | hm
  · left
    subst hs'
    exact ⟨empty, roll_mem (get_empty hZ) hlt (by omega) (by omega), empty_not_der⟩
  rcases Nat.lt_or_ge m (k + 2) with hm2 | hm2
  · exfalso
    obtain rfl : m = k + 1 := by omega
    have h20 := openHash_length H i O
    rw [hop, fld_eq, get_empty hZ] at h20
    simp [empty] at h20
  obtain ⟨j, rfl⟩ : ∃ j, m = k + 2 + j := ⟨m - (k + 2), by omega⟩
  rw [show k + 2 + j + 1 = k + 2 + (j + 1) by omega] at hs'
  rw [fld_eq, get_top hZ, erase_top hZ] at hs'
  rw [fld_eq, get_top hZ] at hop
  rcases Nat.lt_or_ge (j + 1) (L.Xof p J u' sc p0 ret).length with hj | hj
  · have hj0 : j < (L.Xof p J u' sc p0 ret).length := by omega
    rw [List.getElem?_append_left hj, List.eraseIdx_append_of_lt_length hj,
      List.getElem?_eq_getElem hj, Option.getD_some] at hs'
    rw [List.getElem?_append_left hj0, List.getElem?_eq_getElem hj0, Option.getD_some] at hop
    by_cases hd : isStrictDer (L.Xof p J u' sc p0 ret)[j + 1].val = true
    · obtain ⟨e, heK, heu, hcom, hdum, hX'⟩ :=
        hadj u' j hj hd (by rw [← hop]; exact openHash_length H i O)
      have hXd : (L.Xof p J u' sc p0 ret)[j + 1] = L.JAt J e := by
        have := L.Xof_get (p := p) (J := J) (sc := sc) (p0 := p0) (ret := ret) hdum
        rw [List.getElem?_eq_getElem hj] at this
        exact Option.some.inj this
      have hXc : (L.Xof p J u' sc p0 ret)[j] = L.pAt p (L.S + e) := by
        have := L.Xof_get (p := p) (J := J) (sc := sc) (p0 := p0) (ret := ret) hcom
        rw [List.getElem?_eq_getElem hj0] at this
        exact Option.some.inj this
      right; left
      refine ⟨e, j, rfl, heK, heu, hcom, hXd ▸ hd, ?_, hop.trans hXc, ?_⟩
      · rw [← hX', List.length_eraseIdx_of_lt hj]
        omega
      · rw [hs', hXd, hX']
        simp
    · left
      rw [hs']
      exact head_doom (by simpa using hd)
  · obtain ⟨q, hq⟩ : ∃ q, j + 1 = (L.Xof p J u' sc p0 ret).length + q :=
      ⟨j + 1 - (L.Xof p J u' sc p0 ret).length, by omega⟩
    rw [hq, List.getElem?_append_right (Nat.le_add_right _ _),
      List.eraseIdx_append_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      ← fld_eq] at hs'
    by_cases hd : isStrictDer (fld M2 q).val = true
    · right; right
      exact ⟨q, hd, by rw [hs']; simp⟩
    · left
      rw [hs']
      exact head_doom (by simpa using hd)

/-- A selector from the honest state. -/
theorem honest_step (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) {i : ℕ}
    {u sc : List ℕ} {p0 ret g R : Stack} {σ : Bytes} {H : Point → Answer} {k : ℕ}
    {s s' : Stack} (hadj : L.AdjProp p J sc p0 ret) (_hret : RetOK ret)
    (hζ : (L.Xof p J u sc p0 ret).length + 1 = L.zeta i) (hg : g.length = 3 * L.ti i + 4)
    (hk : k < L.ti i) (hs : L.Honest p J i u sc p0 ret g R σ H k s)
    (hrun : SelRun H i (L.zeta i + L.ti i - k) (L.zeta i + 2 * L.ti i + 1 - 2 * k) s s') :
    L.Honest p J i u sc p0 ret g R σ H (k + 1) s' ∨ Doom (k + 1) s' ∨
      L.Shift p J i u sc p0 ret σ (k + 1) s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, L.ti i = k + 1 + a := ⟨L.ti i - k - 1, by omega⟩
  have hE1 := idxNums_succ g (L.ti i) k
  have hl : (idxNums g (L.ti i) k).length = k := by simp [idxNums]
  generalize hE : listTake L.K u 0 (idxNums g (L.ti i) k) = E at h1 h2 h3 h4 h5 h6
  have hZ : (E.reverse.map (L.JAt J)).length = k := by simp [h1]
  have hTl : (E.reverse.map (L.JAt J) ++ σ :: empty :: L.Xof p J (u ++ E) sc p0 ret).length =
      L.zeta i + 1 := by
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons, h1]
    omega
  have hsTM : s = E.reverse.map (L.JAt J) ++ σ :: empty :: L.Xof p J (u ++ E) sc p0 ret ++
      (g.take (a + 1) ++ ((g.drop (L.ti i)).take (a + 1) ++ (g.drop (2 * L.ti i) ++ R))) := by
    rw [h6, show L.ti i - k = a + 1 by omega]
    simp
  rw [hsTM] at hrun
  obtain ⟨m, M1, M2, hM1, hM2, hdec, hlt, hop, hs'⟩ :=
    selRun_split hrun (by omega) (by omega)
  rw [hTl] at hM1 hM2 hdec hop
  rw [show L.zeta i + L.ti i - k - (L.zeta i + 1) = a by omega] at hM1 hdec
  rw [show L.zeta i + 2 * L.ti i + 1 - 2 * k - 2 - (L.zeta i + 1) = a + a by omega] at hM2 hop
  rw [List.eraseIdx_append_of_lt_length (by simp only [List.length_take]; omega),
    eraseIdx_take_succ (by omega)] at hM1
  subst hM1
  rw [List.eraseIdx_append_of_length_le (by simp only [List.length_take]; omega),
    show a + a - (g.take a).length = a by simp only [List.length_take]; omega,
    List.eraseIdx_append_of_lt_length (by simp only [List.length_take, List.length_drop]; omega),
    eraseIdx_take_succ (by simp only [List.length_drop]; omega)] at hM2
  subst hM2
  rw [fld_append_left (by simp only [List.length_take]; omega), fld_eq,
    List.getElem?_take_of_succ, ← fld_eq] at hdec
  have hO : fld (g.take a ++ ((g.drop (L.ti i)).take (a + 1) ++ (g.drop (2 * L.ti i) ++ R)))
      (a + a) = fld g (2 * L.ti i - 1 - k) := by
    rw [fld_append_right (by simp only [List.length_take]; omega),
      show a + a - (g.take a).length = a by simp only [List.length_take]; omega,
      fld_append_left (by simp only [List.length_take, List.length_drop]; omega), fld_eq, fld_eq,
      List.getElem?_take_of_succ, List.getElem?_drop,
      show 2 * L.ti i - 1 - k = L.ti i + a by omega]
  rw [hO] at hop
  have hnum : num (fld g (L.ti i - 1 - k)) = m + 1 := by
    rw [show L.ti i - 1 - k = a by omega]
    simp [num, hdec]
  rcases L.step_cases J p hadj hZ hlt hop hs' with
    hd | ⟨e, j, rfl, heK, heu, hcom, -, hlenX, hopen, hs''⟩ | ⟨q, hq, hs''⟩
  · exact Or.inr (Or.inl hd)
  · left
    have hE' : listTake L.K u 0 (idxNums g (L.ti i) (k + 1)) = E ++ [e] := by
      rw [hE1, listTake_append, hE, hl, hnum, show k + 2 + j + 1 - (0 + k) - 3 = j by omega]
      simp [entryAt, hcom]
    unfold Honest
    rw [hE']
    refine ⟨by simp [h1], ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h2 x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨heK, fun h => heu (List.mem_append_left _ h)⟩
    · refine List.nodup_append.mpr ⟨h3, List.nodup_singleton e, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton] at hy
      subst hy hxy
      exact heu (List.mem_append_right _ hx)
    · rw [List.range_succ, List.map_append, List.map_append, h4]
      simp [hopen]
    · rw [← List.append_assoc]
      omega
    · rw [hs'', show L.ti i - (k + 1) = a by omega]
      simp
  · by_cases hZd : ∀ x ∈ E.reverse.map (L.JAt J), isStrictDer x.val = true
    · right; right
      refine ⟨_ :: E.reverse.map (L.JAt J), E, 1, _, le_refl 1, by omega, by omega,
        by simp [h1], ?_, ?_, hs''⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hq
        · exact hZd x hx
      · simp only [List.length_cons, List.length_append, List.length_map, List.length_reverse,
          h1]
        omega
    · right; left
      obtain ⟨x, hx, hxd⟩ : ∃ x ∈ E.reverse.map (L.JAt J), isStrictDer x.val = false := by
        simpa using hZd
      refine ⟨x, ?_, hxd⟩
      rw [hs'', List.append_assoc, List.take_append,
        List.take_of_length_le (by simp [h1] : (fld _ q :: E.reverse.map (L.JAt J)).length ≤ _)]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)

/-- A selector keeps a non-DER item in the top items. -/
theorem doom_step {i : ℕ} {H : Point → Answer} {k : ℕ} {s s' : Stack}
    (hζt : L.ti i + 1 ≤ L.zeta i) (hk : k < L.ti i) (hs : Doom k s)
    (hrun : SelRun H i (L.zeta i + L.ti i - k) (L.zeta i + 2 * L.ti i + 1 - 2 * k) s s') :
    Doom (k + 1) s' := by
  obtain ⟨x, hx, hxd⟩ := hs
  obtain ⟨n, -, -, -, -, hn, -, rfl⟩ := hrun
  rw [← List.take_eraseIdx_eq_take_of_le _ _ _ (by omega : k + 1 ≤ L.zeta i + L.ti i - k),
    ← List.take_eraseIdx_eq_take_of_le _ _ _
      (by omega : k + 1 ≤ L.zeta i + 2 * L.ti i + 1 - 2 * k - 2)] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
  exact ⟨_, roll_mem (List.getElem?_eq_getElem (Nat.lt_min.mp hj).2) hn (by omega) (by omega),
    hxd⟩

/-- A selector after one took a witness item from below `Λ`. -/
theorem shift_step (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) {i : ℕ}
    {u sc : List ℕ} {p0 ret : Stack} {σ : Bytes} {H : Point → Answer} {k : ℕ} {s s' : Stack}
    (hadj : L.AdjProp p J sc p0 ret) (hret : RetOK ret) (hk : k < L.ti i)
    (hs : L.Shift p J i u sc p0 ret σ k s)
    (hrun : SelRun H i (L.zeta i + L.ti i - k) (L.zeta i + 2 * L.ti i + 1 - 2 * k) s s') :
    Doom (k + 1) s' ∨ L.Shift p J i u sc p0 ret σ (k + 1) s' := by
  obtain ⟨Zs, es, r, Bl, hr1, hrk, hkr, hZlen, hZder, hlen, rfl⟩ := hs
  rcases Nat.lt_or_ge (k + r) (L.ti i) with hd | hd
  · obtain ⟨m, M1, M2, -, -, -, hlt, hop, hs'⟩ := selRun_split hrun (by omega) (by omega)
    rcases L.step_cases J p hadj hZlen hlt hop hs' with
      h | ⟨e, j, -, -, -, -, hJd, hlenX, -, hs''⟩ | ⟨q, hq, hs''⟩
    · exact Or.inl h
    · right
      refine ⟨L.JAt J e :: Zs, es ++ [e], r, M2, hr1, by omega, by omega, by simp [hZlen], ?_,
        ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hJd
        · exact hZder x hx
      · rw [← List.append_assoc]
        simp only [List.length_cons, List.length_append] at hlen ⊢
        omega
      · rw [hs'', List.append_assoc u es [e]]
    · right
      refine ⟨fld M2 q :: Zs, es, r + 1, M2.eraseIdx q, by omega, by omega, by omega,
        by simp [hZlen], ?_, ?_, hs''⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hq
        · exact hZder x hx
      · simp only [List.length_cons, List.length_append] at hlen ⊢
        omega
  · -- `<d1> ROLL` reads `Λ` or the item above it: more than 4 bytes, no number.
    exfalso
    obtain ⟨n, -, hdec, -⟩ := hrun
    have h2 := ret_two hret
    obtain ⟨-, -, hlast, hnb⟩ := hret
    have hW : Zs ++ σ :: empty :: L.Xof p J (u ++ es) sc p0 ret ++ Bl =
        (Zs ++ σ :: empty :: ((region L.K (u ++ es) sc).map (L.val p J) ++ p0)) ++
          (ret ++ Bl) := by
      simp [Xof]
    have hWl : (Zs ++ σ :: empty :: ((region L.K (u ++ es) sc).map (L.val p J) ++ p0)).length +
        ret.length = L.zeta i + 1 + r := by
      rw [← hlen]
      simp only [Xof, List.length_append, List.length_cons]
      omega
    rw [hW] at hdec
    generalize Zs ++ σ :: empty :: ((region L.K (u ++ es) sc).map (L.val p J) ++ p0) = W
      at hdec hWl
    rw [fld_append_right (by omega), fld_append_left (by omega)] at hdec
    have h4 : 4 < (fld ret (L.zeta i + L.ti i - k - W.length)).val.length := by
      rcases Nat.lt_or_ge (L.zeta i + L.ti i - k) (L.zeta i + r) with h | h
      · rw [show L.zeta i + L.ti i - k - W.length = ret.length - 2 by omega]
        exact hnb
      · rw [show L.zeta i + L.ti i - k - W.length = ret.length - 1 by omega, fld_last]
        have := der_length hlast
        omega
    rw [decode_of_four_lt h4] at hdec
    cases hdec

end Legacy

end Introspection.PQSB.Script
