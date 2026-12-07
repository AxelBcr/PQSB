import Introspection.PQSB.LegacyImplBasic

/-! The scalar check of slot `i` (1 to 3): what it reaches and what it accepts (paper,
    `lem:impl`, "The scalar check").

    `<φ_i> ROLL` takes `mi` (the last item of the group); `<c_i> MIN ROLL` takes the item at
    position `min(mi, c_i)`, which is in the region (`auxTags`, the floor, the first
    `N_1 + ... + N_i - (i - 1)` entries of `sc`: the list commitments, the dummies left, the
    floor, and the scalar commitments of vectors 1 to `i` not taken; `c_i + 1` items); a
    negative index fails. `<b_i> PICK SHA1 EQUALVERIFY` checks the group's `Σ_i`. A dummy
    (`|J_e| ≠ 20`) or the floor cannot equal a 20-byte SHA1 digest; a list commitment `C_e` is
    the alias pair; a scalar commitment is taken out of `sc`. Then `0 <b_i> PICK` pushes the
    empty item and a copy of `Σ_i`.

    Plan of the proof. As `Script.legacy_opening`, with the region's length from
    `length_auxTags` and `ScOK`, and the position of `mi` and `Σ_i` from `hlen`. -/
namespace Introspection.PQSB.Script
open Impl

namespace Legacy
variable (L : Legacy)

private theorem off_mono {a b : ℕ} (h : a ≤ b) : L.off a ≤ L.off b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [off_succ]; omega

private theorem vecs_append {a b c : ℕ} (hab : L.off a ≤ L.off b) (hbc : L.off b ≤ L.off c) :
    L.vecs a b ++ L.vecs b c = L.vecs a c := by
  unfold vecs
  rw [show L.off c - L.off a = (L.off b - L.off a) + (L.off c - L.off b) by omega,
    List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  omega

private theorem mem_auxTags {K : ℕ} {u : List ℕ} {x : Item} (h : x ∈ auxTags K u) :
    ∃ e < K, x = .com e ∨ x = .dum e := by
  simp only [auxTags, List.mem_flatMap, List.mem_range] at h
  obtain ⟨e, he, hx⟩ := h
  refine ⟨e, he, ?_⟩
  split_ifs at hx <;> simp_all

/-- An item of the region is in the list, the floor, or a scalar commitment of `sc`. -/
private theorem region_get {K : ℕ} {u sc : List ℕ} {m : ℕ} {x : Item}
    (h : (region K u sc)[m]? = some x) :
    (∃ e < K, x = .com e ∨ x = .dum e) ∨ x = .floor ∨
      ((auxTags K u).length < m ∧ ∃ e, x = .sc e ∧
        sc[m - (auxTags K u).length - 1]? = some e) := by
  unfold region at h
  by_cases hm : m < (auxTags K u).length
  · rw [List.getElem?_append_left hm] at h
    exact Or.inl (mem_auxTags (List.mem_of_getElem? h))
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨k, hk⟩ : ∃ k, m - (auxTags K u).length = k := ⟨_, rfl⟩
    rcases k with _ | k
    · rw [hk] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr (Or.inl h.symm)
    · rw [hk, List.getElem?_cons_succ, List.getElem?_map] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      refine Or.inr (Or.inr ⟨by omega, e, rfl, ?_⟩)
      rwa [show m - (auxTags K u).length - 1 = k by omega]

private theorem rest_split {w : Stack} {i : ℕ} (hi : 1 ≤ i) :
    L.rest w (i + 1) = (L.rest w i).drop (3 * L.ti i + 4 + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [rest, grpStart, List.drop_drop, Nat.add_sub_cancel, List.range_succ,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  congr 1
  omega

/-- The scalar check of slot `i` selects `L.target w st i`: a list commitment and `SHA1(Σ_i)`
    is it, or scalar entry `e` of vectors 1 to `i`, index `j` of `st.sc`, with `SHA1(Σ_i)` its
    commitment and the stack of the selectors after it; never anything else. -/
theorem scalar_run (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (J : Fin L.K → Bytes)
    (p : Fin (L.S + L.K) → Bytes) (hJ : ∀ e, (L.JAt J e).val.length ≠ 20) (w p0 : Stack)
    (st : XState) (s s1 : Stack) (hinv : L.SlotInv p J w p0 st i s)
    (hlen : (L.Xof p J st.u st.sc p0 (L.retOf w i)).length = L.zeta i) (env : Env) (pc : ℕ)
    (hrun : run env pc (scalarOpsG (L.zeta i + 3 * L.ti i + 4) (L.cl i)
      (L.zeta i + 3 * L.ti i + 3)) s = some s1) :
    match L.target w st i with
    | .alias e => e < L.K ∧
        sha1 env.H (fld (L.grp w i) (3 * L.ti i + 3)) = L.pAt p (L.S + e)
    | .scalar j e => st.sc[j]? = some e ∧ e ∈ L.vecs 1 (i + 1) ∧
        L.ScOK (i + 1) (st.sc.eraseIdx j) ∧
        sha1 env.H (fld (L.grp w i) (3 * L.ti i + 3)) = L.pAt p e ∧
        s1 = fld (L.grp w i) (3 * L.ti i + 3) :: empty ::
          (L.Xof p J st.u (st.sc.eraseIdx j) p0 (L.retOf w i) ++
            (L.grp w i).take (3 * L.ti i + 4) ++ L.rest w (i + 1))
    | .junk => False := by
  obtain ⟨rfl, -, hnd, hlt, hul, ⟨l1, hsc, hsub, hl1⟩, -, -, -⟩ := hinv
  have hpow : (256 : ℕ) ^ 3 = 16777216 := by norm_num
  have hSK := hL.SK
  have htK : L.ti i ≤ L.K := by
    have := hL.t_le
    unfold ti
    unfold tsum at this
    interval_cases i <;> simp <;> omega
  have hz8 : L.zeta i ≤ 2 * L.K + L.S + 8 := by unfold zeta; omega
  have haux : (auxTags L.K st.u).length = 2 * L.K - L.G i := by
    rw [length_auxTags hnd hlt, hul]
  have hreg : (auxTags L.K st.u).length + 1 + l1.length ≤ (region L.K st.u st.sc).length := by
    simp only [region, hsc, List.length_append, List.length_cons, List.length_map]
    omega
  have hXlen : (region L.K st.u st.sc).length ≤ L.zeta i := by
    rw [← hlen]
    simp only [Xof, List.length_append, List.length_map]
    omega
  have hcl : L.cl i ≤ (auxTags L.K st.u).length + l1.length := by
    rw [haux, hl1]
    unfold cl
    omega
  have hfld : ∀ k x, k < 3 * L.ti i + 5 → (L.rest w i)[k]? = some x →
      fld (L.grp w i) k = x := by
    intro k x hk hx
    unfold fld grp
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
    unfold rest at hx
    rw [hx]
    rfl
  unfold scalarOpsG at hrun
  -- `<φ_i> OP_ROLL`: `mi`, the last item of the group
  have hrun := run_numOp_some hrun
  obtain ⟨_, h2, hrun⟩ := run_cons_some hrun
  rw [step_roll_numOp (by omega), List.getElem?_append_right (by omega), hlen,
    show L.zeta i + 3 * L.ti i + 4 - L.zeta i = 3 * L.ti i + 4 by omega] at h2
  obtain ⟨mi, hmi, rfl⟩ := Option.map_eq_some_iff.mp h2
  rw [List.eraseIdx_append_of_length_le (by omega), hlen,
    show L.zeta i + 3 * L.ti i + 4 - L.zeta i = 3 * L.ti i + 4 by omega] at hrun
  -- `<c_i> OP_MIN`
  have hrun := run_numOp_some hrun
  obtain ⟨_, h3, hrun⟩ := run_cons_some hrun
  simp only [step, decode_encode_nat (show L.cl i < 256 ^ 3 by omega)] at h3
  obtain ⟨z, hz, h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨_, h3', h3⟩ := Option.bind_eq_some_iff.mp h3
  cases h3'
  cases h3
  -- `OP_ROLL`: the item at position `min(mi, c_i)` of the region
  obtain ⟨_, h4, hrun⟩ := run_cons_some hrun
  simp only [step] at h4
  obtain ⟨v, hv, h4⟩ := Option.bind_eq_some_iff.mp h4
  have hv' := decode_encode hv
  split_ifs at h4 with hneg
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h4
  have hmR : v.toNat < (region L.K st.u st.sc).length := by omega
  rw [List.getElem?_append_left (by omega)] at hy
  rw [List.eraseIdx_append_of_lt_length (by omega)] at hrun
  have hy2 : ((region L.K st.u st.sc)[v.toNat]?).map (L.val p J) = some y := by
    rw [← hy, Xof, List.append_assoc, List.getElem?_append_left (by simpa using hmR),
      List.getElem?_map]
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy2
  have hXe : ((L.Xof p J st.u st.sc p0 (L.retOf w i)).eraseIdx v.toNat).length =
      L.zeta i - 1 := by
    rw [List.length_eraseIdx_of_lt (by omega), hlen]
  have hpk : ∀ b : Bytes, (b :: ((L.Xof p J st.u st.sc p0 (L.retOf w i)).eraseIdx v.toNat ++
      (L.rest w i).eraseIdx (3 * L.ti i + 4)))[L.zeta i + 3 * L.ti i + 3]? =
      (L.rest w i)[3 * L.ti i + 3]? := by
    intro b
    rw [show L.zeta i + 3 * L.ti i + 3 = L.zeta i + 3 * L.ti i + 2 + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by omega), hXe,
      show L.zeta i + 3 * L.ti i + 2 - (L.zeta i - 1) = 3 * L.ti i + 3 by omega,
      List.getElem?_eraseIdx_of_lt (by omega)]
  -- `<b_i> OP_PICK OP_SHA1 OP_EQUALVERIFY`: `SHA1(Σ_i)` is the item taken
  have hrun := run_numOp_some hrun
  obtain ⟨_, h5, hrun⟩ := run_cons_some hrun
  rw [step_pick_numOp (by omega), hpk] at h5
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h5
  obtain ⟨_, h6, hrun⟩ := run_cons_some hrun
  simp only [step, Option.some.injEq] at h6
  subst h6
  obtain ⟨_, h7, hrun⟩ := run_cons_some hrun
  simp only [step] at h7
  split_ifs at h7 with heq
  simp only [Option.some.injEq] at h7
  subst h7
  -- `0 <b_i> OP_PICK`: the empty item and a copy of `Σ_i`
  have hrun := run_numOp_some (run_step_eq rfl hrun)
  obtain ⟨_, h8, hrun⟩ := run_cons_some hrun
  rw [step_pick_numOp (by omega), hpk, hσ] at h8
  simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h8
  subst h8
  have hs1 := (Option.some.inj hrun).symm
  have hσg : fld (L.grp w i) (3 * L.ti i + 3) = σ := hfld _ _ (by omega) hσ
  have hmm : min (num (fld (L.grp w i) (3 * L.ti i + 4))) (L.cl i) = v.toNat := by
    rw [hfld _ _ (by omega) hmi]
    simp only [num, hz, Option.getD_some]
    omega
  have h20 : (L.val p J x).val.length = 20 := by
    rw [heq]
    exact length_read_of_ne (by decide) _
  rcases region_get hx with ⟨e, he, rfl | rfl⟩ | rfl | ⟨hlt', e, rfl, hje⟩
  · -- a list commitment: the alias pair
    have ht : L.target w st i = .alias e := by simp only [target, hmm, hx]
    simp only [ht]
    exact ⟨he, by rw [hσg]; exact heq.symm⟩
  · -- a dummy has no 20 bytes
    exact absurd h20 (hJ e)
  · -- nor has the floor
    exact absurd (floorB_length.symm.trans h20) (by decide)
  · -- a scalar commitment of vectors 1 to `i`
    have ht : L.target w st i = .scalar (v.toNat - (auxTags L.K st.u).length - 1) e := by
      simp only [target, hmm, hx]
    simp only [ht]
    obtain ⟨j, hj⟩ : ∃ j, v.toNat - (auxTags L.K st.u).length - 1 = j := ⟨_, rfl⟩
    rw [hj] at hje ⊢
    have hjl : j < l1.length := by omega
    have hl1j : l1[j]? = some e := by rwa [hsc, List.getElem?_append_left hjl] at hje
    have h1 : L.off 1 ≤ L.off (i + 1) := off_mono L (by omega)
    have h2 : L.off (i + 1) ≤ L.off (i + 1 + 1) := off_mono L (by omega)
    have h3 : L.off (i + 1 + 1) ≤ L.off 4 := by
      rcases Nat.lt_or_ge (i + 1 + 1) 5 with h | h
      · exact off_mono L (by omega)
      · rw [show i + 1 + 1 = 4 + 1 by omega, off_succ]
        simp [Ni]
    have hr : (region L.K st.u st.sc).eraseIdx v.toNat = region L.K st.u (st.sc.eraseIdx j) := by
      unfold region
      rw [List.eraseIdx_append_of_length_le (by omega),
        show v.toNat - (auxTags L.K st.u).length = j + 1 by omega, List.eraseIdx_cons_succ,
        List.eraseIdx_map]
    have hXe' : (L.Xof p J st.u st.sc p0 (L.retOf w i)).eraseIdx v.toNat =
        L.Xof p J st.u (st.sc.eraseIdx j) p0 (L.retOf w i) := by
      have hm1 : v.toNat < ((region L.K st.u st.sc).map (L.val p J)).length := by
        rw [List.length_map]; exact hmR
      unfold Xof
      rw [List.eraseIdx_append_of_lt_length (by rw [List.length_append]; omega),
        List.eraseIdx_append_of_lt_length hm1, List.eraseIdx_map, hr]
    have hgt : (L.grp w i).take (3 * L.ti i + 4) = (L.rest w i).take (3 * L.ti i + 4) := by
      unfold grp rest
      rw [List.take_take, Nat.min_eq_left (by omega)]
    refine ⟨hje, hsub.subset (List.mem_of_getElem? hl1j),
      ⟨l1.eraseIdx j ++ L.vecs (i + 1) (i + 1 + 1), ?_, ?_, ?_⟩, by rw [hσg]; exact heq.symm, ?_⟩
    · rw [hsc, List.eraseIdx_append_of_lt_length hjl, List.append_assoc, vecs_append L h2 h3]
    · rw [← vecs_append L h1 h2]
      exact ((List.eraseIdx_sublist l1 j).trans hsub).append (List.Sublist.refl _)
    · rw [List.length_append, List.length_eraseIdx_of_lt hjl, hl1]
      simp only [vecs, List.length_map, List.length_range]
      omega
    · rw [hs1, hσg, hXe', hgt, rest_split L hi1,
        List.eraseIdx_eq_take_drop_succ (L.rest w i), List.append_assoc]

end Legacy

end Introspection.PQSB.Script
