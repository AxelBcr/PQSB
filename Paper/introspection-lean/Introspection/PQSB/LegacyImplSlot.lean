import Introspection.PQSB.LegacyImplAdj
import Introspection.PQSB.LegacyImplScalar
import Introspection.PQSB.LegacyImplSelect
import Introspection.PQSB.LegacyImplSteps
import Introspection.PQSB.LegacyImplMultisig

/-! One slot of the PQSB-legacy lock (paper, `lem:impl`, the induction step over slots).

    * `list_run`: the `t_i` selectors from the stack after the scalar check end in one of the
      three states: `Honest t_i` (every selector took a dummy below its commitment, at the
      position its index names), `Doom t_i` (a non-DER item in the top `t_i + 1`), or
      `Shift t_i` (exactly one witness item from below `Λ`; `r ≤ 1` at `k = t_i` from
      `k + r ≤ t_i + 1`).
    * `slot_run`: from the stack at the start of slot `i`, an execution of its block that does
      not fail checks `SlotOK` (alias pair, or the ordinary case) and leaves the stack at the
      start of slot `i + 1`: the dummies taken leave the list, the scalar entry leaves `sc`,
      `B_i, A_i, T_i, Σ_i` join the retained items (`RetOK`: `B_i, A_i` keys and `T_i, Σ_i`
      strict DER by `CoreSig` on the multisig, `|T_i| = D_i ∉ {20}`, `D_i > 4`).

    Plan of the proofs (second wave, after the slices R1-R5). `list_run`: induction on the
    selectors with `sel_run` and `honest_step`, `doom_step`, `shift_step`; the honest start is
    `Honest 0` (`g = g.take t ++ (g.drop t).take t ++ g.drop (2t)`). `slot_run`: `run_append`
    on `repC i`, `scalar_run` (with `xof_length`), `list_run` with `adj_prop`, then
    `ms_honest`, `ms_doom` (`t_i + 2 ≤ ζ_i`), `ms_shift`. -/
namespace Introspection.PQSB.Script
open Impl

namespace Legacy
variable (L : Legacy)

private theorem slot_fld_take {l : Stack} {n m : ℕ} (h : m < n) : fld (l.take n) m = fld l m := by
  simp [fld, List.getD_eq_getElem?_getD, h]

/-- Items `2t` to `3t + 3` of a group of `3t + 5`: the keys, then `B, A, T, Σ`. -/
private theorem slot_drop_take {l : Stack} {t : ℕ} (hl : l.length = 3 * t + 5) :
    (l.take (3 * t + 4)).drop (2 * t) = (l.drop (2 * t)).take t ++
      [fld l (3 * t), fld l (3 * t + 1), fld l (3 * t + 2), fld l (3 * t + 3)] := by
  have hf : ∀ k, k < l.length → l[k]? = some (fld l k) := fun k hk => by
    simp [fld, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hpl : ((l.drop (2 * t)).take t).length = t := by
    simp only [List.length_take, List.length_drop, hl]
    omega
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_drop, List.getElem?_take]
  by_cases h1 : n < t
  · rw [ite_eq_left (show 2 * t + n < 3 * t + 4 by omega),
      List.getElem?_append_left (by rw [hpl]; exact h1), List.getElem?_take, ite_eq_left h1,
      List.getElem?_drop]
  · obtain ⟨m, rfl⟩ : ∃ m, n = t + m := ⟨n - t, by omega⟩
    rw [List.getElem?_append_right (by rw [hpl]; omega), hpl, Nat.add_sub_cancel_left]
    by_cases h2 : m < 4
    · rw [ite_eq_left (show 2 * t + (t + m) < 3 * t + 4 by omega),
        show 2 * t + (t + m) = 3 * t + m by omega, hf _ (by omega)]
      interval_cases m <;> rfl
    · rw [ite_eq_right (show ¬ 2 * t + (t + m) < 3 * t + 4 by omega), List.getElem?_eq_none
        (by simp only [List.length_cons, List.length_nil]; omega)]

/-- The retained items after a slot: `B` and `A` are keys, `|T| ∉ {20}`, `|T| > 4`, `Σ` is
    strict DER. -/
private theorem slot_retOK_append {ret : Stack} {b a T sg : Bytes} (h : RetOK ret)
    (hb : IsPubKey b) (ha : IsPubKey a) (hT4 : 4 < T.val.length) (hT20 : T.val.length ≠ 20)
    (hsg : isStrictDer sg.val = true) : RetOK (ret ++ [b, a, T, sg]) := by
  obtain ⟨h1, h2, -, -⟩ := h
  have nd : ∀ {k : Bytes}, IsPubKey k → isStrictDer k.val = false := fun hk => by
    cases hd : isStrictDer _ with
    | false => rfl
    | true => exact absurd hk (not_pubKey_of_der hd)
  have ha20 : a.val.length ≠ 20 := by rcases ha.length with h | h <;> omega
  refine ⟨fun k hk hder => ?_, fun x hx => ?_, by simpa using hsg, ?_⟩
  · have hk' : k + 1 < ret.length + 4 := by simpa using hk
    by_cases hlt : k + 1 < ret.length
    · rw [List.getElem_append_left hlt] at hder
      rw [List.getElem_append_left (by omega)]
      exact h1 k hlt hder
    · have e1 := List.getElem?_eq_getElem hk
      have e0 := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk)
      generalize (ret ++ [b, a, T, sg])[k + 1] = x at e1 hder
      generalize (ret ++ [b, a, T, sg])[k] = y at e0 ⊢
      rw [List.getElem?_append_right (by omega)] at e1
      obtain hm | hm | hm | hm : k + 1 - ret.length = 0 ∨ k + 1 - ret.length = 1 ∨
          k + 1 - ret.length = 2 ∨ k + 1 - ret.length = 3 := by omega
      · rw [hm] at e1
        simp only [List.getElem?_cons_zero, Option.some.injEq] at e1
        subst e1
        rw [nd hb] at hder
        cases hder
      · rw [hm] at e1
        simp at e1
        subst e1
        rw [nd ha] at hder
        cases hder
      · rw [List.getElem?_append_right (by omega), show k - ret.length = 1 by omega] at e0
        simp at e0
        subst e0
        exact ha20
      · rw [List.getElem?_append_right (by omega), show k - ret.length = 2 by omega] at e0
        simp at e0
        subst e0
        exact hT20
  · cases ret with
    | nil => simp at hx; subst hx; exact nd hb
    | cons r rs => simp at hx; subst hx; exact h2 _ rfl
  · have e : (ret ++ [b, a, T, sg]).length - 2 = ret.length + 2 := by simp
    rw [e]
    simpa [fld, List.getD_eq_getElem?_getD, List.getElem?_append_right] using hT4

private theorem slot_G_succ {i : ℕ} (hi : 1 ≤ i) : L.G (i + 1) = L.G i + L.ti i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [Legacy.G, List.range_succ]

private theorem slot_retOf_succ (w : Stack) {i : ℕ} (hi : 1 ≤ i) :
    L.retOf w (i + 1) = L.retOf w i ++ L.kept w i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [Legacy.retOf, List.range_succ]

/-- `Λ`, the last retained item, is the last item of the stack above the groups. -/
private theorem slot_getLastD {Zs : Stack} {σ : Bytes} {u sc : List ℕ} {p0 ret : Stack}
    {p : Fin (L.S + L.K) → Bytes} {J : Fin L.K → Bytes}
    (h : isStrictDer (ret.getLastD empty).val = true) :
    isStrictDer ((Zs ++ σ :: empty :: L.Xof p J u sc p0 ret).getLastD empty).val = true := by
  rcases List.eq_nil_or_concat ret with rfl | ⟨r, x, rfl⟩
  · have := der_length h
    simp [empty] at this
  · have e : Zs ++ σ :: empty :: L.Xof p J u sc p0 (r.concat x) =
        (Zs ++ σ :: empty :: ((region L.K u sc).map (L.val p J) ++ p0 ++ r)) ++ [x] := by
      simp [Legacy.Xof]
    rw [e, List.getLastD_concat]
    simpa using h

/-- The numbers of slot `i` (1 to 3) of a layout with `L.Ok`. -/
private theorem slot_nums (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    L.G i + L.ti i ≤ L.K ∧ L.grpStart i + (3 * L.ti i + 5) ≤ L.items := by
  have h := hL.t_le
  unfold Legacy.tsum at h
  have e1 : L.ti 1 = L.t 0 := rfl
  have e2 : L.ti 2 = L.t 1 := rfl
  have e3 : L.ti 3 = L.t 2 := rfl
  interval_cases i <;>
    simp [Legacy.G, Legacy.grpStart, Legacy.items, List.range_succ, e1, e2, e3] <;> omega

/-- The selectors of slot `i` end honest, doomed or shifted. -/
theorem list_run (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) {i : ℕ} {u sc : List ℕ}
    {p0 ret g R : Stack} {σ : Bytes} (hadj : L.AdjProp p J sc p0 ret) (hret : RetOK ret)
    (hζ : (L.Xof p J u sc p0 ret).length + 1 = L.zeta i) (hζt : L.ti i + 1 ≤ L.zeta i)
    (hg : g.length = 3 * L.ti i + 4) (hsmall : L.zeta i + 2 * L.ti i + 1 < 256 ^ 3)
    {env : Env} {pc : ℕ} {s2 : Stack}
    (hrun : run env pc (listOpsG (L.zeta i) (L.ti i) i)
      (σ :: empty :: L.Xof p J u sc p0 ret ++ g ++ R) = some s2) :
    L.Honest p J i u sc p0 ret g R σ env.H (L.ti i) s2 ∨ Doom (L.ti i) s2 ∨
      L.Shift p J i u sc p0 ret σ (L.ti i) s2 := by
  have key : ∀ k ≤ L.ti i, ∀ s', run env pc ((List.range k).flatMap
      (selOpsG (L.zeta i) (L.ti i) i)) (σ :: empty :: L.Xof p J u sc p0 ret ++ g ++ R) =
        some s' → L.Honest p J i u sc p0 ret g R σ env.H k s' ∨ Doom k s' ∨
          L.Shift p J i u sc p0 ret σ k s' := by
    intro k
    induction k with
    | zero =>
      intro _ s' h
      simp only [List.range_zero, List.flatMap_nil, run, Option.some.injEq] at h
      subst h
      have hg2 : g.take (L.ti i) ++ ((g.drop (L.ti i)).take (L.ti i) ++
          (g.drop (2 * L.ti i) ++ R)) = g ++ R := by
        rw [← List.append_assoc ((g.drop (L.ti i)).take (L.ti i)), two_mul, ← List.drop_drop,
          List.take_append_drop, ← List.append_assoc, List.take_append_drop]
      refine Or.inl ⟨by simp [idxNums, listTake], by simp [idxNums, listTake],
        by simp [idxNums, listTake], by simp [idxNums, listTake], by simp [idxNums, listTake],
        ?_⟩
      simp only [idxNums, List.range_zero, List.map_nil, listTake, List.append_nil,
        Nat.sub_zero, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append,
        hg2]
    | succ k ih =>
      intro hk s' h
      rw [List.range_succ, List.flatMap_append, run_append] at h
      obtain ⟨sk, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      rw [List.flatMap_singleton] at h2
      have hsel := sel_run (Nat.lt_of_succ_le hk) hsmall h2
      rcases ih (by omega) sk h1 with hs | hs | hs
      · exact L.honest_step J p hadj hret hζ hg (by omega) hs hsel
      · exact Or.inr (Or.inl (L.doom_step hζt (by omega) hs hsel))
      · rcases L.shift_step J p hadj hret (by omega) hs hsel with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  exact key _ le_rfl s2 hrun

/-- An execution of slot `i`'s block that does not fail. -/
theorem slot_run (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (J : Fin L.K → Bytes)
    (p : Fin (L.S + L.K) → Bytes) (hJ : ∀ e, (L.JAt J e).val.length ≠ 20)
    (hpd : ∀ m, isStrictDer (L.pAt p m).val = false) (env : Env) (henv : CoreSig env)
    (w p0 : Stack) (st : XState) (s s' : Stack) (hinv : L.SlotInv p J w p0 st i s) (pc : ℕ)
    (hrun : run env pc (L.repC i) s = some s') :
    L.SlotOK p J env w i pc st fun st' => L.SlotInv p J w p0 st' (i + 1) s' := by
  have hlen := L.xof_length hL J p w p0 st hi1 (by omega) s hinv
  rw [repC, run_append, run_append] at hrun
  obtain ⟨s2, h12, h3⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h12
  have hsr := L.scalar_run hL hi1 hi3 J p hJ w p0 st s s1 hinv hlen env pc h1
  obtain ⟨-, hwl, hnd, huK, hulen, -, hp0l, hp0, hret⟩ := hinv
  obtain ⟨hGt, hst⟩ := slot_nums L hL hi1 hi3
  have hgrp : (L.grp w i).length = 3 * L.ti i + 5 := by
    simp only [Legacy.grp, List.length_take, List.length_drop, hwl]
    omega
  have hz : L.zeta i = 2 * L.K + L.S + 2 + 3 * (i - 1) - L.G i := rfl
  have hSK := hL.SK
  have h256 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
  have hsm : L.zeta i + L.ti i + 4 < 256 ^ 3 := by rw [h256]; omega
  obtain ⟨hD4, hD20, hD520⟩ : 4 < L.Di i ∧ L.Di i ≠ 20 ∧ L.Di i ≤ 520 := by
    rw [Legacy.Di, dite_eq_left (show i < 4 by omega)]
    exact ⟨hL.D_gt _, hL.D_ne _, hL.D_le _⟩
  unfold SlotOK
  cases htg : L.target w st i with
  | «alias» e => rw [htg] at hsr; exact hsr
  | junk => rw [htg] at hsr; exact hsr.elim
  | scalar j e =>
    rw [htg] at hsr
    obtain ⟨hj, hev, hsc', hsha, hs1⟩ := hsr
    obtain ⟨hjlt, -⟩ := List.getElem?_eq_some_iff.mp hj
    have hζ : (L.Xof p J st.u (st.sc.eraseIdx j) p0 (L.retOf w i)).length + 1 = L.zeta i := by
      rw [← hlen]
      simp only [Legacy.Xof, region, List.length_append, List.length_map, List.length_cons,
        List.length_eraseIdx_of_lt hjlt]
      omega
    rw [hs1] at h2
    have hl := L.list_run J p (u := st.u) (sc := st.sc.eraseIdx j) (p0 := p0)
      (ret := L.retOf w i) (g := (L.grp w i).take (3 * L.ti i + 4)) (R := L.rest w (i + 1))
      (σ := fld (L.grp w i) (3 * L.ti i + 3)) (L.adj_prop J p hpd _ p0 _ hp0 hret) hret hζ
      (by omega) (by simp only [List.length_take, hgrp]; omega) (by rw [h256]; omega)
      (by simpa only [List.cons_append, List.append_assoc] using h2)
    rcases hl with hH | hD | hS
    · have hidx : idxNums ((L.grp w i).take (3 * L.ti i + 4)) (L.ti i) (L.ti i) =
          idxNums (L.grp w i) (L.ti i) (L.ti i) := by
        simp (disch := omega) only [idxNums, slot_fld_take]
      have hesd : listTake L.K st.u 0 (idxNums (L.grp w i) (L.ti i) (L.ti i)) = L.es w st i :=
        rfl
      obtain ⟨hlen_es, hes, hnd_es, hopen, hxl, hs2⟩ := hH
      rw [hidx, hesd] at hlen_es hes hnd_es hopen hxl hs2
      simp (disch := omega) only [slot_fld_take] at hopen
      rw [Nat.sub_self, List.take_zero, List.take_zero, slot_drop_take hgrp] at hs2
      have hs2' : s2 = (L.es w st i).reverse.map (L.JAt J) ++
          fld (L.grp w i) (3 * L.ti i + 3) :: empty ::
          L.Xof p J (st.u ++ L.es w st i) (st.sc.eraseIdx j) p0 (L.retOf w i) ++
          ((L.grp w i).drop (2 * L.ti i)).take (L.ti i) ++
          fld (L.grp w i) (3 * L.ti i) :: fld (L.grp w i) (3 * L.ti i + 1) ::
          fld (L.grp w i) (3 * L.ti i + 2) :: fld (L.grp w i) (3 * L.ti i + 3) ::
          L.rest w (i + 1) := by
        rw [hs2]
        simp
      rw [hs2'] at h3
      obtain ⟨hms, hTlen, hs'⟩ := ms_honest hsm hD520 _ _ _ _ _ _ _ _ _
        (by simp [hlen_es]) (by omega)
        (by simp only [List.length_take, List.length_drop, hgrp]; omega) h3
      obtain ⟨hsigs, hkeys⟩ := henv.ms _ _ _
        (by simp only [List.length_append, List.length_cons, List.length_map,
          List.length_reverse, List.length_take, List.length_drop, List.length_nil, hlen_es,
          hgrp]; omega) hms
      have hSg := hsigs (fld (L.grp w i) (3 * L.ti i + 3)) (by simp)
      have hB := hkeys (fld (L.grp w i) (3 * L.ti i)) (by simp)
      have hA := hkeys (fld (L.grp w i) (3 * L.ti i + 1)) (by simp)
      have hnext : L.next w st i = ⟨st.u ++ L.es w st i, st.sc.eraseIdx j⟩ := by
        unfold next
        rw [htg]
      show L.OrdOK p J env w st i pc e ∧ L.SlotInv p J w p0 (L.next w st i) (i + 1) s'
      rw [hnext]
      refine ⟨⟨hev, hsha, hlen_es, hes, hnd_es, hopen, hTlen, ?_⟩, ?_⟩
      · convert hms using 2
        simp only [Legacy.repC, List.length_append]
        omega
      · refine ⟨?_, hwl, ?_, ?_, ?_, hsc', hp0l, hp0, ?_⟩
        · rw [hs', slot_retOf_succ L w hi1]
          simp [Legacy.Xof, Legacy.kept]
        · rw [List.nodup_append]
          exact ⟨hnd, hnd_es, fun a ha b hb hab => (hes b hb).2 (hab ▸ ha)⟩
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          exacts [huK x h, (hes x h).1]
        · rw [List.length_append, hulen, hlen_es, slot_G_succ L hi1]
        · rw [slot_retOf_succ L w hi1]
          exact slot_retOK_append hret hB hA (by omega) (by omega) hSg
    · exact (ms_doom henv (by omega) hsm hD520 hD h3).elim
    · obtain ⟨Zs, es', r, Bl, hr1, hrk, hkr, -, -, hAlen, hs2⟩ := hS
      rw [hs2] at h3
      exact (ms_shift henv (by omega) hsm hD520 _ Bl (by omega) (slot_getLastD L hret.2.2.1)
        h3).elim

end Legacy

end Introspection.PQSB.Script
