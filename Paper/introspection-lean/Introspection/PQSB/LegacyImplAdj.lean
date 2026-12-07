import Introspection.PQSB.LegacyImplBasic

/-! The stack above the witness groups: which item a selector can take, and its length.

    * `adj_prop`: a strict DER item just below a 20-byte item, in the region, `p0` and the
      retained items, is a dummy `J_e` below its commitment `C_e`. Commitments, the floor and
      `p0` are not strict DER (`hpd`, `hp0`, `floorB` has one byte); in the list a dummy follows
      its own commitment (`auxTags`); in the retained items `RetOK` excludes it. Taking `J_e`
      out of `auxTags K u` gives `auxTags K (u ++ [e])` (`e ∉ u`).
    * `xof_length`: at the start of slot `i` the stack above the groups has `ζ_i` items
      (`length_auxTags`, `ScOK`, `|p0| = N_0 - 1`, `|retOf w i| = 4i - 2`). -/
namespace Introspection.PQSB.Script
open Impl

namespace Legacy
variable (L : Legacy)

/-! ### Helpers for `adj_prop` -/

private theorem adj_auxTags_succ (K : ℕ) (u : List ℕ) :
    auxTags (K + 1) u = auxTags K u ++ (.com K :: if K ∈ u then [] else [.dum K]) := by
  simp [auxTags, List.range_succ]

private theorem adj_auxTags_congr {K : ℕ} {u v : List ℕ} (h : ∀ e < K, e ∈ u ↔ e ∈ v) :
    auxTags K u = auxTags K v := by
  unfold auxTags
  refine List.flatMap_congr fun e he => ?_
  simp [h e (List.mem_range.1 he)]

/-- In the list a dummy `J_e` sits just below its commitment `C_e`, and taking it out of the
    list is taking `e` into `u`. -/
private theorem adj_auxTags_dum (K : ℕ) (u : List ℕ) : ∀ n e : ℕ,
    (auxTags K u)[n + 1]? = some (.dum e) →
    e < K ∧ e ∉ u ∧ (auxTags K u)[n]? = some (.com e) ∧
      (auxTags K u).eraseIdx (n + 1) = auxTags K (u ++ [e]) := by
  induction K with
  | zero => intro n e h; simp [auxTags] at h
  | succ K ih =>
    intro n e h
    rw [adj_auxTags_succ] at h
    by_cases hlt : n + 1 < (auxTags K u).length
    · rw [List.getElem?_append_left hlt] at h
      obtain ⟨he, heu, hn, hdel⟩ := ih n e h
      have hK : K ∈ u ++ [e] ↔ K ∈ u := by
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | h)
          · exact h
          · exfalso; omega
        · exact Or.inl
      refine ⟨by omega, heu, ?_, ?_⟩
      · rw [adj_auxTags_succ, List.getElem?_append_left (by omega)]
        exact hn
      · rw [adj_auxTags_succ, adj_auxTags_succ, List.eraseIdx_append_of_lt_length hlt, hdel]
        simp only [hK]
    · obtain ⟨m, hm⟩ : ∃ m, n + 1 = (auxTags K u).length + m :=
        ⟨n + 1 - (auxTags K u).length, by omega⟩
      rw [hm, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h
      by_cases hKu : K ∈ u
      · simp only [hKu, ↓reduceIte] at h
        rcases m with _ | m <;> simp at h
      · simp only [hKu, ↓reduceIte] at h
        rcases m with _ | _ | m
        · simp at h
        · simp at h
          have heK : e = K := by omega
          have hn : n = (auxTags K u).length := by omega
          have hcong : ∀ e' < K, e' ∈ u ++ [K] ↔ e' ∈ u := by
            intro e' he'
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro (h | h)
              · exact h
              · exfalso; omega
            · exact Or.inl
          have hK : K ∈ u ++ [K] := by simp
          rw [heK, hn]
          refine ⟨by omega, hKu, ?_, ?_⟩
          · rw [adj_auxTags_succ, List.getElem?_append_right le_rfl, Nat.sub_self]
            simp
          · rw [adj_auxTags_succ, adj_auxTags_succ]
            simp only [hKu, hK, ↓reduceIte]
            rw [List.eraseIdx_append_of_length_le (by omega), adj_auxTags_congr hcong]
            simp
        · simp at h

private theorem adj_map_eraseIdx {α β : Type _} (f : α → β) (l : List α) (i : ℕ) :
    (l.map f).eraseIdx i = (l.eraseIdx i).map f := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp [ih]

/-- Only a dummy `J_e` can be a strict DER item of the region. -/
private theorem adj_val_der (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes)
    (hpd : ∀ m, isStrictDer (L.pAt p m).val = false) (it : Item)
    (h : isStrictDer (L.val p J it).val = true) : ∃ e, it = .dum e := by
  cases it with
  | com e =>
    have h' : isStrictDer (L.pAt p (L.S + e)).val = true := h
    simp [hpd] at h'
  | dum e => exact ⟨e, rfl⟩
  | floor =>
    have h' : isStrictDer floorB.val = true := h
    have := der_length h'
    rw [floorB_length] at this
    omega
  | sc e =>
    have h' : isStrictDer (L.pAt p e).val = true := h
    simp [hpd] at h'

/-- Behind items that are not strict DER, a strict DER item of the retained items has a
    neighbour above it that is not a 20-byte item, and is not the first of the stack. -/
private theorem adj_pre_ret {Pre ret : Stack} (hPre : ∀ x ∈ Pre, isStrictDer x.val = false)
    (hret : RetOK ret) {m : ℕ} {x : Bytes} (hx : (Pre ++ ret)[m]? = some x)
    (hd : isStrictDer x.val = true) :
    ∃ m' y, m = m' + 1 ∧ (Pre ++ ret)[m']? = some y ∧ y.val.length ≠ 20 := by
  by_cases hlt : m < Pre.length
  · rw [List.getElem?_append_left hlt] at hx
    obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    simp [hPre _ (List.getElem_mem hm)] at hd
  · obtain ⟨k, rfl⟩ : ∃ k, m = Pre.length + k := ⟨m - Pre.length, by omega⟩
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hx
    cases k with
    | zero =>
      have := hret.2.1 x (by rwa [List.head?_eq_getElem?])
      simp [this] at hd
    | succ k =>
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      refine ⟨Pre.length + k, ret[k]'(by omega), rfl, ?_, hret.1 k hk hd⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem (by omega)

/-- The adjacency of the stack above the groups. -/
theorem adj_prop (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes)
    (hpd : ∀ m, isStrictDer (L.pAt p m).val = false) (sc : List ℕ) (p0 ret : Stack)
    (hp0 : ∀ x ∈ p0, isStrictDer x.val = false) (hret : RetOK ret) :
    L.AdjProp p J sc p0 ret := by
  have hnoder : ∀ x ∈ ((Item.floor :: sc.map Item.sc).map (L.val p J)) ++ p0,
      isStrictDer x.val = false := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
      by_contra hne
      obtain ⟨e, rfl⟩ := L.adj_val_der J p hpd it (by simpa using hne)
      simp at hit
    · exact hp0 x hx
  have hX : ∀ u : List ℕ, L.Xof p J u sc p0 ret = (auxTags L.K u).map (L.val p J) ++
      (((Item.floor :: sc.map Item.sc).map (L.val p J)) ++ p0 ++ ret) := by
    intro u
    simp [Xof, region, List.append_assoc]
  intro u n hn hder h20
  have hnA : n + 1 < (auxTags L.K u).length := by
    by_contra hge
    have hx1 : ((auxTags L.K u).map (L.val p J) ++
        (((Item.floor :: sc.map Item.sc).map (L.val p J)) ++ p0 ++ ret))[n + 1]? =
        some ((L.Xof p J u sc p0 ret)[n + 1]) := by
      rw [← hX u]; exact List.getElem?_eq_getElem hn
    rw [List.getElem?_append_right (by simp only [List.length_map]; omega)] at hx1
    obtain ⟨m', y, hm, hy, hy20⟩ := adj_pre_ret hnoder hret hx1 hder
    have hxn : (L.Xof p J u sc p0 ret)[n]? = some y := by
      rw [hX u, List.getElem?_append_right (by simp only [List.length_map] at hm ⊢; omega)]
      have : n - ((auxTags L.K u).map (L.val p J)).length = m' := by
        simp only [List.length_map] at hm ⊢; omega
      rw [this]; exact hy
    rw [List.getElem?_eq_getElem (by omega)] at hxn
    exact hy20 (by rw [← Option.some.inj hxn]; exact h20)
  have hn1 : n + 1 < ((auxTags L.K u).map (L.val p J)).length := by simpa using hnA
  have hx2 : (auxTags L.K u)[n + 1]? = some ((auxTags L.K u)[n + 1]) :=
    List.getElem?_eq_getElem hnA
  have hxe : (L.Xof p J u sc p0 ret)[n + 1] = L.val p J ((auxTags L.K u)[n + 1]) := by
    have h1 : (L.Xof p J u sc p0 ret)[n + 1]? =
        some (L.val p J ((auxTags L.K u)[n + 1])) := by
      rw [hX u, List.getElem?_append_left hn1]
      simp [hx2]
    rw [List.getElem?_eq_getElem hn] at h1
    exact Option.some.inj h1
  obtain ⟨e, he⟩ := L.adj_val_der J p hpd ((auxTags L.K u)[n + 1])
    (by rw [← hxe]; exact hder)
  have hdum : (auxTags L.K u)[n + 1]? = some (.dum e) := by rw [hx2, he]
  obtain ⟨heK, heu, hcom, hdel⟩ := adj_auxTags_dum L.K u n e hdum
  refine ⟨e, heK, heu, hcom, hdum, ?_⟩
  rw [hX u, hX (u ++ [e]), List.eraseIdx_append_of_lt_length hn1, adj_map_eraseIdx, hdel]

/-! ### Helpers for `xof_length` -/

private theorem adj_retOf_length (w : Stack) (i : ℕ) :
    (L.retOf w i).length = 2 + 4 * (i - 1) := by
  have hk : ∀ a, (L.kept w a).length = 4 := fun _ => rfl
  have h : ∀ m, ((List.range m).flatMap fun a => L.kept w (a + 1)).length = 4 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp [List.range_succ, ih, hk]
      omega
  simp [retOf, h]
  omega

/-- `N_0 + ... + N_i` against the first scalar entries of the vectors, for `1 ≤ i ≤ 4`. -/
private theorem adj_off (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    L.Ni 0 + (i - 1) ≤ L.off (i + 1) ∧ L.off (i + 1) ≤ L.off 4 ∧ L.off 4 = L.S := by
  have hNi : ∀ j (hj : j < 4), 0 < L.Ni j := fun j hj => by
    have := hL.N_pos ⟨j, hj⟩
    simpa [Ni, hj] using this
  have h1 := hNi 1 (by norm_num)
  have h2 := hNi 2 (by norm_num)
  have h3 := hNi 3 (by norm_num)
  have h4 : L.Ni 4 = 0 := by simp [Ni]
  have hS : L.S = L.Ni 0 + L.Ni 1 + L.Ni 2 + L.Ni 3 := rfl
  interval_cases i <;> simp [off, List.range_succ] <;> omega

/-- At the start of slot `i` (1 to 4) the stack above the groups has `ζ_i` items. -/
theorem xof_length (hL : L.Ok) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes)
    (w p0 : Stack) (st : XState) {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) (s : Stack)
    (hinv : L.SlotInv p J w p0 st i s) :
    (L.Xof p J st.u st.sc p0 (L.retOf w i)).length = L.zeta i := by
  obtain ⟨-, -, hnd, hbd, hulen, ⟨l1, hsc, -, hl1⟩, hp0len, -, -⟩ := hinv
  have hule : st.u.length ≤ L.K := by
    simpa using (hnd.subperm fun e he => List.mem_range.2 (hbd e he)).length_le
  have hN0 : 0 < L.Ni 0 := by
    have := hL.N_pos 0
    simpa [Ni] using this
  have hoff := L.adj_off hL hi1 hi4
  have hX : (L.Xof p J st.u st.sc p0 (L.retOf w i)).length =
      (auxTags L.K st.u).length + 1 + st.sc.length + p0.length + (L.retOf w i).length := by
    simp [Xof, region]
    omega
  have hsc' : st.sc.length = l1.length + (L.vecs (i + 1) 4).length := by
    rw [hsc, List.length_append]
  have hvecs : (L.vecs (i + 1) 4).length = L.off 4 - L.off (i + 1) := by simp [vecs]
  have hz : L.zeta i = 2 * L.K + L.S + 2 + 3 * (i - 1) - L.G i := rfl
  rw [hX, length_auxTags hnd hbd, L.adj_retOf_length w i, hz]
  omega

end Legacy

end Introspection.PQSB.Script
