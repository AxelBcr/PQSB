import Introspection.Compose.GammaFillItems

/-! The witness of the PQSB-legacy signer and its extraction, step 2: the list entries, the
    layout and the states of the extraction (`fU_succ`, `fE_nodup`). Used by `GammaFill.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ
namespace GammaFill

section fill
variable (L : Script.Legacy)

/-! ### The list entries and the region -/

private theorem com_mem_auxTags {K x : ℕ} (u : List ℕ) (hx : x < K) :
    Script.Impl.Item.com x ∈ Script.Impl.auxTags K u := by
  simp only [Script.Impl.auxTags, List.mem_flatMap, List.mem_range]
  exact ⟨x, hx, List.mem_cons_self⟩

theorem sc_not_mem_auxTags (K e : ℕ) (u : List ℕ) :
    Script.Impl.Item.sc e ∉ Script.Impl.auxTags K u := by
  intro h
  simp only [Script.Impl.auxTags, List.mem_flatMap, List.mem_cons] at h
  obtain ⟨a, -, h | h⟩ := h
  · cases h
  · split_ifs at h <;> simp at h

theorem auxTags_le (K : ℕ) (u : List ℕ) : (Script.Impl.auxTags K u).length ≤ 2 * K := by
  have := Script.Legacy.length_auxTags_add K u
  omega

private theorem entryAt_idxOf {K x : ℕ} (u : List ℕ) (hx : x < K) :
    Script.Impl.entryAt K u ((Script.Impl.auxTags K u).idxOf (.com x)) = x := by
  have hlt := List.idxOf_lt_length_of_mem (com_mem_auxTags u hx)
  have h1 : (Script.Impl.auxTags K u)[(Script.Impl.auxTags K u).idxOf (.com x)]? =
      some (.com x) := by
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  simp only [Script.Impl.entryAt, h1]

/-- `listTake` reads back the entries `xs` from indices that name their commitments. -/
theorem listTake_eq {K : ℕ} : ∀ (xs u : List ℕ) (k : ℕ) (ns : List ℕ),
    (∀ x ∈ xs, x < K) → ns.length = xs.length →
    (∀ m (h1 : m < ns.length) (h2 : m < xs.length), ns[m] =
      k + m + 3 + (Script.Impl.auxTags K (u ++ xs.take m)).idxOf (.com xs[m])) →
    Script.Impl.listTake K u k ns = xs
  | [], _, _, [], _, _, _ => rfl
  | [], _, _, _ :: _, _, h, _ => by simp at h
  | _ :: _, _, _, [], _, h, _ => by simp at h
  | x :: xs, u, k, n :: ns, hx, hl, hn => by
    have h0 := hn 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.append_nil, Nat.add_zero] at h0
    have hn0 : n - k - 3 = (Script.Impl.auxTags K u).idxOf (.com x) := by omega
    have he : Script.Impl.entryAt K u (n - k - 3) = x := by
      rw [hn0]
      exact entryAt_idxOf u (hx x List.mem_cons_self)
    simp only [Script.Impl.listTake, he]
    congr 1
    refine listTake_eq xs (u ++ [x]) (k + 1) ns (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (by simpa using hl) fun m h1 h2 => ?_
    have := hn (m + 1) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_succ, List.take_succ_cons, List.append_assoc,
      List.singleton_append] at this ⊢
    rw [this]
    omega

theorem idxOf_map_sc (l : List ℕ) (e : ℕ) :
    (l.map Script.Impl.Item.sc).idxOf (.sc e) = l.idxOf e := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.idxOf_cons, ih]

/-! ### The layout -/

theorem vecs_nodup (a b : ℕ) : (L.vecs a b).Nodup :=
  List.Nodup.map (add_right_injective (L.off a)) List.nodup_range

theorem off_one : L.off 1 = L.Ni 0 := by
  have a1 : L.off 1 = L.off 0 + L.Ni 0 := L.off_succ 0
  have a0 : L.off 0 = 0 := rfl
  omega

theorem off_four : L.off 4 = L.S := by
  have a1 : L.off 1 = L.off 0 + L.Ni 0 := L.off_succ 0
  have a2 : L.off 2 = L.off 1 + L.Ni 1 := L.off_succ 1
  have a3 : L.off 3 = L.off 2 + L.Ni 2 := L.off_succ 2
  have a4 : L.off 4 = L.off 3 + L.Ni 3 := L.off_succ 3
  have a0 : L.off 0 = 0 := rfl
  have aS : L.S = L.Ni 0 + L.Ni 1 + L.Ni 2 + L.Ni 3 := rfl
  omega

theorem ti_le (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : L.ti i ≤ L.K := by
  have h := hL.t_le
  have e1 : L.ti 1 = L.t 0 := rfl
  have e2 : L.ti 2 = L.t 1 := rfl
  have e3 : L.ti 3 = L.t 2 := rfl
  unfold Script.Legacy.tsum at h
  interval_cases i <;> omega

/-! ### The states of the extraction -/

theorem fU_succ (sel : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    fU L sel (i + 1) = fU L sel i ++ fXs L sel i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [fU, List.range_succ]

theorem fE_succ (sel : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    fE L sel (i + 1) = fE L sel i ++ [sel (fPos L i)] := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [fE, List.range_succ]

theorem fU_length (sel : ℕ → ℕ) (i : ℕ) : (fU L sel i).length = L.G i := by
  simp [fU, fXs, Script.Legacy.G, Function.comp_def]

theorem fXs_lt (sel : ℕ → ℕ)
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) : ∀ x ∈ fXs L sel a, x < L.K := by
  intro x hx'
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx'
  exact (hx a m ha1 ha3 (List.mem_range.mp hm)).2

theorem fU_lt (sel : ℕ → ℕ)
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    {i : ℕ} (hi : i ≤ 4) : ∀ x ∈ fU L sel i, x < L.K := by
  intro x hx'
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp ha
  exact fXs_lt L sel hx (by omega) (by omega) x hxl

theorem fE_mem (sel : ℕ → ℕ) {i x : ℕ}
    (hsc : ∀ a, 1 ≤ a → a ≤ i → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hx : x ∈ fE L sel i) : ∃ a, 1 ≤ a ∧ a + 1 ≤ i ∧ L.off a ≤ x ∧ x < L.off (a + 1) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at ha
  exact ⟨a + 1, by omega, by omega, (mem_vecs L).mp (hsc (a + 1) (by omega) (by omega))⟩

theorem fE_nodup (sel : ℕ → ℕ) {i : ℕ}
    (hsc : ∀ a, 1 ≤ a → a ≤ i → sel (fPos L a) ∈ L.vecs a (a + 1)) : (fE L sel i).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
  have hab' : sel (fPos L (a + 1)) = sel (fPos L (b + 1)) := hab
  rw [List.mem_range] at ha hb
  have h1 := (mem_vecs L).mp (hsc (a + 1) (by omega) (by omega))
  have h2 := (mem_vecs L).mp (hsc (b + 1) (by omega) (by omega))
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := L.off_mono (show a + 1 + 1 ≤ b + 1 by omega)
    omega
  · have := L.off_mono (show b + 1 + 1 ≤ a + 1 by omega)
    omega

end fill
end GammaFill
end Introspection.PQSB
