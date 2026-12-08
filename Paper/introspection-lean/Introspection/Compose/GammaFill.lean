import Introspection.Compose.GammaHit

/-! The witness of the PQSB-legacy signer and its extraction (slice GF).

    `legSelOfPick_shape`: a selection of the scalars `e_i` of vector `i` and pairwise disjoint
    subsets of sizes `t_i` has the shape of the paper (`LegacyShape`). `legacyFill_read`: the
    extraction of Lemma impl reads back the selection and the components from the witness
    `legacyFill` (as `segwitFill_read` for PQSB-segwit). `legacySel_shape`: the signer's
    selections have that shape. Proved here from these: the signer carries the honest base
    signature (`legacySearch_sign`, the hypothesis `hs` of `legacy_lock_in_flight_ecdsa`) and
    its released selections have the shape (`legacySearch_shape`, the hypothesis `hsearch`);
    `legacyConG` is Construction 2 with this signer.

    Proof plan. `legSelOfPick_shape`: take `xs j` the sorted list of `X j`
    (`Finset.sort_nodup`, `Finset.length_sort`, `Finset.mem_sort`); the flattened list is
    nodup by disjointness (`List.nodup_flatMap`). `legacyFill_read`: unfold `Legacy.implExt`,
    `op0`, `certList`, `slotList`: slot 0's index is item 5 (`j0 = min e_0 (N_0 - 1) = e_0`); the
    group of slot `i` starts at `grpStart i` and has `3 t_i + 5` items; `decode (encode m) = m`
    for `m < 256^3` (`decode_encode_nat`; positions are below `2K + S + 1 ≤ 801`). The states of
    the extraction are `⟨u i, sc i⟩` of `legacyFill` (`st1`; `next`: `eraseIdx` of the index of
    `e_i` is `filter (≠ e_i)` on the nodup `vecs 1 4`). `target` finds `.sc e_i` at `mi i`
    (`List.idxOf`, `mi i ≤ cl i` because `e_i ∈ vecs i (i + 1)` and the earlier scalars are
    before it), and `es` is `xs i` (`listTake`: the `k`-th index is `k + 3` plus the position
    of `.com x_k` in `auxTags K (u ++ xs.take k)`, which `entryAt` reads back). The components
    are in the order of `legacySelOf` (slot `i`'s scalar at `i + G_i`). `legacySel_shape`:
    `legHit_mem`, `legCand` (sizes `t_i`, disjoint from the earlier subsets), the scalars
    `off i + j` with `j < N_i` are in `vecs i (i + 1)`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

/-! ## The witness `legacyFill` read item by item -/

section fill
variable (L : Script.Legacy)

/-- The component of slot `i`'s scalar in `legacyFill`. -/
private def fPos (i : ℕ) : ℕ := i + L.G i

/-- The list entries of slot `i` in `legacyFill`. -/
private def fXs (sel : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range (L.ti i)).map fun k => sel (fPos L i + 1 + k) - L.S

/-- The list entries of the slots before `i`. -/
private def fU (sel : ℕ → ℕ) (i : ℕ) : List ℕ :=
  ((List.range (i - 1)).map fun a => fXs L sel (a + 1)).flatten

/-- The scalar entries of the slots before `i`. -/
private def fE (sel : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range (i - 1)).map fun a => sel (fPos L (a + 1))

/-- The scalar entries of vectors 1 to 3 that the slots before `i` did not take. -/
private def fSc (sel : ℕ → ℕ) (i : ℕ) : List ℕ := (L.vecs 1 4).filter fun x => x ∉ fE L sel i

private def fMi (sel : ℕ → ℕ) (i : ℕ) : ℕ :=
  (Script.Impl.region L.K (fU L sel i) (fSc L sel i)).idxOf (.sc (sel (fPos L i)))

private def fIdx (sel : ℕ → ℕ) (i k : ℕ) : ℕ :=
  k + 3 + (Script.Impl.auxTags L.K (fU L sel i ++ (fXs L sel i).take k)).idxOf
    (.com ((fXs L sel i).getD k 0))

private def fGrp (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes) (i : ℕ) :
    Script.Stack :=
  ((List.range (L.ti i)).reverse.map fun k => Script.encode ((fIdx L sel i k : ℕ) : ℤ)) ++
    ((List.range (L.ti i)).reverse.map fun k => sig (fPos L i + 1 + k)) ++
    ((List.range (L.ti i)).reverse.map fun k => it i (3 + k)) ++
    [it i 1, it i 0, it i 2, sig (fPos L i), Script.encode ((fMi L sel i : ℕ) : ℤ)]

private def fStack (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes) : Script.Stack :=
  [it 0 0, it 0 2, it 0 1, sig 0, Script.encode ((sel 0 : ℕ) : ℤ)] ++ fGrp L it sel sig 1 ++
    fGrp L it sel sig 2 ++ fGrp L it sel sig 3

/-- The entry of component `c` of `n`. -/
private def fsel (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (c : ℕ) : ℕ :=
  (((List.ofFn n).getD c (n ⟨0, by omega⟩)).1 : ℕ)

/-- The depth of component `c` of `n`. -/
private def fdep (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (c : ℕ) : ℕ :=
  ((List.ofFn n).getD c (n ⟨0, by omega⟩)).2

private def fsig (σ : Fin (4 + L.tsum) → Bytes) (c : ℕ) : Bytes :=
  (List.ofFn σ).getD c Script.empty

private theorem legacyFill_eq (gate : LegGate L) (p : Fin (L.S + L.K) → Bytes)
    (w : LegacyDigests L.K) (n : Fin (4 + L.tsum) → Sel (L.S + L.K))
    (σ : Fin (4 + L.tsum) → Bytes) :
    legacyFill L gate p w n σ = fStack L (gate p w n σ) (fsel L n) (fsig L σ) := rfl

/-- The extraction's openings of slot `i` for `legacyFill`. -/
private def fBlk (sel : ℕ → ℕ) (sig : ℕ → Bytes) (i : ℕ) : List ((ℕ × ℕ) × Bytes) :=
  ((sel (fPos L i), 0), sig (fPos L i)) :: (List.range (L.ti i)).map fun m =>
    ((sel (fPos L i + 1 + m), i - 1), sig (fPos L i + 1 + m))

private theorem getD_of_lt {α : Type} {l : List α} {m : ℕ} (d : α) (hm : m < l.length) :
    l.getD m d = l[m] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]

private theorem getD_left {α : Type} {A B : List α} {m : ℕ} (d : α) (hm : m < A.length) :
    (A ++ B).getD m d = A.getD m d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

private theorem getD_right {α : Type} (A B : List α) (m : ℕ) (d : α) :
    (A ++ B).getD (A.length + m) d = B.getD m d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private theorem getD_right' {α : Type} (A B : List α) (m : ℕ) {c : ℕ} (d : α)
    (hc : c = A.length + m) : (A ++ B).getD c d = B.getD m d := by
  rw [hc, getD_right]

private theorem getD_revRange {α : Type} (f : ℕ → α) {t m : ℕ} (d : α) (hm : m < t) :
    ((List.range t).reverse.map f).getD m d = f (t - 1 - m) := by
  rw [getD_of_lt d (by simpa using hm)]
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]

private theorem num_encode {m : ℕ} (hm : m < 256 ^ 3) :
    Script.Impl.num (Script.encode (m : ℤ)) = m := by
  simp [Script.Impl.num, Script.decode_encode_nat hm]

/-- Items of a group `A ++ B ++ C ++ T` with `t` items in each of `A, B, C`. -/
private theorem fld_grp_T {A B C T : Script.Stack} {t : ℕ} (hA : A.length = t)
    (hB : B.length = t) (hC : C.length = t) (m : ℕ) :
    Script.Impl.fld (A ++ B ++ C ++ T) (3 * t + m) = Script.Impl.fld T m := by
  have h : 3 * t + m = (A ++ B ++ C).length + m := by simp [hA, hB, hC]; omega
  rw [Script.Impl.fld, h, getD_right]
  rfl

private theorem fld_grp_B {A B C T : Script.Stack} {t : ℕ} (hA : A.length = t)
    (hB : B.length = t) (hC : C.length = t) {m : ℕ} (hm : m < t) :
    Script.Impl.fld (A ++ B ++ C ++ T) (t + m) = Script.Impl.fld B m := by
  rw [Script.Impl.fld, getD_left _ (by simp [hA, hB, hC]; omega),
    getD_left _ (by simp [hA, hB]; omega), ← hA, getD_right]
  rfl

private theorem fld_grp_A {A B C T : Script.Stack} {t : ℕ} (hA : A.length = t)
    (hB : B.length = t) (hC : C.length = t) {m : ℕ} (hm : m < t) :
    Script.Impl.fld (A ++ B ++ C ++ T) m = Script.Impl.fld A m := by
  rw [Script.Impl.fld, getD_left _ (by simp [hA, hB, hC]; omega),
    getD_left _ (by simp [hA, hB]; omega), getD_left _ (by omega)]
  rfl

section items
variable (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)

private theorem fGrp_length (i : ℕ) : (fGrp L it sel sig i).length = 3 * L.ti i + 5 := by
  simp [fGrp]
  omega

private theorem fld_fGrp_sig (i : ℕ) :
    Script.Impl.fld (fGrp L it sel sig i) (3 * L.ti i + 3) = sig (fPos L i) :=
  fld_grp_T (by simp) (by simp) (by simp) 3

private theorem fld_fGrp_mi (i : ℕ) :
    Script.Impl.fld (fGrp L it sel sig i) (3 * L.ti i + 4) =
      Script.encode ((fMi L sel i : ℕ) : ℤ) :=
  fld_grp_T (by simp) (by simp) (by simp) 4

private theorem fld_fGrp_open {i k : ℕ} (hk : k < L.ti i) :
    Script.Impl.fld (fGrp L it sel sig i) (2 * L.ti i - 1 - k) = sig (fPos L i + 1 + k) := by
  rw [show 2 * L.ti i - 1 - k = L.ti i + (L.ti i - 1 - k) by omega,
    fGrp, fld_grp_B (by simp) (by simp) (by simp) (by omega), Script.Impl.fld,
    getD_revRange _ _ (by omega), show L.ti i - 1 - (L.ti i - 1 - k) = k by omega]

private theorem fld_fGrp_idx {i k : ℕ} (hk : k < L.ti i) :
    Script.Impl.fld (fGrp L it sel sig i) (L.ti i - 1 - k) =
      Script.encode ((fIdx L sel i k : ℕ) : ℤ) := by
  rw [fGrp, fld_grp_A (t := L.ti i) (by simp) (by simp) (by simp) (by omega), Script.Impl.fld,
    getD_revRange _ _ (by omega), show L.ti i - 1 - (L.ti i - 1 - k) = k by omega]

private theorem grp_eq {w A G R : Script.Stack} {i : ℕ} (hw : w = A ++ G ++ R)
    (hA : A.length = L.grpStart i) (hG : G.length = 3 * L.ti i + 5) : L.grp w i = G := by
  subst hw
  rw [Script.Legacy.grp, List.append_assoc, List.drop_left' hA, List.take_left' hG]

private theorem grp_fStack {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    L.grp (Script.empty :: fStack L it sel sig) i = fGrp L it sel sig i := by
  have h1 := fGrp_length L it sel sig 1
  have h2 := fGrp_length L it sel sig 2
  interval_cases i
  · exact grp_eq L (A := Script.empty :: [it 0 0, it 0 2, it 0 1, sig 0,
      Script.encode ((sel 0 : ℕ) : ℤ)]) (R := fGrp L it sel sig 2 ++ fGrp L it sel sig 3)
      (by simp [fStack]) (by simp [Script.Legacy.grpStart]) (fGrp_length L it sel sig 1)
  · exact grp_eq L (A := Script.empty :: [it 0 0, it 0 2, it 0 1, sig 0,
      Script.encode ((sel 0 : ℕ) : ℤ)] ++ fGrp L it sel sig 1) (R := fGrp L it sel sig 3)
      (by simp [fStack]) (by simp [Script.Legacy.grpStart, h1])
      (fGrp_length L it sel sig 2)
  · exact grp_eq L (A := Script.empty :: [it 0 0, it 0 2, it 0 1, sig 0,
      Script.encode ((sel 0 : ℕ) : ℤ)] ++ fGrp L it sel sig 1 ++ fGrp L it sel sig 2) (R := [])
      (by simp [fStack]) (by simp [Script.Legacy.grpStart, List.range_succ, h1, h2])
      (fGrp_length L it sel sig 3)

end items

/-! ### The list entries and the region -/

private theorem com_mem_auxTags {K x : ℕ} (u : List ℕ) (hx : x < K) :
    Script.Impl.Item.com x ∈ Script.Impl.auxTags K u := by
  simp only [Script.Impl.auxTags, List.mem_flatMap, List.mem_range]
  exact ⟨x, hx, List.mem_cons_self⟩

private theorem sc_not_mem_auxTags (K e : ℕ) (u : List ℕ) :
    Script.Impl.Item.sc e ∉ Script.Impl.auxTags K u := by
  intro h
  simp only [Script.Impl.auxTags, List.mem_flatMap, List.mem_cons] at h
  obtain ⟨a, -, h | h⟩ := h
  · cases h
  · split_ifs at h <;> simp at h

private theorem auxTags_le (K : ℕ) (u : List ℕ) : (Script.Impl.auxTags K u).length ≤ 2 * K := by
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
private theorem listTake_eq {K : ℕ} : ∀ (xs u : List ℕ) (k : ℕ) (ns : List ℕ),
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

private theorem idxOf_map_sc (l : List ℕ) (e : ℕ) :
    (l.map Script.Impl.Item.sc).idxOf (.sc e) = l.idxOf e := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.idxOf_cons, ih]

/-! ### The layout -/

private theorem vecs_nodup (a b : ℕ) : (L.vecs a b).Nodup :=
  List.Nodup.map (add_right_injective (L.off a)) List.nodup_range

private theorem off_one : L.off 1 = L.Ni 0 := by
  have a1 : L.off 1 = L.off 0 + L.Ni 0 := L.off_succ 0
  have a0 : L.off 0 = 0 := rfl
  omega

private theorem off_four : L.off 4 = L.S := by
  have a1 : L.off 1 = L.off 0 + L.Ni 0 := L.off_succ 0
  have a2 : L.off 2 = L.off 1 + L.Ni 1 := L.off_succ 1
  have a3 : L.off 3 = L.off 2 + L.Ni 2 := L.off_succ 2
  have a4 : L.off 4 = L.off 3 + L.Ni 3 := L.off_succ 3
  have a0 : L.off 0 = 0 := rfl
  have aS : L.S = L.Ni 0 + L.Ni 1 + L.Ni 2 + L.Ni 3 := rfl
  omega

private theorem ti_le (hL : L.Ok) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : L.ti i ≤ L.K := by
  have h := hL.t_le
  have e1 : L.ti 1 = L.t 0 := rfl
  have e2 : L.ti 2 = L.t 1 := rfl
  have e3 : L.ti 3 = L.t 2 := rfl
  unfold Script.Legacy.tsum at h
  interval_cases i <;> omega

/-! ### The states of the extraction -/

private theorem fU_succ (sel : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    fU L sel (i + 1) = fU L sel i ++ fXs L sel i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [fU, List.range_succ]

private theorem fE_succ (sel : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    fE L sel (i + 1) = fE L sel i ++ [sel (fPos L i)] := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [fE, List.range_succ]

private theorem fU_length (sel : ℕ → ℕ) (i : ℕ) : (fU L sel i).length = L.G i := by
  simp [fU, fXs, Script.Legacy.G, Function.comp_def]

private theorem fXs_lt (sel : ℕ → ℕ)
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) : ∀ x ∈ fXs L sel a, x < L.K := by
  intro x hx'
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx'
  exact (hx a m ha1 ha3 (List.mem_range.mp hm)).2

private theorem fU_lt (sel : ℕ → ℕ)
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    {i : ℕ} (hi : i ≤ 4) : ∀ x ∈ fU L sel i, x < L.K := by
  intro x hx'
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp ha
  exact fXs_lt L sel hx (by omega) (by omega) x hxl

private theorem fE_mem (sel : ℕ → ℕ) {i x : ℕ}
    (hsc : ∀ a, 1 ≤ a → a ≤ i → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hx : x ∈ fE L sel i) : ∃ a, 1 ≤ a ∧ a + 1 ≤ i ∧ L.off a ≤ x ∧ x < L.off (a + 1) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at ha
  exact ⟨a + 1, by omega, by omega, (mem_vecs L).mp (hsc (a + 1) (by omega) (by omega))⟩

private theorem fE_nodup (sel : ℕ → ℕ) {i : ℕ}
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

/-- Slot `i`'s scalar is among the scalars not taken, at most `off (i+1) - off 1 - i` places
    from the front. -/
private theorem idxOf_fSc (sel : ℕ → ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hsc : ∀ a, 1 ≤ a → a ≤ i → sel (fPos L a) ∈ L.vecs a (a + 1)) :
    sel (fPos L i) ∈ fSc L sel i ∧
      (fSc L sel i).idxOf (sel (fPos L i)) + i ≤ L.off (i + 1) - L.off 1 := by
  have he := (mem_vecs L).mp (hsc i hi1 le_rfl)
  have hoi := L.off_mono hi1
  have hnE : sel (fPos L i) ∉ fE L sel i := fun h => by
    obtain ⟨a, -, ha, -, h2⟩ := fE_mem L sel hsc h
    have := L.off_mono ha
    omega
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = (L.vecs 1 (i + 1)).filter fun x => x ∉ fE L sel i := ⟨_, rfl⟩
  have hsplit : fSc L sel i = l1 ++ (L.vecs (i + 1) 4).filter fun x => x ∉ fE L sel i := by
    rw [hl1, fSc, ← L.vecs_append (L.off_mono (show 1 ≤ i + 1 by omega))
      (L.off_mono (show i + 1 ≤ 4 by omega)),
      List.filter_append]
  have hel1 : sel (fPos L i) ∈ l1 := by
    rw [hl1, List.mem_filter, mem_vecs L]
    exact ⟨⟨by omega, he.2⟩, by simpa using hnE⟩
  have hsub : l1 ++ fE L sel i ⊆ L.vecs 1 (i + 1) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hl1] at hx
      exact (List.mem_filter.mp hx).1
    · obtain ⟨a, ha1, ha, h1, h2⟩ := fE_mem L sel hsc hx
      have := L.off_mono ha1
      have := L.off_mono (show a + 1 ≤ i + 1 by omega)
      rw [mem_vecs L]
      omega
  have hnd : (l1 ++ fE L sel i).Nodup := by
    refine List.nodup_append.mpr ⟨?_, fE_nodup L sel hsc, ?_⟩
    · rw [hl1]
      exact (vecs_nodup L 1 (i + 1)).filter _
    · intro a ha b hb hab
      subst hab
      rw [hl1] at ha
      have := (List.mem_filter.mp ha).2
      simp only [decide_eq_true_eq] at this
      exact this hb
  have hle := (List.subperm_of_subset hnd hsub).length_le
  have hlenE : (fE L sel i).length = i - 1 := by simp [fE]
  have hidx : (fSc L sel i).idxOf (sel (fPos L i)) < l1.length := by
    rw [hsplit, List.idxOf_append, ite_eq_left hel1]
    exact List.idxOf_lt_length_of_mem hel1
  refine ⟨by rw [hsplit]; exact List.mem_append_left _ hel1, ?_⟩
  rw [List.length_append, hlenE, L.length_vecs] at hle
  omega

private theorem target_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    {w : Script.Stack} {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hg : L.grp w i = fGrp L it sel sig i)
    (hsc : ∀ a, 1 ≤ a → a ≤ i → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hu : (fU L sel i).Nodup) (huK : ∀ x ∈ fU L sel i, x < L.K) :
    L.target w ⟨fU L sel i, fSc L sel i⟩ i =
      .scalar ((fSc L sel i).idxOf (sel (fPos L i))) (sel (fPos L i)) := by
  obtain ⟨hmem, hcount⟩ := idxOf_fSc L sel hi1 hi3 hsc
  have haux := Script.Legacy.length_auxTags hu huK
  have hlenU := fU_length L sel i
  have hGK : (fU L sel i).length ≤ L.K := by
    have := (List.subperm_of_subset hu fun x hx => List.mem_range.mpr (huK x hx)).length_le
    simpa using this
  have hmemR : Script.Impl.Item.sc (sel (fPos L i)) ∈
      Script.Impl.region L.K (fU L sel i) (fSc L sel i) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem, rfl⟩))
  have hmi : fMi L sel i = (Script.Impl.auxTags L.K (fU L sel i)).length + 1 +
      (fSc L sel i).idxOf (sel (fPos L i)) := by
    rw [fMi, Script.Impl.region, List.idxOf_append, ite_eq_right (sc_not_mem_auxTags _ _ _),
      List.idxOf_cons, idxOf_map_sc]
    simp
    omega
  have hreg : (Script.Impl.region L.K (fU L sel i) (fSc L sel i))[fMi L sel i]? =
      some (.sc (sel (fPos L i))) := by
    have hlt := List.idxOf_lt_length_of_mem hmemR
    rw [fMi, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  have h1 := off_one L
  have h4 := L.off_mono (show i + 1 ≤ 4 by omega)
  have hS := off_four L
  have hcl : fMi L sel i ≤ L.cl i := by
    unfold Script.Legacy.cl
    omega
  have hsmall : fMi L sel i < 256 ^ 3 := by
    have := hL.SK
    have h3 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
    unfold Script.Legacy.cl at hcl
    omega
  have hnum : Script.Impl.num (Script.Impl.fld (L.grp w i) (3 * L.ti i + 4)) = fMi L sel i := by
    rw [hg, fld_fGrp_mi, num_encode hsmall]
  unfold Script.Legacy.target
  simp only [hnum, min_eq_left hcl, hreg]
  congr 1
  omega

private theorem es_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    {w : Script.Stack} {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hg : L.grp w i = fGrp L it sel sig i) (hxK : ∀ x ∈ fXs L sel i, x < L.K) :
    L.es w ⟨fU L sel i, fSc L sel i⟩ i = fXs L sel i := by
  have htK := ti_le L hL hi1 hi3
  have hK := hL.SK
  unfold Script.Legacy.es
  refine listTake_eq (fXs L sel i) (fU L sel i) 0 _ hxK
    (by simp [Script.Impl.idxNums, fXs]) fun m h1 h2 => ?_
  have hm : m < L.ti i := by simpa [fXs] using h2
  have hb : fIdx L sel i m < 256 ^ 3 := by
    have h3 := auxTags_le L.K (fU L sel i ++ (fXs L sel i).take m)
    have h4 := List.idxOf_le_length
      (l := Script.Impl.auxTags L.K (fU L sel i ++ (fXs L sel i).take m))
      (a := Script.Impl.Item.com ((fXs L sel i).getD m 0))
    have h5 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
    unfold fIdx
    omega
  simp only [Script.Impl.idxNums, List.getElem_map, List.getElem_range, hg]
  rw [fld_fGrp_idx L it sel sig hm, num_encode hb, fIdx, getD_of_lt 0 h2]
  omega

private theorem next_eq (sel : ℕ → ℕ) {w : Script.Stack} {i : ℕ} (hi1 : 1 ≤ i)
    (ht : L.target w ⟨fU L sel i, fSc L sel i⟩ i =
      .scalar ((fSc L sel i).idxOf (sel (fPos L i))) (sel (fPos L i)))
    (hes : L.es w ⟨fU L sel i, fSc L sel i⟩ i = fXs L sel i) :
    L.next w ⟨fU L sel i, fSc L sel i⟩ i = ⟨fU L sel (i + 1), fSc L sel (i + 1)⟩ := by
  have hnd : (fSc L sel i).Nodup := (vecs_nodup L 1 4).filter _
  have hsc : (fSc L sel i).eraseIdx ((fSc L sel i).idxOf (sel (fPos L i))) =
      fSc L sel (i + 1) := by
    rw [← List.erase_eq_eraseIdx_of_idxOf (l := fSc L sel i) (a := sel (fPos L i)) rfl,
      List.Nodup.erase_eq_filter hnd]
    simp only [fSc, List.filter_filter, fE_succ L sel hi1]
    refine List.filter_congr fun x _ => ?_
    by_cases h1 : x = sel (fPos L i) <;> by_cases h2 : x ∈ fE L sel i <;> simp [h1, h2]
  unfold Script.Legacy.next
  rw [ht]
  simp only [hes, hsc, fU_succ L sel hi1]

private theorem slot_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (hj : j = i + 1)
    (hsc : ∀ a, 1 ≤ a → a ≤ 3 → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    (hu : (fU L sel i).Nodup) (k : Script.Impl.XState → List ((ℕ × ℕ) × Bytes)) :
    L.slotList (Script.empty :: fStack L it sel sig) i ⟨fU L sel i, fSc L sel i⟩ k =
      fBlk L sel sig i ++ k ⟨fU L sel j, fSc L sel j⟩ := by
  subst hj
  have hg := grp_fStack L it sel sig hi1 hi3
  have ht := target_eq L hL it sel sig hi1 hi3 hg (fun a ha1 ha => hsc a ha1 (by omega)) hu
    (fU_lt L sel hx (by omega))
  have hes := es_eq L hL it sel sig hi1 hi3 hg (fXs_lt L sel hx hi1 hi3)
  have hn := next_eq L sel hi1 ht hes
  have hsig : Script.Impl.fld (L.grp (Script.empty :: fStack L it sel sig) i)
      (3 * L.ti i + 3) = sig (fPos L i) := by
    rw [hg, fld_fGrp_sig]
  have hopen : ((List.range (L.ti i)).map fun m =>
      Script.Impl.fld (L.grp (Script.empty :: fStack L it sel sig) i) (2 * L.ti i - 1 - m)) =
      (List.range (L.ti i)).map fun m => sig (fPos L i + 1 + m) := by
    rw [hg]
    exact List.map_congr_left fun m hm => fld_fGrp_open L it sel sig (List.mem_range.mp hm)
  unfold Script.Legacy.slotList
  rw [ht]
  simp only [hes, hn, hopen, hsig, fXs, List.zip_map', List.map_map, fBlk, List.cons_append]
  congr 2
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply, Nat.add_sub_of_le (hx i m hi1 hi3 (List.mem_range.mp hm)).1]

/-- The extraction of Lemma impl on the witness `fStack`. -/
private theorem extract_eq (hL : L.Ok) (it : ℕ → ℕ → Bytes) (sel : ℕ → ℕ) (sig : ℕ → Bytes)
    (hs0 : sel 0 < L.N 0)
    (hsc : ∀ a, 1 ≤ a → a ≤ 3 → sel (fPos L a) ∈ L.vecs a (a + 1))
    (hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K)
    (hnd : (fU L sel 4).Nodup) :
    L.op0 (Script.empty :: fStack L it sel sig) ::
        L.certList (Script.empty :: fStack L it sel sig) =
      ((sel 0, 0), sig 0) :: (fBlk L sel sig 1 ++ fBlk L sel sig 2 ++ fBlk L sel sig 3) := by
  have e4 : fU L sel 4 = fU L sel 3 ++ fXs L sel 3 := fU_succ L sel (i := 3) (by omega)
  have e3 : fU L sel 3 = fU L sel 2 ++ fXs L sel 2 := fU_succ L sel (i := 2) (by omega)
  have hu3 : (fU L sel 3).Nodup := hnd.sublist (by rw [e4]; exact List.sublist_append_left _ _)
  have hu2 : (fU L sel 2).Nodup := hu3.sublist (by rw [e3]; exact List.sublist_append_left _ _)
  have hu1 : (fU L sel 1).Nodup := by simp [fU]
  have hst : L.st1 = ⟨fU L sel 1, fSc L sel 1⟩ := by simp [Script.Legacy.st1, fU, fSc, fE]
  have hK := hL.SK
  have hN : L.N 0 ≤ L.S := by unfold Script.Legacy.S; omega
  have h3 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
  have hop : L.op0 (Script.empty :: fStack L it sel sig) = ((sel 0, 0), sig 0) := by
    have h5 : Script.Impl.fld (Script.empty :: fStack L it sel sig) 5 =
        Script.encode ((sel 0 : ℕ) : ℤ) := rfl
    have h4 : Script.Impl.fld (Script.empty :: fStack L it sel sig) 4 = sig 0 := rfl
    have hN0 : L.Ni 0 = L.N 0 := rfl
    rw [Script.Legacy.op0, Script.Legacy.j0, h5, h4, num_encode (by omega), hN0,
      min_eq_left (by omega)]
  rw [hop, Script.Legacy.certList, hst,
    slot_eq L hL it sel sig (i := 1) (j := 2) le_rfl (by omega) rfl hsc hx hu1,
    slot_eq L hL it sel sig (i := 2) (j := 3) (by omega) (by omega) rfl hsc hx hu2,
    slot_eq L hL it sel sig (i := 3) (j := 4) (by omega) le_rfl rfl hsc hx hu3]
  simp only [List.append_nil, List.append_assoc]

private theorem fBlk_eq (sel : ℕ → ℕ) (sig : ℕ → Bytes) (dsel : ℕ → ℕ) (i : ℕ)
    (hd0 : dsel (fPos L i) = 0) (hd : ∀ m < L.ti i, dsel (fPos L i + 1 + m) = i - 1) :
    fBlk L sel sig i =
      (List.range' (fPos L i) (L.ti i + 1)).map fun c => ((sel c, dsel c), sig c) := by
  rw [List.range'_succ, List.map_cons, List.range'_eq_map_range, List.map_map, fBlk, hd0]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply, hd m (List.mem_range.mp hm)]

/-- The pairs `(entry, depth)` of `legacySelOf`, top first. -/
private def legPairs (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) : List (ℕ × ℕ) :=
  (e 0, 0) :: (List.finRange 3).flatMap fun j =>
    (e j.succ, 0) :: (xs j).map fun x => (L.S + x, (j : ℕ))

private theorem legPairs_eq (e : Fin 4 → ℕ) (xs : Fin 3 → List ℕ) :
    legPairs L e xs = (e 0, 0) :: (((e 1, 0) :: (xs 0).map fun x => (L.S + x, 0)) ++
      (((e 2, 0) :: (xs 1).map fun x => (L.S + x, 1)) ++
        ((e 3, 0) :: (xs 2).map fun x => (L.S + x, 2)))) := by
  have hfr : List.finRange 3 = [0, 1, 2] := rfl
  simp only [legPairs, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem blk_getD (y : ℕ × ℕ) (l : List ℕ) (f : ℕ → ℕ × ℕ) {m : ℕ}
    (hm : m < l.length) (d : ℕ × ℕ) : (y :: l.map f).getD (1 + m) d = f l[m] := by
  rw [Nat.add_comm, List.getD_cons_succ, getD_of_lt _ (by simpa using hm), List.getElem_map]

private theorem ofFn_getD {α : Type} {N : ℕ} (f : Fin N → α) (c : Fin N) (d : α) :
    (List.ofFn f).getD c d = f c := by
  rw [getD_of_lt _ (by simp), List.getElem_ofFn]

end fill

theorem legSelOfPick_shape (L : Script.Legacy) (h0 : 0 < L.N 0) (e : Fin 4 → ℕ)
    (X : Fin 3 → Finset (Fin L.K)) (he0 : e 0 < L.N 0)
    (he : ∀ j : Fin 3, e j.succ ∈ L.vecs (j + 1) (j + 2)) (hX : ∀ j, (X j).card = L.t j)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (X j) (X j')) :
    LegacyShape L h0 (legSelOfPick L h0 (e, X)) := by
  refine ⟨e, fun j => ((X j).sort (· ≤ ·)).map Fin.val, rfl, he0, he, fun j => by simp [hX j],
    ?_, fun j x hx => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => List.Nodup.map Fin.val_injective (by simp), ?_⟩
    refine (List.nodup_finRange 3).pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, Finset.mem_sort]
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
    have : z = y := Fin.ext hyz
    subst this
    exact Finset.disjoint_left.mp (hdisj a b hab) hy hz
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.isLt

theorem legacyFill_read (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) (gate : LegGate L)
    (p : Fin (L.S + L.K) → Bytes) (w : LegacyDigests L.K)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (hn : LegacyShape L h0 n)
    (σ : Fin (4 + L.tsum) → Bytes) :
    L.implExt h0 (Script.empty :: legacyFill L gate p w n σ) = (n, σ) := by
  obtain ⟨e, xs, rfl, he0, he, hlen, hnd, hlt⟩ := hn
  rw [legacyFill_eq]
  have hK := hL.SK
  have hS4 := off_four L
  have hT : L.tsum = L.t 0 + L.t 1 + L.t 2 := rfl
  have l0 := hlen 0
  have l1 := hlen 1
  have l2 := hlen 2
  have hti1 : L.ti 1 = L.t 0 := rfl
  have hti2 : L.ti 2 = L.t 1 := rfl
  have hti3 : L.ti 3 = L.t 2 := rfl
  have hp1 : fPos L 1 = 1 := rfl
  have hp2 : fPos L 2 = 2 + L.t 0 := rfl
  have hp3 : fPos L 3 = 3 + (L.t 0 + L.t 1) := rfl
  have he1 : e 1 ∈ L.vecs 1 2 := he 0
  have he2 : e 2 ∈ L.vecs 2 3 := he 1
  have he3 : e 3 ∈ L.vecs 3 4 := he 2
  have hP := legPairs_eq L e xs
  -- every pair has an entry of the game
  have hmemP : ∀ x ∈ legPairs L e xs, x.1 < L.S + L.K := by
    intro x hx
    simp only [legPairs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at hx
    rcases hx with rfl | ⟨j, rfl | ⟨y, hy, rfl⟩⟩
    · have : L.N 0 ≤ L.S := by unfold Script.Legacy.S; omega
      dsimp only
      omega
    · have h1 := (mem_vecs L).mp (he j)
      have := j.isLt
      have := L.off_mono (show (j : ℕ) + 2 ≤ 4 by omega)
      dsimp only
      omega
    · have := hlt j y hy
      dsimp only
      omega
  have hlenP : (legPairs L e xs).length = 4 + L.tsum := by
    rw [hP]
    simp only [List.length_cons, List.length_append, List.length_map]
    omega
  -- the components of `n` are the pairs
  have hpair : ∀ c, c < 4 + L.tsum →
      fsel L (legacySelOf L h0 e xs) c = ((legPairs L e xs).getD c (e 0, 0)).1 ∧
      fdep L (legacySelOf L h0 e xs) c = ((legPairs L e xs).getD c (e 0, 0)).2 := by
    intro c hc
    have hm : (legPairs L e xs).getD c (e 0, 0) ∈ legPairs L e xs := by
      rw [getD_of_lt _ (by omega)]
      exact List.getElem_mem ..
    have hx := hmemP _ hm
    have hn : legacySelOf L h0 e xs ⟨c, hc⟩ = L.toSel h0 ((legPairs L e xs).getD c (e 0, 0)) :=
      rfl
    unfold fsel fdep
    rw [getD_of_lt _ (by simpa using hc), List.getElem_ofFn, hn]
    generalize (legPairs L e xs).getD c (e 0, 0) = X at hx ⊢
    simp [Script.Legacy.toSel, hx]
  -- the pairs at the components of each slot
  have q0 : (legPairs L e xs).getD 0 (e 0, 0) = (e 0, 0) := rfl
  have q1 : (legPairs L e xs).getD (fPos L 1) (e 0, 0) = (e 1, 0) := by
    rw [hp1, hP]
    rfl
  have q2 : (legPairs L e xs).getD (fPos L 2) (e 0, 0) = (e 2, 0) := by
    rw [hp2, hP, show 2 + L.t 0 = (1 + L.t 0 + 0) + 1 by omega, List.getD_cons_succ,
      getD_right' _ _ 0 _ (by simp only [List.length_cons, List.length_map]; omega)]
    rfl
  have q3 : (legPairs L e xs).getD (fPos L 3) (e 0, 0) = (e 3, 0) := by
    rw [hp3, hP, show 3 + (L.t 0 + L.t 1) = (1 + L.t 0 + (1 + L.t 1 + 0)) + 1 by omega,
      List.getD_cons_succ,
      getD_right' _ _ (1 + L.t 1 + 0) _ (by simp only [List.length_cons, List.length_map]; omega),
      getD_right' _ _ 0 _ (by simp only [List.length_cons, List.length_map]; omega)]
    rfl
  have q1x : ∀ m (hm : m < L.t 0), (legPairs L e xs).getD (fPos L 1 + 1 + m) (e 0, 0) =
      (L.S + (xs 0)[m]'(by omega), 0) := by
    intro m hm
    rw [hp1, hP, show 1 + 1 + m = (1 + m) + 1 by omega, List.getD_cons_succ,
      getD_left _ (by simp only [List.length_cons, List.length_map]; omega),
      blk_getD _ _ _ (by omega)]
  have q2x : ∀ m (hm : m < L.t 1), (legPairs L e xs).getD (fPos L 2 + 1 + m) (e 0, 0) =
      (L.S + (xs 1)[m]'(by omega), 1) := by
    intro m hm
    rw [hp2, hP, show 2 + L.t 0 + 1 + m = (1 + L.t 0 + (1 + m)) + 1 by omega,
      List.getD_cons_succ,
      getD_right' _ _ (1 + m) _ (by simp only [List.length_cons, List.length_map]; omega),
      getD_left _ (by simp only [List.length_cons, List.length_map]; omega),
      blk_getD _ _ _ (by omega)]
  have q3x : ∀ m (hm : m < L.t 2), (legPairs L e xs).getD (fPos L 3 + 1 + m) (e 0, 0) =
      (L.S + (xs 2)[m]'(by omega), 2) := by
    intro m hm
    rw [hp3, hP, show 3 + (L.t 0 + L.t 1) + 1 + m = (1 + L.t 0 + (1 + L.t 1 + (1 + m))) + 1
        by omega, List.getD_cons_succ,
      getD_right' _ _ (1 + L.t 1 + (1 + m)) _
        (by simp only [List.length_cons, List.length_map]; omega),
      getD_right' _ _ (1 + m) _ (by simp only [List.length_cons, List.length_map]; omega),
      blk_getD _ _ _ (by omega)]
  -- the hypotheses of `extract_eq`
  set sel := fsel L (legacySelOf L h0 e xs) with hsel
  set dep := fdep L (legacySelOf L h0 e xs) with hdep
  have s0 : sel 0 = e 0 ∧ dep 0 = 0 := by
    have := hpair 0 (by omega)
    rw [q0] at this
    exact this
  have s1 : sel (fPos L 1) = e 1 ∧ dep (fPos L 1) = 0 := by
    have := hpair (fPos L 1) (by omega)
    rw [q1] at this
    exact this
  have s2 : sel (fPos L 2) = e 2 ∧ dep (fPos L 2) = 0 := by
    have := hpair (fPos L 2) (by omega)
    rw [q2] at this
    exact this
  have s3 : sel (fPos L 3) = e 3 ∧ dep (fPos L 3) = 0 := by
    have := hpair (fPos L 3) (by omega)
    rw [q3] at this
    exact this
  have s1x : ∀ m (hm : m < L.t 0), sel (fPos L 1 + 1 + m) = L.S + (xs 0)[m]'(by omega) ∧
      dep (fPos L 1 + 1 + m) = 0 := by
    intro m hm
    have := hpair (fPos L 1 + 1 + m) (by omega)
    rw [q1x m hm] at this
    exact this
  have s2x : ∀ m (hm : m < L.t 1), sel (fPos L 2 + 1 + m) = L.S + (xs 1)[m]'(by omega) ∧
      dep (fPos L 2 + 1 + m) = 1 := by
    intro m hm
    have := hpair (fPos L 2 + 1 + m) (by omega)
    rw [q2x m hm] at this
    exact this
  have s3x : ∀ m (hm : m < L.t 2), sel (fPos L 3 + 1 + m) = L.S + (xs 2)[m]'(by omega) ∧
      dep (fPos L 3 + 1 + m) = 2 := by
    intro m hm
    have := hpair (fPos L 3 + 1 + m) (by omega)
    rw [q3x m hm] at this
    exact this
  have hsc : ∀ a, 1 ≤ a → a ≤ 3 → sel (fPos L a) ∈ L.vecs a (a + 1) := by
    intro a ha1 ha3
    interval_cases a
    · rw [s1.1]; exact he1
    · rw [s2.1]; exact he2
    · rw [s3.1]; exact he3
  have hx : ∀ a m, 1 ≤ a → a ≤ 3 → m < L.ti a →
      L.S ≤ sel (fPos L a + 1 + m) ∧ sel (fPos L a + 1 + m) - L.S < L.K := by
    intro a m ha1 ha3 hm
    interval_cases a
    · rw [(s1x m (by omega)).1]
      have := hlt 0 _ (List.getElem_mem (show m < (xs 0).length by omega))
      exact ⟨by omega, by simpa using this⟩
    · rw [(s2x m (by omega)).1]
      have := hlt 1 _ (List.getElem_mem (show m < (xs 1).length by omega))
      exact ⟨by omega, by simpa using this⟩
    · rw [(s3x m (by omega)).1]
      have := hlt 2 _ (List.getElem_mem (show m < (xs 2).length by omega))
      exact ⟨by omega, by simpa using this⟩
  have hX : ∀ (a : ℕ) (j : Fin 3) (hj : (j : ℕ) + 1 = a)
      (hs : ∀ m (hm : m < L.t j),
        sel (fPos L a + 1 + m) = L.S + (xs j)[m]'(by rw [hlen j]; omega)),
      fXs L sel a = xs j := by
    intro a j hj hs
    subst hj
    have hta : L.ti ((j : ℕ) + 1) = L.t j := by
      simp [Script.Legacy.ti]
    apply List.ext_getElem (by simp [fXs, hta, hlen j])
    intro m h1 h2
    simp [fXs, hs m (by simpa [fXs, hta] using h1)]
  have hU : (fU L sel 4).Nodup := by
    have hfr : List.finRange 3 = [0, 1, 2] := rfl
    have hnd' : (xs 0 ++ xs 1 ++ xs 2).Nodup := by
      simpa [hfr, List.append_assoc] using hnd
    have u4 : fU L sel 4 = fU L sel 3 ++ fXs L sel 3 := fU_succ L sel (by omega)
    have u3 : fU L sel 3 = fU L sel 2 ++ fXs L sel 2 := fU_succ L sel (by omega)
    have u2 : fU L sel 2 = fU L sel 1 ++ fXs L sel 1 := fU_succ L sel le_rfl
    have u1 : fU L sel 1 = [] := rfl
    rw [u4, u3, u2, u1, hX 1 0 rfl (fun m hm => (s1x m hm).1),
      hX 2 1 rfl (fun m hm => (s2x m hm).1), hX 3 2 rfl (fun m hm => (s3x m hm).1)]
    simpa using hnd'
  have hext := extract_eq L hL (gate p w (legacySelOf L h0 e xs) σ) sel (fsig L σ)
    (by rw [s0.1]; exact he0) hsc hx hU
  -- the openings in the order of the components
  have hr : List.range (4 + L.tsum) = List.range' 0 1 ++ List.range' (fPos L 1) (L.ti 1 + 1) ++
      List.range' (fPos L 2) (L.ti 2 + 1) ++ List.range' (fPos L 3) (L.ti 3 + 1) := by
    have r1 : fPos L 1 = 0 + 1 := rfl
    have r2 : fPos L 2 = 0 + (1 + (L.ti 1 + 1)) := by omega
    have r3 : fPos L 3 = 0 + (1 + (L.ti 1 + 1) + (L.ti 2 + 1)) := by omega
    rw [r1, r2, r3, List.range'_append_1, List.range'_append_1, List.range'_append_1,
      List.range_eq_range']
    congr 1
    omega
  have hlist : ((sel 0, 0), fsig L σ 0) :: (fBlk L sel (fsig L σ) 1 ++
      fBlk L sel (fsig L σ) 2 ++ fBlk L sel (fsig L σ) 3) =
      (List.range (4 + L.tsum)).map fun c => ((sel c, dep c), fsig L σ c) := by
    rw [fBlk_eq L sel (fsig L σ) dep 1 s1.2 fun m hm => (s1x m (by omega)).2,
      fBlk_eq L sel (fsig L σ) dep 2 s2.2 fun m hm => (s2x m (by omega)).2,
      fBlk_eq L sel (fsig L σ) dep 3 s3.2 fun m hm => (s3x m (by omega)).2,
      hr, List.map_append, List.map_append, List.map_append]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, s0.2]
  unfold Script.Legacy.implExt
  rw [hext, hlist]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · dsimp only
    rw [getD_of_lt _ (by simp)]
    simp only [List.getElem_map, List.getElem_range, hsel, hdep, fsel, fdep, ofFn_getD]
    simp [Script.Legacy.toSel]
  · dsimp only
    rw [getD_of_lt _ (by simp)]
    simp only [List.getElem_map, List.getElem_range, fsig, ofFn_getD]

theorem legacySel_shape (L : Script.Legacy) (h0 : 0 < L.N 0)
    (k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)) (w : LegacyDigests L.K)
    (n : Fin (4 + L.tsum) → Sel (L.S + L.K)) (h : legacySel L h0 k w = some n) :
    LegacyShape L h0 n := by
  have cand : ∀ (i : Fin 4) (T X : Finset (Fin L.K)), i ≠ 0 → X ∈ legCand L i T →
      X.card = L.ti i ∧ Disjoint X T := by
    intro i T X hi hX
    rw [legCand, ite_eq_right hi, Finset.mem_filter, Finset.mem_powersetCard] at hX
    exact ⟨hX.1.2, hX.2⟩
  unfold legacySel at h
  split_ifs at h
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold legacyPick at hr
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
    obtain ⟨r0, h0r, r1, h1r, r2, h2r, r3, h3r, rfl⟩ := hr
    have c1 := cand 1 ∅ r1.2 (by decide) (legHit_mem L 1 _ _ _ r1 h1r)
    have c2 := cand 2 r1.2 r2.2 (by decide) (legHit_mem L 2 _ _ _ r2 h2r)
    have c3 := cand 3 (r1.2 ∪ r2.2) r3.2 (by decide) (legHit_mem L 3 _ _ _ r3 h3r)
    have d3 := Finset.disjoint_union_right.mp c3.2
    refine legSelOfPick_shape L h0 _ _ ?_ (fun j => ?_) (fun j => ?_) fun j j' hjj' => ?_
    · show L.off 0 + (r0.1 : ℕ) < L.N 0
      have : L.off 0 = 0 := rfl
      have := r0.1.isLt
      omega
    · have a1 : L.off 2 = L.off 1 + L.Ni 1 := L.off_succ 1
      have a2 : L.off 3 = L.off 2 + L.Ni 2 := L.off_succ 2
      have a3 : L.off 4 = L.off 3 + L.Ni 3 := L.off_succ 3
      have b1 : L.Ni 1 = L.N 1 := rfl
      have b2 : L.Ni 2 = L.N 2 := rfl
      have b3 : L.Ni 3 = L.N 3 := rfl
      have := r1.1.isLt
      have := r2.1.isLt
      have := r3.1.isLt
      fin_cases j
      · show L.off 1 + (r1.1 : ℕ) ∈ L.vecs 1 2
        rw [mem_vecs L]
        omega
      · show L.off 2 + (r2.1 : ℕ) ∈ L.vecs 2 3
        rw [mem_vecs L]
        omega
      · show L.off 3 + (r3.1 : ℕ) ∈ L.vecs 3 4
        rw [mem_vecs L]
        omega
    · fin_cases j
      · exact c1.1
      · exact c2.1
      · exact c3.1
    · fin_cases j <;> fin_cases j' <;>
        first
        | exact absurd rfl hjj'
        | exact c2.2.symm
        | exact c2.2
        | exact d3.1.symm
        | exact d3.1
        | exact d3.2.symm
        | exact d3.2

/-- The signer carries the honest base signature of its selection. -/
theorem legacySearch_sign (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) {A : Type}
    (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (gate : LegGate L) :
    ∀ H k w g, legacySearch L h0 N Lw n aux cell gate H k w = some g →
      (L.implExt h0 (Script.empty :: g)).2 = fun i =>
        (legacyBase L N Lw n aux cell (4 + L.tsum) (by omega)).sign H k i
          ((L.implExt h0 (Script.empty :: g)).1 i) :=
  fun H k w g h => Script.Construction.keySearch_sign _ _ _
    (fun g => L.implExt h0 (Script.empty :: g))
    (fun k w n hn s => legacyFill_read L hL h0 gate _ w n (legacySel_shape L h0 k w n hn) s)
    H k w g h

/-- The signer's released selections have the shape of the paper. -/
theorem legacySearch_shape (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) {A : Type}
    (N Lw : ℕ) (n : Fin L.S → ℕ) [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin L.S) → Fin (n j)) (gate : LegGate L) :
    ∀ H k w g, legacySearch L h0 N Lw n aux cell gate H k w = some g →
      LegacyShape L h0 (L.implExt h0 (Script.empty :: g)).1 := by
  intro H k w g h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [legacyFill_read L hL h0 gate _ w m (legacySel_shape L h0 k w m hm)]
  exact legacySel_shape L h0 k w m hm

/-- Construction 2 on PQSB-legacy with the signer `legacySearch`. -/
noncomputable abbrev legacyConG {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt)
    (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0) {A : Type} (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (pub : Bytes) (J : Fin L.K → Bytes) (gate : LegGate L) :=
  legacyCon L N Lw n aux cell (4 + L.tsum) (by omega) (legacyChecks C key L J) pub J
    (legacySearch L h0 N Lw n aux cell gate) (fun g => L.implExt h0 (Script.empty :: g))
    (legacySearch_sign L hL h0 N Lw n aux cell gate)

end Introspection.PQSB
