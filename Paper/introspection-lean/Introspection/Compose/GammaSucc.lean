import Introspection.Compose.GammaHit
import Introspection.Compose.GammaCount

/-! The signer of PQSB-legacy succeeds with probability at least `∏_i θ_i` when the subset
    sizes are pairwise distinct (slice GS).

    `legacy_succ_ge`: for a key with `LegacySignOk` and `t_1, t_2, t_3` positive and pairwise
    distinct, a uniform challenge makes all four slots succeed with probability at least
    `∏_i θ_i`, `θ_i = 1 - (1 - N_i a_i / 2^256)^(m_i)`. `legTheta_ne_zero`, `legTheta_ne_top`:
    `0 < θ_i < ⊤` for a layout with `L.Ok` and `D_i ≥ 29` (so `a_i > 0`, `m_i > 0`).

    The independence. Slot `i` reads the block `B_i` of digests: `{(0,∅,1), (1,∅,1)}` for slot 0,
    the pivot `(i + 1, ∅, 1)` and the places `(1, X, 1)` with `|X| = t_i` for slot `i`. The
    blocks are pairwise disjoint because the `t_i` are distinct and positive. Slots `0` to
    `i - 1` (their success and the entries `T` they take) do not read `B_i`; slot `i` given `T`
    reads only `B_i`; and given that slots `0` to `i - 1` succeeded, `|T| = G_i`, so slot `i`
    has `m_i` candidates and succeeds with probability at least `θ_i` whatever `T` is.

    Proof plan. `prob_legTab` turns the probability into a count of tables. `succ_pick_isSome`
    unfolds `legacyPick` into `S₀ ∧ S₁ ∧ S₂ (X₁) ∧ S₃ (X₁ ∪ X₂)`, each `S_i` as in
    `legHit_isSome_iff`. `succ_step_count` (`card_and_local_ge` on the block `succBlk L k`) is
    applied three times, for slots 1 to 3, after `succ_slot_count` for slot 0. The bound for one
    slot (`succ_slot_count`): `card_hit_piv_ge` with `J` the places of the candidates
    (`legCand_card`: `|J| = m_i`, `legPlc` injective) and `V b` the values whose residue `v`
    gives `legCh i b v ∈ ⋃_j legSets L x i j`; this union has `N_i a_i` residues
    (`LegacySignOk`: disjoint, of size `a_i`), `legCh i z` is onto `ZMod q` (`2 ≠ 0`, `q` prime
    and odd), and `card_res_ge` gives `|V b| ≥ N_i a_i` (`succ_res_count`). Positivity:
    `a_i ≥ 4 (L_1 - L_0) > 0` (`Lmax` is increasing), `N_i > 0` (`hL.N_pos`), `m_i > 0`
    (`Nat.choose_pos`, `G_i + t_i ≤ t_1 + t_2 + t_3 ≤ K`). `legacy_succ_ge` does not use
    `L.Ok`: a degenerate layout only makes some `θ_i` zero. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-! ## The blocks of digests that the slots read -/

/-- The digests that slot `i` reads: its pivot and the places of all its subsets. -/
private def succBlk (L : Script.Legacy) (i : Fin 4) : Finset (LegIdx L.K) :=
  insert (legPiv i) ((legCand L i ∅).image legPlc)

private theorem succ_legPlc_injective {K : ℕ} : Function.Injective (legPlc (K := K)) := by
  intro X Y h
  simpa [legPlc] using h

private theorem succ_pivFst_ne : ∀ i : Fin 4, (if i = 0 then (0 : Fin 5) else i.succ) ≠ 1 := by
  decide

private theorem succ_pivFst_inj : ∀ i j : Fin 4,
    (if i = 0 then (0 : Fin 5) else i.succ) = (if j = 0 then (0 : Fin 5) else j.succ) →
      i = j := by
  decide

private theorem succ_legPiv_ne_legPlc {K : ℕ} (i : Fin 4) (X : Finset (Fin K)) :
    legPiv i ≠ legPlc X := fun h => succ_pivFst_ne i (congrArg Prod.fst h)

private theorem succ_legPiv_injective {K : ℕ} : Function.Injective (legPiv (K := K)) :=
  fun i j h => succ_pivFst_inj i j (congrArg Prod.fst h)

private theorem succ_ti_succ (L : Script.Legacy) (j : Fin 3) :
    L.ti ((j.succ : Fin 4) : ℕ) = L.t j := by
  simp [Script.Legacy.ti]

private theorem succ_ti_pos (L : Script.Legacy) (htpos : ∀ j, 0 < L.t j) (i : Fin 4)
    (hi : i ≠ 0) : 0 < L.ti i := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  rw [succ_ti_succ]
  exact htpos j

private theorem succ_ti_inj (L : Script.Legacy) (hdist : Function.Injective L.t) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (h : L.ti i = L.ti j) : i = j := by
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hi
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 hj
  rw [succ_ti_succ, succ_ti_succ] at h
  rw [hdist h]

private theorem succ_legCand_zero (L : Script.Legacy) (T : Finset (Fin L.K)) :
    legCand L 0 T = {∅} := by
  simp [legCand]

private theorem succ_mem_legCand (L : Script.Legacy) (i : Fin 4) (hi : i ≠ 0)
    (T X : Finset (Fin L.K)) : X ∈ legCand L i T ↔ X.card = L.ti i ∧ Disjoint X T := by
  simp [legCand, hi, Finset.mem_powersetCard]

private theorem succ_legCand_mono (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K)) :
    legCand L i T ⊆ legCand L i ∅ := by
  intro X hX
  by_cases hi : i = 0
  · rw [hi, succ_legCand_zero] at hX ⊢
    exact hX
  · rw [succ_mem_legCand L i hi] at hX ⊢
    exact ⟨hX.1, Finset.disjoint_empty_right _⟩

private theorem succ_legPlc_mem_blk (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K))
    {X : Finset (Fin L.K)} (hX : X ∈ legCand L i T) : legPlc X ∈ succBlk L i :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (succ_legCand_mono L i T hX))

private theorem succ_legPiv_mem_blk (L : Script.Legacy) (i : Fin 4) :
    legPiv i ∈ succBlk L i := Finset.mem_insert_self _ _

/-- No subset is a candidate of two different slots. -/
private theorem succ_cand_not_both (L : Script.Legacy) (htpos : ∀ j, 0 < L.t j)
    (hdist : Function.Injective L.t) {i j : Fin 4} (hij : i ≠ j) {X : Finset (Fin L.K)}
    (hi : X ∈ legCand L i ∅) (hj : X ∈ legCand L j ∅) : False := by
  by_cases hi0 : i = 0
  · have hj0 : j ≠ 0 := fun h => hij (hi0.trans h.symm)
    rw [hi0, succ_legCand_zero, Finset.mem_singleton] at hi
    have h1 := ((succ_mem_legCand L j hj0 ∅ X).1 hj).1
    have h2 := succ_ti_pos L htpos j hj0
    rw [hi, Finset.card_empty] at h1
    omega
  · by_cases hj0 : j = 0
    · rw [hj0, succ_legCand_zero, Finset.mem_singleton] at hj
      have h1 := ((succ_mem_legCand L i hi0 ∅ X).1 hi).1
      have h2 := succ_ti_pos L htpos i hi0
      rw [hj, Finset.card_empty] at h1
      omega
    · exact hij (succ_ti_inj L hdist i j hi0 hj0
        (((succ_mem_legCand L i hi0 ∅ X).1 hi).1.symm.trans
          ((succ_mem_legCand L j hj0 ∅ X).1 hj).1))

/-- **(I1)**: the blocks of two different slots are disjoint when the sizes are distinct and
    positive. -/
private theorem succ_blk_disjoint (L : Script.Legacy) (htpos : ∀ j, 0 < L.t j)
    (hdist : Function.Injective L.t) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (succBlk L i) (succBlk L j) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  simp only [succBlk, Finset.mem_insert, Finset.mem_image] at hci hcj
  rcases hci with h1 | ⟨X, hX, h1⟩ <;> rcases hcj with h2 | ⟨Y, hY, h2⟩
  · exact hij (succ_legPiv_injective (h1.symm.trans h2))
  · exact succ_legPiv_ne_legPlc i Y (h1.symm.trans h2.symm)
  · exact succ_legPiv_ne_legPlc j X (h2.symm.trans h1.symm)
  · have hXY : X = Y := succ_legPlc_injective (h1.trans h2.symm)
    subst hXY
    exact succ_cand_not_both L htpos hdist hij hX hY

/-- Tables that agree off the block of slot `j` agree on the block of a slot `i` disjoint from
    it. -/
private theorem succ_agree {L : Script.Legacy} {i j : Fin 4}
    (hd : Disjoint (succBlk L i) (succBlk L j)) {f g : LegIdx L.K → Fin (2 ^ 256)}
    (h : ∀ c ∉ succBlk L j, f c = g c) : ∀ c ∈ succBlk L i, f c = g c :=
  fun c hc => h c (Finset.disjoint_left.1 hd hc)

/-! ## One slot reads only its block -/

/-- **(I2)/(I3) locality**: slot `i` with disjoint acceptance sets gives the same result at two
    tables that agree on its block. -/
private theorem succ_legHit_congr (L : Script.Legacy) (i : Fin 4)
    (A : Fin (L.N i) → Finset (ZMod qS)) (hA : ∀ e e', e ≠ e' → Disjoint (A e) (A e'))
    (T : Finset (Fin L.K)) {f g : LegIdx L.K → Fin (2 ^ 256)}
    (h : ∀ c ∈ succBlk L i, f c = g c) : legHit L i A T f = legHit L i A T g := by
  have key : ∀ f g : LegIdx L.K → Fin (2 ^ 256), (∀ c ∈ succBlk L i, f c = g c) →
      ∀ r, legHit L i A T f = some r → legHit L i A T g = some r := by
    intro f g h r hr
    have hpiv : legRes f (legPiv i) = legRes g (legPiv i) := by
      simp only [legRes, h _ (succ_legPiv_mem_blk L i)]
    have hplc : ∀ X ∈ legCand L i T, legRes f (legPlc X) = legRes g (legPlc X) := fun X hX => by
      simp only [legRes, h _ (succ_legPlc_mem_blk L i T hX)]
    obtain ⟨e, X⟩ := r
    obtain ⟨hXc, hXe, hmin⟩ := (legHit_eq_some L i A hA T f e X).1 hr
    refine (legHit_eq_some L i A hA T g e X).2 ⟨hXc, ?_, ?_⟩
    · rw [← hpiv, ← hplc X hXc]
      exact hXe
    · intro X' hX' hlt e'
      rw [← hpiv, ← hplc X' hX']
      exact hmin X' hX' hlt e'
  rcases hf : legHit L i A T f with _ | r
  · rcases hg : legHit L i A T g with _ | r'
    · rfl
    · have := key g f (fun c hc => (h c hc).symm) r' hg
      rw [hf] at this
      cases this
  · exact (key f g h r hf).symm

private theorem succ_legHit_isSome_congr (L : Script.Legacy) (i : Fin 4)
    (A : Fin (L.N i) → Finset (ZMod qS)) (T : Finset (Fin L.K))
    {f g : LegIdx L.K → Fin (2 ^ 256)} (h : ∀ c ∈ succBlk L i, f c = g c) :
    (legHit L i A T f).isSome = true ↔ (legHit L i A T g).isSome = true := by
  have hpiv : legRes f (legPiv i) = legRes g (legPiv i) := by
    simp only [legRes, h _ (succ_legPiv_mem_blk L i)]
  have hplc : ∀ X ∈ legCand L i T, legRes f (legPlc X) = legRes g (legPlc X) := fun X hX => by
    simp only [legRes, h _ (succ_legPlc_mem_blk L i T hX)]
  simp only [legHit_isSome_iff]
  constructor
  · rintro ⟨X, hX, e, he⟩
    exact ⟨X, hX, e, by rw [← hpiv, ← hplc X hX]; exact he⟩
  · rintro ⟨X, hX, e, he⟩
    exact ⟨X, hX, e, by rw [hpiv, hplc X hX]; exact he⟩

/-! ## The subsets that slots 1 and 2 take -/

/-- Slot 1's subset (`∅` if it fails). -/
private noncomputable def succX1 (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS)) (f : LegIdx L.K → Fin (2 ^ 256)) :
    Finset (Fin L.K) :=
  ((legHit L 1 (A 1) ∅ f).map Prod.snd).getD ∅

/-- Slot 2's subset, after slot 1's (`∅` if it fails). -/
private noncomputable def succX2 (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS)) (f : LegIdx L.K → Fin (2 ^ 256)) :
    Finset (Fin L.K) :=
  ((legHit L 2 (A 2) (succX1 L A f) f).map Prod.snd).getD ∅

private theorem succ_taken_mem (L : Script.Legacy) (i : Fin 4)
    (A : Fin (L.N i) → Finset (ZMod qS)) (T : Finset (Fin L.K))
    (f : LegIdx L.K → Fin (2 ^ 256)) (h : (legHit L i A T f).isSome = true) :
    ((legHit L i A T f).map Prod.snd).getD ∅ ∈ legCand L i T := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  rw [hr]
  exact legHit_mem L i A T f r hr

private theorem succ_X1_mem (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS)) {f : LegIdx L.K → Fin (2 ^ 256)}
    (h : (legHit L 1 (A 1) ∅ f).isSome = true) : succX1 L A f ∈ legCand L 1 ∅ :=
  succ_taken_mem L 1 (A 1) ∅ f h

private theorem succ_X2_mem (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS)) {f : LegIdx L.K → Fin (2 ^ 256)}
    (h : (legHit L 2 (A 2) (succX1 L A f) f).isSome = true) :
    succX2 L A f ∈ legCand L 2 (succX1 L A f) :=
  succ_taken_mem L 2 (A 2) _ f h

private theorem succ_X1_congr (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS))
    (hA : ∀ i e e', e ≠ e' → Disjoint (A i e) (A i e')) {f g : LegIdx L.K → Fin (2 ^ 256)}
    (h : ∀ c ∈ succBlk L 1, f c = g c) : succX1 L A f = succX1 L A g := by
  unfold succX1
  rw [succ_legHit_congr L 1 (A 1) (hA 1) ∅ h]

private theorem succ_X2_congr (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS))
    (hA : ∀ i e e', e ≠ e' → Disjoint (A i e) (A i e')) {f g : LegIdx L.K → Fin (2 ^ 256)}
    (h1 : ∀ c ∈ succBlk L 1, f c = g c) (h2 : ∀ c ∈ succBlk L 2, f c = g c) :
    succX2 L A f = succX2 L A g := by
  unfold succX2
  rw [succ_X1_congr L A hA h1, succ_legHit_congr L 2 (A 2) (hA 2) _ h2]

private theorem succ_E2_congr (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS))
    (hA : ∀ i e e', e ≠ e' → Disjoint (A i e) (A i e')) {f g : LegIdx L.K → Fin (2 ^ 256)}
    (h1 : ∀ c ∈ succBlk L 1, f c = g c) (h2 : ∀ c ∈ succBlk L 2, f c = g c) :
    (legHit L 2 (A 2) (succX1 L A f) f).isSome = true ↔
      (legHit L 2 (A 2) (succX1 L A g) g).isSome = true := by
  rw [succ_X1_congr L A hA h1]
  exact succ_legHit_isSome_congr L 2 (A 2) _ h2

/-- The signer succeeds iff the four slots do, each with the entries the earlier ones took. -/
private theorem succ_pick_isSome (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS)) (f : LegIdx L.K → Fin (2 ^ 256)) :
    (legacyPick L A f).isSome = true ↔
      (((legHit L 0 (A 0) ∅ f).isSome = true ∧ (legHit L 1 (A 1) ∅ f).isSome = true) ∧
        (legHit L 2 (A 2) (succX1 L A f) f).isSome = true) ∧
      (legHit L 3 (A 3) (succX1 L A f ∪ succX2 L A f) f).isSome = true := by
  unfold legacyPick succX2 succX1
  rcases h0 : legHit L 0 (A 0) ∅ f with _ | r0
  · simp
  rcases h1 : legHit L 1 (A 1) ∅ f with _ | r1
  · simp
  rcases h2 : legHit L 2 (A 2) r1.2 f with _ | r2
  · simp [h2]
  · simp [h2]

/-! ## The numbers -/

private theorem succ_theta_mul (M N a m n : ℕ) (hM : M ≠ 0) (hmn : m ≤ n) :
    ((M ^ m - (M - N * a) ^ m : ℕ) : ℝ≥0∞) / ((M ^ m : ℕ) : ℝ≥0∞) * ((M ^ n : ℕ) : ℝ≥0∞) =
      ((M ^ (n - m) * (M ^ m - (M - N * a) ^ m) : ℕ) : ℝ≥0∞) := by
  have hb0 : ((M ^ m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hM)
  have hbt : ((M ^ m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hn : M ^ n = M ^ (n - m) * M ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [hn, Nat.cast_mul, Nat.cast_mul]
  generalize ((M ^ m : ℕ) : ℝ≥0∞) = b at hb0 hbt ⊢
  generalize ((M ^ m - (M - N * a) ^ m : ℕ) : ℝ≥0∞) = x
  generalize ((M ^ (n - m) : ℕ) : ℝ≥0∞) = c
  calc x / b * (c * b) = x / b * (b * c) := by rw [mul_comm c b]
    _ = x / b * b * c := by rw [← mul_assoc]
    _ = x * c := by rw [ENNReal.div_mul_cancel hb0 hbt]
    _ = c * x := mul_comm _ _

private theorem succ_G_zero (L : Script.Legacy) : L.G ((0 : Fin 4) : ℕ) = 0 := by
  simp [Script.Legacy.G]

private theorem succ_G_one (L : Script.Legacy) : L.G ((1 : Fin 4) : ℕ) = 0 := by
  simp [Script.Legacy.G]

private theorem succ_G_two (L : Script.Legacy) :
    L.G ((2 : Fin 4) : ℕ) = L.ti ((1 : Fin 4) : ℕ) := by
  show L.G 2 = L.ti 1
  simp [Script.Legacy.G]

private theorem succ_G_three (L : Script.Legacy) :
    L.G ((3 : Fin 4) : ℕ) = L.ti ((1 : Fin 4) : ℕ) + L.ti ((2 : Fin 4) : ℕ) := by
  show L.G 3 = L.ti 1 + L.ti 2
  simp [Script.Legacy.G, List.range_succ]

private theorem succ_Lmax_lt (k : ℕ) : _root_.PQSB.Lmax k < _root_.PQSB.Lmax (k + 1) := by
  unfold _root_.PQSB.Lmax
  have h1 : 2 ^ (8 * k - 1) < 2 ^ (8 * (k + 1) - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have h2 : 0 < 2 ^ (8 * k - 1) := by positivity
  omega

private theorem succ_legA_pos (L : Script.Legacy) (i : Fin 4) (h : 29 ≤ L.D i) :
    0 < legA (L.D i) := by
  have h1 : _root_.PQSB.Lmax (L.D i - 29) < _root_.PQSB.Lmax (L.D i - 28) := by
    have := succ_Lmax_lt (L.D i - 29)
    rwa [show L.D i - 29 + 1 = L.D i - 28 by omega] at this
  unfold legA
  omega

private theorem succ_legM_pos (L : Script.Legacy) (hL : L.Ok) (i : Fin 4) : 0 < legM L i := by
  have ht : L.t 0 + L.t 1 + L.t 2 ≤ L.K := hL.t_le
  have e1 := succ_G_one L
  have e2 := succ_G_two L
  have e3 := succ_G_three L
  have t1 : L.ti ((1 : Fin 4) : ℕ) = L.t 0 := succ_ti_succ L 0
  have t2 : L.ti ((2 : Fin 4) : ℕ) = L.t 1 := succ_ti_succ L 1
  have t3 : L.ti ((3 : Fin 4) : ℕ) = L.t 2 := succ_ti_succ L 2
  unfold legM
  split_ifs with h0
  · exact Nat.one_pos
  · apply Nat.choose_pos
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · omega
    · omega
    · omega

/-! ## One slot succeeds with probability at least `θ` -/

/-- At least `N a` residues below `2^256` give a challenge in the union of the `N` sets of
    size `a`, for any pivot residue `z`. -/
private theorem succ_res_count (L : Script.Legacy) (i : Fin 4)
    (A : Fin (L.N i) → Finset (ZMod qS)) (hA : ∀ e e', e ≠ e' → Disjoint (A e) (A e'))
    (hcard : ∀ e, (A e).card = legA (L.D i)) (z : ZMod qS) :
    L.N i * legA (L.D i) ≤ (Finset.univ.filter fun v : Fin (2 ^ 256) =>
      ∃ e, legCh i z ((v : ℕ) : ZMod qS) ∈ A e).card := by
  have h2 : (2 : ZMod qS) ≠ 0 := _root_.PQSB.two_ne_zero_zmod _root_.PQSB.secpQ_ne_two
  have hU : (Finset.univ.biUnion A).card = L.N i * legA (L.D i) := by
    rw [Finset.card_biUnion (fun e _ e' _ h => hA e e' h)]
    simp [hcard]
  have hsurj : ∀ u : ZMod qS, ∃ v, legCh i z v = u := by
    intro u
    by_cases hi : i = 0
    · exact ⟨2⁻¹ * u + z, by
        rw [legCh, ite_eq_left hi, add_sub_cancel_right, mul_inv_cancel_left₀ h2]⟩
    · exact ⟨z - 2⁻¹ * u, by
        rw [legCh, ite_eq_right hi, sub_sub_cancel, mul_inv_cancel_left₀ h2]⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset (ZMod qS),
      R = Finset.univ.filter fun v => ∃ e, legCh i z v ∈ A e := ⟨_, rfl⟩
  have hUR : (Finset.univ.biUnion A).card ≤ R.card := by
    refine (Finset.card_le_card (t := R.image (legCh i z)) ?_).trans Finset.card_image_le
    intro u hu
    obtain ⟨e, -, hue⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨v, hv⟩ := hsurj u
    refine Finset.mem_image.2 ⟨v, ?_, hv⟩
    rw [hR, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, e, by rw [hv]; exact hue⟩
  have hRV := card_res_ge (q := qS) (M := 2 ^ 256) _root_.PQSB.secpQ_range.2.le R
  refine hU.symm.le.trans (hUR.trans (hRV.trans (Finset.card_le_card ?_)))
  intro v hv
  rw [Finset.mem_filter] at hv ⊢
  rw [hR, Finset.mem_filter] at hv
  exact ⟨hv.1, hv.2.2⟩

/-- **The count for one slot**: with the entries `T` taken (`|T| = G_i`), slot `i` succeeds at
    a fraction at least `θ_i` of the tables. -/
private theorem succ_slot_count (L : Script.Legacy) (i : Fin 4)
    (A : Fin (L.N i) → Finset (ZMod qS)) (hA : ∀ e e', e ≠ e' → Disjoint (A e) (A e'))
    (hcard : ∀ e, (A e).card = legA (L.D i)) (T : Finset (Fin L.K)) (hT : T.card = L.G i) :
    legTheta L i * (Fintype.card (LegIdx L.K → Fin (2 ^ 256)) : ℝ≥0∞) ≤
      ((Finset.univ.filter fun f : LegIdx L.K → Fin (2 ^ 256) =>
        (legHit L i A T f).isSome = true).card : ℝ≥0∞) := by
  have hJ : ((legCand L i T).image legPlc).card = legM L i := by
    rw [Finset.card_image_of_injective _ succ_legPlc_injective, legCand_card L i T hT]
  have hpJ : legPiv i ∉ (legCand L i T).image legPlc := by
    rw [Finset.mem_image]
    rintro ⟨X, _, hX⟩
    exact succ_legPiv_ne_legPlc i X hX.symm
  have hmn : legM L i ≤ Fintype.card (LegIdx L.K) := by
    rw [← hJ]
    exact Finset.card_le_univ _
  have h := card_hit_piv_ge ((legCand L i T).image legPlc) (legPiv i) hpJ
    (fun b : Fin (2 ^ 256) => Finset.univ.filter fun v : Fin (2 ^ 256) =>
      ∃ e, legCh i ((b : ℕ) : ZMod qS) ((v : ℕ) : ZMod qS) ∈ A e)
    (L.N i * legA (L.D i)) (fun b => succ_res_count L i A hA hcard ((b : ℕ) : ZMod qS))
  rw [hJ, Fintype.card_fin] at h
  have hθ : legTheta L i * ((Fintype.card (LegIdx L.K → Fin (2 ^ 256)) : ℕ) : ℝ≥0∞) =
      (((2 ^ 256) ^ (Fintype.card (LegIdx L.K) - legM L i) *
        ((2 ^ 256) ^ legM L i - (2 ^ 256 - L.N i * legA (L.D i)) ^ legM L i) : ℕ) : ℝ≥0∞) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact succ_theta_mul (2 ^ 256) (L.N i) (legA (L.D i)) (legM L i) (Fintype.card (LegIdx L.K))
      (by positivity) hmn
  rw [hθ]
  refine Nat.cast_le.2 (h.trans (Finset.card_le_card ?_))
  intro f hf
  rw [Finset.mem_filter] at hf ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [legHit_isSome_iff]
  obtain ⟨c, hc, hfc⟩ := hf.2
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hc
  rw [Finset.mem_filter] at hfc
  exact ⟨X, hX, hfc.2⟩

/-- One step of the chain: the slot `k` succeeds on a fraction at least `θ_k` of the tables
    with `P`, when `P` and the entries taken (`hist`) do not read the block of slot `k`. -/
private theorem succ_step_count (L : Script.Legacy)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS))
    (hA : ∀ i e e', e ≠ e' → Disjoint (A i e) (A i e'))
    (hcard : ∀ i e, (A i e).card = legA (L.D i)) (k : Fin 4)
    (P : (LegIdx L.K → Fin (2 ^ 256)) → Prop) [DecidablePred P]
    (hist : (LegIdx L.K → Fin (2 ^ 256)) → Finset (Fin L.K))
    (hP : ∀ f g, (∀ c ∉ succBlk L k, f c = g c) → (P f ↔ P g))
    (hh : ∀ f g, (∀ c ∉ succBlk L k, f c = g c) → hist f = hist g)
    (hG : ∀ f, P f → (hist f).card = L.G k) :
    legTheta L k * ((Finset.univ.filter P).card : ℝ≥0∞) ≤
      ((Finset.univ.filter fun f =>
        P f ∧ (legHit L k (A k) (hist f) f).isSome = true).card : ℝ≥0∞) :=
  card_and_local_ge (succBlk L k) P hist (fun T f => (legHit L k (A k) T f).isSome = true)
    (legTheta L k) hP hh (fun T _ _ h => succ_legHit_isSome_congr L k (A k) T h)
    (fun f hf => succ_slot_count L k (A k) (hA k) (hcard k) (hist f) (hG f hf))

/-- The four slots at acceptance sets that are pairwise disjoint within a vector and have
    size `a_i`. -/
private theorem succ_main (L : Script.Legacy)
    (htpos : ∀ j, 0 < L.t j) (hdist : Function.Injective L.t)
    (A : (i : Fin 4) → Fin (L.N i) → Finset (ZMod qS))
    (hA : ∀ i e e', e ≠ e' → Disjoint (A i e) (A i e'))
    (hcard : ∀ i e, (A i e).card = legA (L.D i)) :
    ∏ i, legTheta L i ≤
      Pr{let w ← $ᵗ (LegacyDigests L.K)}[(legacyPick L A (legTab L.K w)).isSome] := by
  have d01 := succ_blk_disjoint L htpos hdist (show (0 : Fin 4) ≠ 1 by decide)
  have d02 := succ_blk_disjoint L htpos hdist (show (0 : Fin 4) ≠ 2 by decide)
  have d03 := succ_blk_disjoint L htpos hdist (show (0 : Fin 4) ≠ 3 by decide)
  have d12 := succ_blk_disjoint L htpos hdist (show (1 : Fin 4) ≠ 2 by decide)
  have d13 := succ_blk_disjoint L htpos hdist (show (1 : Fin 4) ≠ 3 by decide)
  have d23 := succ_blk_disjoint L htpos hdist (show (2 : Fin 4) ≠ 3 by decide)
  have c0 := succ_slot_count L 0 (A 0) (hA 0) (hcard 0) ∅
    (by rw [succ_G_zero]; exact Finset.card_empty)
  have c1 := succ_step_count L A hA hcard 1
    (fun f => (legHit L 0 (A 0) ∅ f).isSome = true) (fun _ => ∅)
    (fun _ _ h => succ_legHit_isSome_congr L 0 _ ∅ (succ_agree d01 h)) (fun _ _ _ => rfl)
    (fun _ _ => by rw [succ_G_one]; exact Finset.card_empty)
  have c2 := succ_step_count L A hA hcard 2
    (fun f => (legHit L 0 (A 0) ∅ f).isSome = true ∧ (legHit L 1 (A 1) ∅ f).isSome = true)
    (succX1 L A)
    (fun _ _ h => and_congr (succ_legHit_isSome_congr L 0 _ ∅ (succ_agree d02 h))
      (succ_legHit_isSome_congr L 1 _ ∅ (succ_agree d12 h)))
    (fun _ _ h => succ_X1_congr L A hA (succ_agree d12 h))
    (fun f hf => by
      rw [succ_G_two]
      exact ((succ_mem_legCand L 1 (by decide) ∅ _).1 (succ_X1_mem L A hf.2)).1)
  have c3 := succ_step_count L A hA hcard 3
    (fun f => ((legHit L 0 (A 0) ∅ f).isSome = true ∧ (legHit L 1 (A 1) ∅ f).isSome = true) ∧
      (legHit L 2 (A 2) (succX1 L A f) f).isSome = true)
    (fun f => succX1 L A f ∪ succX2 L A f)
    (fun _ _ h => and_congr (and_congr (succ_legHit_isSome_congr L 0 _ ∅ (succ_agree d03 h))
      (succ_legHit_isSome_congr L 1 _ ∅ (succ_agree d13 h)))
      (succ_E2_congr L A hA (succ_agree d13 h) (succ_agree d23 h)))
    (fun _ _ h => congrArg₂ (· ∪ ·) (succ_X1_congr L A hA (succ_agree d13 h))
      (succ_X2_congr L A hA (succ_agree d13 h) (succ_agree d23 h)))
    (fun f hf => by
      have h1 := (succ_mem_legCand L 1 (by decide) ∅ _).1 (succ_X1_mem L A hf.1.2)
      have h2 := (succ_mem_legCand L 2 (by decide) _ _).1 (succ_X2_mem L A hf.2)
      show (succX1 L A f ∪ succX2 L A f).card = L.G ((3 : Fin 4) : ℕ)
      rw [succ_G_three, Finset.card_union_of_disjoint h2.2.symm, h1.1, h2.1])
  refine le_of_le_of_eq ?_ (prob_legTab L.K fun f => (legacyPick L A f).isSome = true).symm
  have hn : ((Fintype.card (LegIdx L.K → Fin (2 ^ 256)) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl (ENNReal.natCast_ne_top _)),
    Fin.prod_univ_four]
  have h1 := (mul_le_mul' (le_refl (legTheta L 1)) c0).trans c1
  have h2 := (mul_le_mul' (le_refl (legTheta L 2)) h1).trans c2
  have h3 := (mul_le_mul' (le_refl (legTheta L 3)) h2).trans c3
  refine (le_of_eq (by ring)).trans (h3.trans (Nat.cast_le.2 (Finset.card_le_card ?_)))
  intro f hf
  rw [Finset.mem_filter] at hf ⊢
  exact ⟨Finset.mem_univ _, (succ_pick_isSome L A f).2 hf.2⟩

/-- **The success of the four slots**, for pairwise distinct subset sizes. -/
theorem legacy_succ_ge (L : Script.Legacy)
    (htpos : ∀ j, 0 < L.t j) (hdist : Function.Injective L.t) (x : Fin (L.S + L.K) → Bytes)
    (hx : LegacySignOk L x) :
    ∏ i, legTheta L i ≤
      Pr{let w ← $ᵗ (LegacyDigests L.K)}[(legacyPick L (legSets L x) (legTab L.K w)).isSome] :=
  succ_main L htpos hdist (legSets L x) (fun i e _ h => (hx i e).2.2 _ h)
    (fun i e => (hx i e).2.1)

theorem legTheta_ne_zero (L : Script.Legacy) (hL : L.Ok) (hD : ∀ i, 29 ≤ L.D i) (i : Fin 4) :
    legTheta L i ≠ 0 := by
  have hm : 0 < legM L i := succ_legM_pos L hL i
  have hN : 0 < L.N i := hL.N_pos i
  have ha : 0 < legA (L.D i) := succ_legA_pos L i (hD i)
  have hlt : (2 ^ 256 - L.N i * legA (L.D i)) ^ legM L i < (2 ^ 256) ^ legM L i :=
    pow_lt_pow_left₀ (Nat.sub_lt (by positivity) (Nat.mul_pos hN ha)) (Nat.zero_le _) hm.ne'
  unfold legTheta
  rw [Ne, ENNReal.div_eq_zero_iff, not_or]
  exact ⟨Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt hlt).ne', ENNReal.natCast_ne_top _⟩

theorem legTheta_ne_top (L : Script.Legacy) (i : Fin 4) : legTheta L i ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (Nat.cast_ne_zero.2 (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)))

end Introspection.PQSB
