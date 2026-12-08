import Introspection.Compose.GammaHit
import Introspection.Compose.GammaCount

/-! The simulator's mass on each outcome of the signer, for pairwise distinct subset sizes
    (slice GSC).

    `legSim_count`: let the key pass `LegacySignOk` and let the four slots at the digests `w`
    pick `r` (scalars `r.1 i = off i + j*_i`, subsets `r.2`). Then the simulator's draws
    `z = (j, u, f₀)` build exactly the table of `w` and the subsets `r.2`, with the scalars
    `r.1`, with probability at least `Pr[w] / ∏_i N_i θ'_i`.

    Why. Fix `j = j*` (probability `∏ 1 / N_i`). Slot `i`'s places for the true history are
    `J_i` = the places of `legCand L i T_i` (`T_1 = ∅`, `T_2 = X_1`, `T_3 = X_1 ∪ X_2`), `m_i`
    of them (`legCand_card`). The sets `J_0 = {(1, ∅, 1)}, J_1, J_2, J_3` are pairwise disjoint
    (distinct positive sizes), and no pivot lies in them. Take `f₀` equal to the table of `w` off
    `⋃ J_i` (`2^(256 Σ m_i)` choices) and, for each slot, `u_i` the index in `legSimSet` of a
    table that equals `w` on `J_i` (`2^(256 (|LegIdx| - m_i))` choices, all below
    `|legSimSet| ≤ legNmax`). Then `legBuild` writes `w`'s values on each `J_i` and no later step
    overwrites them (disjointness), and each `legOneHit` finds `r.2`'s subset: at `w` the real
    slot accepts `X_i` with the scalar `j*_i` and no earlier candidate with any scalar
    (`legHit_eq_some`), so the first candidate accepted by `j*_i` alone is `X_i`. The count is
    `2^(256 Σ m_i) ∏_i 2^(256 (|LegIdx| - m_i))` out of
    `∏_i N_i ∏_i legNmax_i 2^(256 |LegIdx|)`, which is `Pr[w] / ∏_i N_i θ'_i`.

    Proof plan. `SampleableType.prEvent_uniformSample` on `LegZ L` (`N_i - 1 + 1 = N_i`,
    `legNmax_i - 1 + 1 = legNmax_i`, both positive); exhibit an injection from
    `(⋃ J_i → Fin 2^256) × ∏_i {g ∈ legSimSet | g = w on J_i}` into the event
    (`Finset.card_le_card_of_injOn`), with `u_i = (legSimSet ..).equivFin ⟨g, _⟩`
    (`legDecode` reads it back). `|legSimSet| ≤ legNmax`: `card_hit` with `V` the values whose
    residue is accepted, `|V| ≤ a_i + (2^256 - q)` (`card_res_le`, `legCh i z` a bijection,
    `|accExact (D_i) s| = a_i` by `LegacySignOk`), so `2^256 - |V| ≥ q - a_i`.
    `Pr[w] = (card (LegIdx → Fin 2^256))⁻¹` (`prEvent_uniformSample_eq_singleton`,
    `prob_legTab`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-! ## Counting tables -/

/-- The tables equal to `w` on `S` number `|β|^(|ι| - |S|)`. -/
private theorem card_agree {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (S : Finset ι) (w : ι → β) :
    (Finset.univ.filter fun f : ι → β => ∀ c ∈ S, f c = w c).card =
      Fintype.card β ^ (Fintype.card ι - S.card) := by
  have h : (Finset.univ.filter fun f : ι → β => ∀ c ∈ S, f c = w c) =
      Fintype.piFinset fun c => if c ∈ S then {w c} else Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hf c => ?_, fun hf c hc => ?_⟩
    · split_ifs with hc
      · exact Finset.mem_singleton.mpr (hf c hc)
      · exact Finset.mem_univ _
    · simpa [hc] using hf c
  have hc : (Finset.univ.filter fun c => c ∉ S) = Sᶜ := by
    ext c
    simp
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hc, Finset.card_compl]

/-- The tables equal to `w` off `⋃ J_i`, times the tables equal to `w` on each `J_i`, for
    pairwise disjoint `J_i`. -/
private theorem card_dom {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {k : ℕ} (J : Fin k → Finset ι) (w : ι → β) (hJ : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    ((Finset.univ.filter fun f : ι → β => ∀ c ∈ (Finset.univ.biUnion J)ᶜ, f c = w c) ×ˢ
        Fintype.piFinset fun i => Finset.univ.filter fun g : ι → β => ∀ c ∈ J i, g c = w c).card =
      ∏ i, Fintype.card β ^ (J i).card * Fintype.card β ^ (Fintype.card ι - (J i).card) := by
  rw [Finset.card_product, Fintype.card_piFinset, card_agree, Finset.card_compl,
    Nat.sub_sub_self (Finset.card_le_univ _),
    Finset.card_biUnion (by intro i _ j _ hij; exact hJ i j hij),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [card_agree]

/-! ## Places and pivots -/

private theorem legPlc_injective' {K : ℕ} : Function.Injective (legPlc (K := K)) :=
  fun X X' h => by simpa [legPlc] using h

private theorem plc_of_mem {L : Script.Legacy} {i : Fin 4} {T : Finset (Fin L.K)}
    {c : LegIdx L.K} (hc : c ∈ (legCand L i T).image legPlc) :
    c.1 = 1 ∧ c.2.1.card = if i = 0 then 0 else L.ti i := by
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hc
  refine ⟨rfl, ?_⟩
  unfold legCand at hX
  split_ifs at hX ⊢ with hi
  · simp only [Finset.mem_singleton] at hX
    simp [legPlc, hX]
  · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2

private theorem piv_not_mem {L : Script.Legacy} (i k : Fin 4) (T : Finset (Fin L.K)) :
    legPiv k ∉ (legCand L i T).image legPlc := by
  intro h
  have h1 := (plc_of_mem h).1
  fin_cases k <;> simp [legPiv, Fin.ext_iff] at h1

private theorem card_of_mem_legCand {L : Script.Legacy} {i : Fin 4} {T X : Finset (Fin L.K)}
    (hi : i ≠ 0) (h : X ∈ legCand L i T) : X.card = L.ti i ∧ Disjoint X T := by
  unfold legCand at h
  rw [ite_eq_right hi, Finset.mem_filter, Finset.mem_powersetCard] at h
  exact ⟨h.1.2, h.2⟩

/-- Distinct positive sizes separate the places of distinct slots. -/
private theorem plc_disjoint (L : Script.Legacy) (htpos : ∀ j, 0 < L.t j)
    (hdist : Function.Injective L.t) {i k : Fin 4} (hik : i ≠ k) (T T' : Finset (Fin L.K)) :
    Disjoint ((legCand L i T).image legPlc) ((legCand L k T').image legPlc) := by
  rw [Finset.disjoint_left]
  intro c hc hc'
  have ht : ∀ i : Fin 4, (if i = 0 then 0 else L.ti i) = ![0, L.t 0, L.t 1, L.t 2] i := by
    intro i
    fin_cases i <;> rfl
  have h := (ht i).symm.trans (((plc_of_mem hc).2.symm.trans (plc_of_mem hc').2).trans (ht k))
  have p0 := htpos 0
  have p1 := htpos 1
  have p2 := htpos 2
  fin_cases i <;> fin_cases k <;> simp at h hik <;>
    first | omega | exact absurd (hdist h) (by decide)

/-! ## The simulator's sets -/

private theorem two_ne_zero_q : (2 : ZMod qS) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod qS) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd two_pos h2
  have h4 : 2 < qS := lt_of_le_of_lt (by norm_num) _root_.PQSB.secpQ_gt
  omega

private theorem legCh_inj (i : Fin 4) (z : ZMod qS) :
    Function.Injective (legCh i z) := by
  intro v v' h
  unfold legCh at h
  split_ifs at h
  · simpa using mul_left_cancel₀ two_ne_zero_q h
  · simpa using mul_left_cancel₀ two_ne_zero_q h

/-- Slot `i` with one scalar accepts at no more than `legNmax` tables. -/
private theorem card_simSet_le (L : Script.Legacy) (i : Fin 4)
    (s z : ZMod qS) (T : Finset (Fin L.K)) (hT : T.card = L.G i)
    (hs : (accExact (L.D i) s).card = legA (L.D i)) :
    (legSimSet L i s T z).card ≤ legNmax L i := by
  have hJ : ((legCand L i T).image legPlc).card = legM L i := by
    rw [Finset.card_image_of_injective _ legPlc_injective', legCand_card L i T hT]
  let R : Finset (ZMod qS) := Finset.univ.filter fun y => legCh i z y ∈ accExact (L.D i) s
  have hR : R.card ≤ legA (L.D i) :=
    (Finset.card_le_card_of_injOn (s := R) (t := accExact (L.D i) s) (legCh i z)
      (fun y hy => by simpa [R] using hy)
      fun a _ b _ hab => legCh_inj i z hab).trans hs.le
  have hV := card_res_le (M := 2 ^ 256) R
  have hset : legSimSet L i s T z = Finset.univ.filter fun g : LegIdx L.K → Fin (2 ^ 256) =>
      ∃ c ∈ (legCand L i T).image legPlc,
        g c ∈ Finset.univ.filter fun v : Fin (2 ^ 256) => ((v : ℕ) : ZMod qS) ∈ R := by
    ext g
    simp only [legSimSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [R, legRes]
  have hq2 := _root_.PQSB.secpQ_range.2
  rw [hset, card_hit, Fintype.card_fin, hJ, legNmax]
  refine Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.pow_le_pow_left ?_ _) _)
  omega

/-! ## The slots with one scalar -/

private theorem legOne_disj (L : Script.Legacy) (i : Fin 4) (j : ℕ) (s : ZMod qS) :
    ∀ a b, a ≠ b → Disjoint (legOne L i j s a) (legOne L i j s b) := by
  intro a b hab
  unfold legOne
  split_ifs with ha hb
  · exact absurd (Fin.ext (by omega)) hab
  all_goals simp

/-- The slot with only the scalar `e` that the real slot used finds the real slot's subset, at
    any table that agrees with the real one on the pivot and the places. -/
private theorem oneHit_eq {L : Script.Legacy} {x : Fin (L.S + L.K) → Bytes}
    (hx : LegacySignOk L x) (i : Fin 4) (T : Finset (Fin L.K)) (f F : LegIdx L.K → Fin (2 ^ 256))
    (e : Fin (L.N i)) (X : Finset (Fin L.K)) (h : legHit L i (legSets L x i) T f = some (e, X))
    (hF : ∀ c, c = legPiv i ∨ c ∈ (legCand L i T).image legPlc → F c = f c) :
    legOneHit L i e (legScalar L x i e) T F = X := by
  have hdis : ∀ a b, a ≠ b → Disjoint (legSets L x i a) (legSets L x i b) :=
    fun a b hab => (hx i a).2.2 b hab
  obtain ⟨hXc, hacc, hmin⟩ := (legHit_eq_some L i _ hdis T f e X).mp h
  have hres : ∀ c, c = legPiv i ∨ c ∈ (legCand L i T).image legPlc →
      legRes F c = legRes f c := fun c hc => by rw [legRes, legRes, hF c hc]
  have hpiv := hres _ (Or.inl rfl)
  have hplc : ∀ X' ∈ legCand L i T, legRes F (legPlc X') = legRes f (legPlc X') :=
    fun X' hX' => hres _ (Or.inr (Finset.mem_image_of_mem _ hX'))
  have hsub : ∀ a, legOne L i e (legScalar L x i e) a ⊆ legSets L x i a := by
    intro a
    unfold legOne
    split_ifs with ha
    · rw [Fin.ext ha]
      exact subset_rfl
    · exact Finset.empty_subset _
  have hone : legHit L i (legOne L i e (legScalar L x i e)) T F = some (e, X) := by
    rw [legHit_eq_some L i _ (legOne_disj L i e _) T F e X]
    refine ⟨hXc, ?_, fun X' hX' hlt a => ?_⟩
    · rw [hpiv, hplc X hXc]
      simpa [legOne, legSets] using hacc
    · rw [hpiv, hplc X' hX']
      exact fun hm => hmin X' hX' hlt a (hsub a hm)
  rw [legOneHit, hone]
  rfl

/-! ## The table that the simulator builds -/

/-- The entries that slot `i` avoids, for the subsets `X i` of slots 1 to 3. -/
private def legT {K : ℕ} (X : Fin 4 → Finset (Fin K)) : Fin 4 → Finset (Fin K) :=
  ![∅, ∅, X 1, X 1 ∪ X 2]

/-- The places of slot `i`, for the subsets `X i` of slots 1 to 3. -/
private def legJ (L : Script.Legacy) (X : Fin 4 → Finset (Fin L.K)) (i : Fin 4) :
    Finset (LegIdx L.K) :=
  (legCand L i (legT X i)).image legPlc

private theorem legOver_of_mem {L : Script.Legacy} {i : Fin 4} {T : Finset (Fin L.K)}
    {g F : LegIdx L.K → Fin (2 ^ 256)} {c : LegIdx L.K}
    (h : c ∈ (legCand L i T).image legPlc) : legOver L i T g F c = g c :=
  ite_eq_left h

private theorem legOver_piv (L : Script.Legacy) (i : Fin 4) (T : Finset (Fin L.K))
    (g F : LegIdx L.K → Fin (2 ^ 256)) (k : Fin 4) :
    legOver L i T g F (legPiv k) = F (legPiv k) :=
  ite_eq_right (piv_not_mem i k T)

private theorem legDecode_equivFin {α : Type} (S : Finset α) (g : α) (hg : g ∈ S) (d : α) :
    legDecode S (S.equivFin ⟨g, hg⟩ : ℕ) d = g := by
  simp [legDecode]

/-- `legBuild` outputs `W` and the subsets `X`, when the decoded tables `G i` equal `W` on slot
    `i`'s places, `f₀` equals `W` off all places, and each slot with its one scalar finds `X i`
    at every table that agrees with `W` on its pivot and places. -/
private theorem legBuild_eq (L : Script.Legacy) (j : Fin 4 → ℕ) (s : Fin 4 → ZMod qS)
    (u : Fin 4 → ℕ) (f₀ W : LegIdx L.K → Fin (2 ^ 256)) (X : Fin 4 → Finset (Fin L.K))
    (G : Fin 4 → LegIdx L.K → Fin (2 ^ 256))
    (hd : ∀ i, legDecode (legSimSet L i (s i) (legT X i) (legRes f₀ (legPiv i))) (u i) f₀ = G i)
    (hX : ∀ i : Fin 4, i ≠ 0 → ∀ F : LegIdx L.K → Fin (2 ^ 256),
      (∀ c, c = legPiv i ∨ c ∈ legJ L X i → F c = W c) →
        legOneHit L i (j i) (s i) (legT X i) F = X i)
    (hG : ∀ i, ∀ c ∈ legJ L X i, G i c = W c)
    (hf : ∀ c, (∀ i, c ∉ legJ L X i) → f₀ c = W c) :
    legBuild L j s u f₀ = (W, ![X 1, X 2, X 3]) := by
  have hpv : ∀ k, f₀ (legPiv k) = W (legPiv k) := fun k => hf _ fun i => piv_not_mem i k _
  have hblk : ∀ (i : Fin 4) (F : LegIdx L.K → Fin (2 ^ 256)), F (legPiv i) = W (legPiv i) →
      (∀ c ∈ legJ L X i, F c = W c) → ∀ c, c = legPiv i ∨ c ∈ legJ L X i → F c = W c := by
    rintro i F h1 h2 c (rfl | hc)
    exacts [h1, h2 c hc]
  have hd0 : legDecode (legSimSet L 0 (s 0) ∅ (legRes f₀ (legPiv 0))) (u 0) f₀ = G 0 := hd 0
  have hd1 : legDecode (legSimSet L 1 (s 1) ∅ (legRes f₀ (legPiv 1))) (u 1) f₀ = G 1 := hd 1
  have hd2 : legDecode (legSimSet L 2 (s 2) (X 1) (legRes f₀ (legPiv 2))) (u 2) f₀ = G 2 := hd 2
  have hd3 : legDecode (legSimSet L 3 (s 3) (X 1 ∪ X 2) (legRes f₀ (legPiv 3))) (u 3) f₀ =
      G 3 := hd 3
  dsimp only [legBuild]
  rw [hd0, hd1]
  set F1 := legOver L 1 ∅ (G 1) (legOver L 0 ∅ (G 0) f₀) with hF1
  have e1 : legOneHit L 1 (j 1) (s 1) ∅ F1 = X 1 :=
    hX 1 (by decide) F1 (hblk 1 F1 (by simp only [hF1, legOver_piv, hpv])
      fun c hc => (legOver_of_mem hc).trans (hG 1 c hc))
  rw [e1, hd2]
  set F2 := legOver L 2 (X 1) (G 2) F1 with hF2
  have e2 : legOneHit L 2 (j 2) (s 2) (X 1) F2 = X 2 :=
    hX 2 (by decide) F2 (hblk 2 F2 (by simp only [hF2, hF1, legOver_piv, hpv])
      fun c hc => (legOver_of_mem hc).trans (hG 2 c hc))
  rw [e2, hd3]
  set F3 := legOver L 3 (X 1 ∪ X 2) (G 3) F2 with hF3
  have e3 : legOneHit L 3 (j 3) (s 3) (X 1 ∪ X 2) F3 = X 3 :=
    hX 3 (by decide) F3 (hblk 3 F3 (by simp only [hF3, hF2, hF1, legOver_piv, hpv])
      fun c hc => (legOver_of_mem hc).trans (hG 3 c hc))
  rw [e3]
  refine Prod.ext (funext fun c => ?_) rfl
  simp only [hF3, hF2, hF1, legOver]
  split_ifs with h3 h2 h1 h0
  · exact hG 3 c h3
  · exact hG 2 c h2
  · exact hG 1 c h1
  · exact hG 0 c h0
  · exact hf c fun i => by fin_cases i <;> assumption

/-! ## The arithmetic -/

private theorem theta_mul (L : Script.Legacy) (i : Fin 4) :
    legThetaSim L i * (((2 ^ 256) ^ legM L i *
        (2 ^ 256) ^ (Fintype.card (LegIdx L.K) - legM L i) : ℕ) : ℝ≥0∞) =
      ((L.N i * legNmax L i : ℕ) : ℝ≥0∞) := by
  unfold legThetaSim legNmax
  generalize (2 ^ 256 : ℕ) ^ legM L i - (qS - legA (L.D i)) ^ legM L i = D
  generalize (2 ^ 256 : ℕ) ^ (Fintype.card (LegIdx L.K) - legM L i) = Mn
  have h0 : (((2 ^ 256 : ℕ) ^ legM L i : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  generalize (2 ^ 256 : ℕ) ^ legM L i = Mm at h0
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv]
  calc (L.N i : ℝ≥0∞) * D * (Mm : ℝ≥0∞)⁻¹ * (Mm * Mn) =
      (L.N i : ℝ≥0∞) * D * Mn * ((Mm : ℝ≥0∞) * (Mm : ℝ≥0∞)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), mul_one]; ring

private theorem gamma_arith (L : Script.Legacy) (C : ℕ) (hpos : ∀ i, L.N i * legNmax L i ≠ 0) :
    (C : ℝ≥0∞)⁻¹ = (∏ i, legThetaSim L i) *
      (((∏ i, (2 ^ 256) ^ legM L i * (2 ^ 256) ^ (Fintype.card (LegIdx L.K) - legM L i) : ℕ) :
        ℝ≥0∞) / (((∏ i, L.N i * legNmax L i) * C : ℕ) : ℝ≥0∞)) := by
  have hP : (((∏ i, L.N i * legNmax L i : ℕ)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hpos i)
  rw [← mul_div_assoc, Nat.cast_prod, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun i _ => theta_mul L i, ← Nat.cast_prod, Nat.cast_mul, ← one_div,
    ← ENNReal.mul_div_mul_left 1 (C : ℝ≥0∞) hP (ENNReal.natCast_ne_top _), mul_one]

/-- **The simulator's mass on an outcome of the signer**, for pairwise distinct subset sizes. -/
theorem legSim_count (L : Script.Legacy)
    (htpos : ∀ j, 0 < L.t j) (hdist : Function.Injective L.t) (x : Fin (L.S + L.K) → Bytes)
    (hx : LegacySignOk L x) (w : LegacyDigests L.K) (r : (Fin 4 → ℕ) × (Fin 3 → Finset (Fin L.K)))
    (hr : legacyPick L (legSets L x) (legTab L.K w) = some r) :
    Pr{let w' ← $ᵗ (LegacyDigests L.K)}[w' = w] ≤ (∏ i, legThetaSim L i) *
      Pr{let z ← $ᵗ (LegZ L)}[legBuild L (fun i => z.1 i) (legSimScal L x fun i => z.1 i)
          (fun i => z.2.1 i) z.2.2 = (legTab L.K w, r.2) ∧
        (fun i : Fin 4 => L.off i + (z.1 i : ℕ)) = r.1] := by
  classical
  simp only [legacyPick, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨r0, h0, r1, h1, r2, h2, r3, h3, rfl⟩ := hr
  -- the subsets and the scalar indices of the four slots
  let X : Fin 4 → Finset (Fin L.K) := ![r0.2, r1.2, r2.2, r3.2]
  let e : Fin 4 → ℕ := ![r0.1, r1.1, r2.1, r3.1]
  have hhit : ∀ i, ∃ ei : Fin (L.N i), (ei : ℕ) = e i ∧
      legHit L i (legSets L x i) (legT X i) (legTab L.K w) = some (ei, X i) := by
    intro i
    fin_cases i
    exacts [⟨r0.1, rfl, h0⟩, ⟨r1.1, rfl, h1⟩, ⟨r2.1, rfl, h2⟩, ⟨r3.1, rfl, h3⟩]
  choose ei hei hhitE using hhit
  have hdis : ∀ i (a b : Fin (L.N i)), a ≠ b → Disjoint (legSets L x i a) (legSets L x i b) :=
    fun i a b hab => (hx i a).2.2 b hab
  have hmem : ∀ i, X i ∈ legCand L i (legT X i) := fun i => legHit_mem L i _ _ _ _ (hhitE i)
  have hc1 := card_of_mem_legCand (by decide : (1 : Fin 4) ≠ 0) (hmem 1)
  have hc2 := card_of_mem_legCand (by decide : (2 : Fin 4) ≠ 0) (hmem 2)
  have hTcard : ∀ i, (legT X i).card = L.G i := by
    intro i
    fin_cases i
    · show (∅ : Finset (Fin L.K)).card = L.G 0
      rfl
    · show (∅ : Finset (Fin L.K)).card = L.G 1
      rfl
    · show (X 1).card = L.G 2
      rw [hc1.1]
      rfl
    · have hd : Disjoint (X 1) (X 2) := hc2.2.symm
      show (X 1 ∪ X 2).card = L.G 3
      rw [Finset.card_union_of_disjoint hd, hc1.1, hc2.1]
      rfl
  have hJcard : ∀ i, (legJ L X i).card = legM L i := fun i => by
    rw [legJ, Finset.card_image_of_injective _ legPlc_injective', legCand_card L i _ (hTcard i)]
  have hJdisj : ∀ i k, i ≠ k → Disjoint (legJ L X i) (legJ L X k) :=
    fun i k hik => plc_disjoint L htpos hdist hik _ _
  -- the sets that the simulator indexes
  let S : (i : Fin 4) → Finset (LegIdx L.K → Fin (2 ^ 256)) := fun i =>
    legSimSet L i (legScalar L x i (ei i)) (legT X i) (legRes (legTab L.K w) (legPiv i))
  have hS : ∀ i, (S i).card ≤ legNmax L i := fun i =>
    card_simSet_le L i _ _ _ (hTcard i) (hx i (ei i)).2.1
  have hGS : ∀ i g, (∀ c ∈ legJ L X i, g c = legTab L.K w c) → g ∈ S i := by
    intro i g hg
    obtain ⟨hXc, hacc, -⟩ := (legHit_eq_some L i _ (hdis i) _ _ _ _).mp (hhitE i)
    have hres : legRes g (legPlc (X i)) = legRes (legTab L.K w) (legPlc (X i)) := by
      rw [legRes, legRes, hg _ (Finset.mem_image_of_mem _ hXc)]
    simp only [S, legSimSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨X i, hXc, ?_⟩
    rw [hres]
    exact hacc
  have hNmax : ∀ i, 0 < legNmax L i := fun i =>
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨_, hGS i _ fun _ _ => rfl⟩) (hS i)
  have hZ : Fintype.card (LegZ L) =
      (∏ i, L.N i * legNmax L i) * Fintype.card (LegIdx L.K → Fin (2 ^ 256)) := by
    have h1 : Fintype.card ((i : Fin 4) → Fin (L.N i - 1 + 1)) = ∏ i, L.N i := by
      rw [Fintype.card_pi]
      exact Finset.prod_congr rfl fun i _ => by
        rw [Fintype.card_fin]
        have := (ei i).isLt
        omega
    have h2 : Fintype.card ((i : Fin 4) → Fin (legNmax L i - 1 + 1)) = ∏ i, legNmax L i := by
      rw [Fintype.card_pi]
      exact Finset.prod_congr rfl fun i _ => by
        rw [Fintype.card_fin]
        have := hNmax i
        omega
    rw [Fintype.card_prod, Fintype.card_prod, h1, h2, Finset.prod_mul_distrib, mul_assoc]
  -- the draws: the real scalar indices, the index of each slot's table, the table off the places
  let jz : (i : Fin 4) → Fin (L.N i - 1 + 1) := fun i =>
    ⟨ei i, by have := (ei i).isLt; omega⟩
  let uz : (Fin 4 → LegIdx L.K → Fin (2 ^ 256)) → (i : Fin 4) → Fin (legNmax L i - 1 + 1) :=
    fun G i => if h : G i ∈ S i then
      Fin.castLE (by have := hS i; omega) ((S i).equivFin ⟨G i, h⟩) else 0
  have huz : ∀ G i (h : G i ∈ S i), (uz G i : ℕ) = (S i).equivFin ⟨G i, h⟩ := by
    intro G i h
    simp only [uz, h, ↓reduceDIte, Fin.val_castLE]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, SampleableType.prEvent_uniformSample,
    Fintype.card_congr (legTab L.K), hZ]
  calc _ = (∏ i, legThetaSim L i) *
        ((((Finset.univ.filter fun f : LegIdx L.K → Fin (2 ^ 256) =>
            ∀ c ∈ (Finset.univ.biUnion (legJ L X))ᶜ, f c = legTab L.K w c) ×ˢ
          Fintype.piFinset fun i => Finset.univ.filter fun g : LegIdx L.K → Fin (2 ^ 256) =>
            ∀ c ∈ legJ L X i, g c = legTab L.K w c).card : ℝ≥0∞) /
          (((∏ i, L.N i * legNmax L i) * Fintype.card (LegIdx L.K → Fin (2 ^ 256)) : ℕ) :
            ℝ≥0∞)) := by
        rw [card_dom (legJ L X) _ hJdisj]
        simp only [hJcard, Fintype.card_fin]
        exact gamma_arith L _ fun i => Nat.mul_ne_zero (ei i).pos.ne' (hNmax i).ne'
    _ ≤ _ := by
      gcongr
      refine Finset.card_le_card_of_injOn (fun p => ((jz, uz p.2, p.1) : LegZ L)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, Fintype.mem_piFinset] at hp
        have hf : ∀ c, (∀ i, c ∉ legJ L X i) → p.1 c = legTab L.K w c := fun c hc =>
          hp.1 c (by simpa using hc)
        have hG : ∀ i, ∀ c ∈ legJ L X i, p.2 i c = legTab L.K w c := hp.2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, legBuild_eq L _ _ _ p.1 (legTab L.K w) X p.2 (fun i => ?_)
          (fun i _ F hF => oneHit_eq hx i (legT X i) _ F (ei i) (X i) (hhitE i) hF) hG hf,
          funext fun i => ?_⟩
        · have hpv : legRes p.1 (legPiv i) = legRes (legTab L.K w) (legPiv i) := by
            rw [legRes, legRes, hf _ fun k => piv_not_mem k i _]
          have hm := hGS i _ (hG i)
          rw [hpv]
          show legDecode (S i) (uz p.2 i : ℕ) p.1 = p.2 i
          rw [huz p.2 i hm]
          exact legDecode_equivFin (S i) (p.2 i) hm p.1
        · show L.off i + (ei i : ℕ) = _
          rw [hei i]
          fin_cases i <;> rfl
      · rintro ⟨f, G⟩ hp ⟨f', G'⟩ hp' heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, Fintype.mem_piFinset] at hp hp'
        simp only [Prod.mk.injEq] at heq
        obtain ⟨-, hu, rfl⟩ := heq
        refine Prod.ext rfl (funext fun i => ?_)
        have hm := hGS i _ (hp.2 i)
        have hm' := hGS i _ (hp'.2 i)
        have h1 := congrArg Fin.val (congrFun hu i)
        rw [huz G i hm, huz G' i hm'] at h1
        exact congrArg Subtype.val ((S i).equivFin.injective (Fin.ext h1))

end Introspection.PQSB
