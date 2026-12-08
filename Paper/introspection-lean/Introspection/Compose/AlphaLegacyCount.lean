import Introspection.Compose.AlphaLegacyBasic

/-! The forgery bound of PQSB-legacy with fixed selections, as a probability over the digests
    (slice CL).

    `prob_fixed_le`: for uniform 256-bit digests `w`, the probability that each slot `i` passes
    the relaxed predicate with the scalar `s i` at the digest pair `z0 = w (a0 i)`,
    `z1 = w (a1 i)` modulo `q` (`SIGHASH_ALL`, the other hash types from the same script
    codes), the eight script codes `a0 i`, `a1 i` distinct, is at most
    `∏_i (accNum (D i) / q^2 + 2 modBias) = ∏_i (p_{D_i} + Δ_{D_i} + 2 modBias)`:
    `pqsb-lean`'s `lemma1_secp` for each slot (Section 7.2.2, "all selections are fixed": no
    assignment factor), and the bias of the slot's two digests modulo `q`.

    Proof. The eight script codes are distinct (`hinj`), so the four slots read disjoint
    coordinates of the uniform table `w`. The coordinates of a uniform table at an injective
    family of addresses are a uniform table (`prEvent_comp_inj`: an `Equiv` of function spaces
    and the first marginal of a uniform pair), the pairs of the slots are independent
    (`prEvent_pi_eq`: a count over `Fintype.piFinset`), and `prEvent_slots_le` is the product
    bound. Per slot (`slot_bound`): `RelaxedAccepts` reads its `y0, y1` only off `v = 1`
    (`relaxed_congr`), so for fixed other values the event is that of `lemma1_secp` at the pair
    `(z0, z1)` modulo `q` (`pair_bound`): the pairs below `q` inject into the accepted pairs,
    at most `accNum (D i)`, and the pairs with a digest of at least `q` are at most
    `2 (2^256 - q) 2^256`, so the probability is at most
    `accNum / 2^512 + 2 modBias ≤ accNum / q^2 + 2 modBias`.

    `legacy_alpha_124`: at the lengths `(56, 56, 56, 56)` of the 124-bit layout,
    `α ≤ 2^-123.999`. `pqsb-lean`'s `legacy_target_124` brackets `∏ accNum / q^8` in
    `(2^-124.001, 2^-123.999)` with no margin stated; `cert124` is a new certificate by
    `decide +kernel` with the bias:
    `((accNum 56 * 2^256 + 2 * (2^256 - q) * q^2) ^ 4) ^ 1000 * 2^123999 <
    ((q^2 * 2^256) ^ 4) ^ 1000`. `slot_eq` writes a slot over the common denominator
    `q^2 * 2^256`, and `alpha_pow_le` takes the `1000`-th root in `ℝ≥0∞`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

/-! ## Independence of the slots -/

/-- The coordinates of a uniform table at an injective family of addresses are a uniform
    table. -/
private theorem prEvent_comp_inj {Addr ι T : Type} [Fintype Addr] [DecidableEq Addr] [Fintype ι]
    [SampleableType T] [SampleableType (Addr → T)] [SampleableType (ι → T)] (e : ι → Addr)
    (he : Function.Injective e) (Q : (ι → T) → Prop) :
    Pr{let f ← $ᵗ (Addr → T)}[Q (f ∘ e)] = Pr{let g ← $ᵗ (ι → T)}[Q g] := by
  classical
  let p : Addr → Prop := fun x => x ∈ Set.range e
  let σ := Equiv.piEquivPiSubtypeProd p (fun _ => T)
  let ρ : ({x // p x} → T) ≃ (ι → T) :=
    Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl T)
  have h1 := SampleableType.prEvent_uniformSample_equiv σ (fun z => Q (ρ z.1))
  have h2 := SampleableType.prEvent_uniformSample_fst (β := {x // ¬ p x} → T)
    (fun g' => Q (ρ g'))
  have h3 := SampleableType.prEvent_uniformSample_equiv ρ Q
  exact h1.trans (h2.trans h3)

/-- A tuple of pairs, from the two halves of a table indexed by a sum. -/
private def pairEquiv (n : ℕ) (T : Type) : (Fin n ⊕ Fin n → T) ≃ (Fin n → T × T) where
  toFun g i := (g (Sum.inl i), g (Sum.inr i))
  invFun h := Sum.elim (fun i => (h i).1) fun i => (h i).2
  left_inv g := by funext x; cases x <;> rfl
  right_inv h := by funext i; rfl

/-- The coordinates of a uniform tuple are independent. -/
private theorem prEvent_pi_eq {X : Type} [SampleableType X] [Fintype X] {n : ℕ}
    [SampleableType (Fin n → X)] (Q : Fin n → X → Prop) :
    Pr{let h ← $ᵗ (Fin n → X)}[∀ i, Q i (h i)] = ∏ i, Pr{let x ← $ᵗ X}[Q i x] := by
  classical
  have hset : (Finset.univ.filter fun h : Fin n → X => ∀ i, Q i (h i)) =
      Fintype.piFinset fun i => Finset.univ.filter (Q i) := by
    ext h
    simp [Fintype.mem_piFinset]
  simp only [SampleableType.prEvent_uniformSample]
  rw [hset, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  simp only [Nat.cast_prod, Nat.cast_pow, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

/-- Slots at distinct addresses of a uniform table are independent. -/
private theorem prEvent_slots_le {Addr T : Type} [Fintype Addr] [DecidableEq Addr]
    [SampleableType T] [Fintype T] [SampleableType (Addr → T)] {n : ℕ} (a0 a1 : Fin n → Addr)
    (hinj : Function.Injective (Sum.elim a0 a1)) (P : Fin n → T → T → Prop) (ε : Fin n → ℝ≥0∞)
    (hP : ∀ i, Pr{let z ← $ᵗ (T × T)}[P i z.1 z.2] ≤ ε i) :
    Pr{let f ← $ᵗ (Addr → T)}[∀ i, P i (f (a0 i)) (f (a1 i))] ≤ ∏ i, ε i := by
  have h1 := prEvent_comp_inj (T := T) (Sum.elim a0 a1) hinj
    (fun g => ∀ i, P i (g (Sum.inl i)) (g (Sum.inr i)))
  have h2 := SampleableType.prEvent_uniformSample_equiv (pairEquiv n T)
    (fun h : Fin n → T × T => ∀ i, P i (h i).1 (h i).2)
  have h3 := prEvent_pi_eq (X := T × T) (fun i z => P i z.1 z.2)
  exact le_of_eq_of_le (h1.trans h2)
    (h3.le.trans (Finset.prod_le_prod fun i _ => hP i))

/-! ## One slot -/

/-- `RelaxedAccepts` reads the digests of the other hash types only off `v = 1`. -/
private theorem relaxed_congr {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt) (D : ℕ) (s : ZMod qS)
    {y0 y0' y1 y1' : Fin 256 → ZMod qS} (h0 : ∀ j, j ≠ 1 → y0 j = y0' j)
    (h1 : ∀ j, j ≠ 1 → y1 j = y1' j) (z0 z1 : ZMod qS) :
    _root_.PQSB.RelaxedAccepts C D s y0 y1 z0 z1 ↔
      _root_.PQSB.RelaxedAccepts C D s y0' y1' z0 z1 := by
  have e0 : ∀ v z, _root_.PQSB.dig y0 v z = _root_.PQSB.dig y0' v z := fun v z => by
    unfold _root_.PQSB.dig
    split_ifs with hv
    · rfl
    · exact h0 v hv
  have e1 : ∀ v z, _root_.PQSB.dig y1 v z = _root_.PQSB.dig y1' v z := fun v z => by
    unfold _root_.PQSB.dig
    split_ifs with hv
    · rfl
    · exact h1 v hv
  unfold _root_.PQSB.RelaxedAccepts
  simp only [e0, e1]

/-- Two tables of digests as the digests at `1` and the other digests. -/
private def digestJoin (B : Type) :
    (B × B) × (({j : Fin 256 // j ≠ 1} → B) × ({j : Fin 256 // j ≠ 1} → B)) ≃
      (Fin 256 → B) × (Fin 256 → B) where
  toFun x := (fun j => if h : j = 1 then x.1.1 else x.2.1 ⟨j, h⟩,
    fun j => if h : j = 1 then x.1.2 else x.2.2 ⟨j, h⟩)
  invFun z := ((z.1 1, z.2 1), (fun j => z.1 j, fun j => z.2 j))
  left_inv x := by
    obtain ⟨⟨a, b⟩, u, v⟩ := x
    refine Prod.ext (Prod.ext (by simp) (by simp))
      (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · simp [j.2]
    · simp [j.2]
  right_inv z := by
    obtain ⟨u, v⟩ := z
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases h : j = 1 <;> simp [h]
    · by_cases h : j = 1 <;> simp [h]

open scoped Classical in
/-- The pairs of digests below `N` that pass the relaxed predicate modulo `q`: at most the
    accepted pairs modulo `q` (`A`, the bound of `lemma1_secp`), and the pairs with a digest of
    at least `q`. -/
private theorem pair_card {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt) (N : ℕ) (hN : qS ≤ N) (D : ℕ)
    (s : ZMod qS) (y0 y1 : Fin 256 → ZMod qS) (A : ℕ)
    (hS : (Finset.univ.filter fun x : ZMod qS × ZMod qS =>
      _root_.PQSB.RelaxedAccepts C D s y0 y1 x.1 x.2).card ≤ A) :
    (Finset.univ.filter fun z : Fin N × Fin N =>
        _root_.PQSB.RelaxedAccepts C D s y0 y1 ((z.1 : ℕ) : ZMod qS) ((z.2 : ℕ) : ZMod qS)).card ≤
      A + 2 * (N - qS) * N := by
  have hcard : (Finset.univ.filter fun a : Fin N => qS ≤ (a : ℕ)).card ≤ N - qS := by
    have h := Finset.card_le_card_of_injOn
      (s := Finset.univ.filter fun a : Fin N => qS ≤ (a : ℕ)) (t := Finset.range (N - qS))
      (fun a => (a : ℕ) - qS)
      (fun a ha => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_coe, Finset.mem_range]
        have := a.2
        omega)
      (fun a ha b hb hab => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by simp only at hab; omega))
    rwa [Finset.card_range] at h
  -- the pairs below `q` inject into the accepted pairs modulo `q`
  have hF1 : (Finset.univ.filter fun z : Fin N × Fin N =>
      (z.1 : ℕ) < qS ∧ (z.2 : ℕ) < qS ∧
        _root_.PQSB.RelaxedAccepts C D s y0 y1 ((z.1 : ℕ) : ZMod qS) ((z.2 : ℕ) : ZMod qS)).card ≤
      A := by
    refine le_trans (Finset.card_le_card_of_injOn
      (t := Finset.univ.filter fun x : ZMod qS × ZMod qS =>
        _root_.PQSB.RelaxedAccepts C D s y0 y1 x.1 x.2)
      (fun z => (((z.1 : ℕ) : ZMod qS), ((z.2 : ℕ) : ZMod qS))) (fun z hz => ?_)
      (fun z hz z' hz' h => ?_)) hS
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.2.2
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      simp only [Prod.mk.injEq] at h
      have e1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h.1
      have e2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h.2
      rw [Nat.mod_eq_of_lt hz.1, Nat.mod_eq_of_lt hz'.1] at e1
      rw [Nat.mod_eq_of_lt hz.2.1, Nat.mod_eq_of_lt hz'.2.1] at e2
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  have hsub : (Finset.univ.filter fun z : Fin N × Fin N =>
        _root_.PQSB.RelaxedAccepts C D s y0 y1 ((z.1 : ℕ) : ZMod qS) ((z.2 : ℕ) : ZMod qS)) ⊆
      (Finset.univ.filter fun z : Fin N × Fin N =>
        (z.1 : ℕ) < qS ∧ (z.2 : ℕ) < qS ∧
          _root_.PQSB.RelaxedAccepts C D s y0 y1 ((z.1 : ℕ) : ZMod qS) ((z.2 : ℕ) : ZMod qS)) ∪
      ((Finset.univ.filter (fun a : Fin N => qS ≤ (a : ℕ))) ×ˢ (Finset.univ : Finset (Fin N)) ∪
        (Finset.univ : Finset (Fin N)) ×ˢ
          (Finset.univ.filter (fun a : Fin N => qS ≤ (a : ℕ)))) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, and_true] at hz ⊢
    by_cases h1 : (z.1 : ℕ) < qS
    · by_cases h2 : (z.2 : ℕ) < qS
      · exact Or.inl ⟨h1, h2, hz⟩
      · exact Or.inr (Or.inr (not_lt.mp h2))
    · exact Or.inr (Or.inl (not_lt.mp h1))
  have h2 : ((Finset.univ.filter (fun a : Fin N => qS ≤ (a : ℕ))) ×ˢ
      (Finset.univ : Finset (Fin N))).card ≤ (N - qS) * N := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hcard
  have h3 : ((Finset.univ : Finset (Fin N)) ×ˢ
      (Finset.univ.filter (fun a : Fin N => qS ≤ (a : ℕ)))).card ≤ (N - qS) * N := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hcard
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ A + ((N - qS) * N + (N - qS) * N) := Nat.add_le_add hF1 (Nat.add_le_add h2 h3)
    _ = A + 2 * (N - qS) * N := by ring

/-- The relaxed predicate at two uniform 256-bit digests reduced modulo `q`. -/
private theorem pair_bound {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS) (D : ℕ) (s : ZMod qS)
    (y0 y1 : Fin 256 → ZMod qS) :
    Pr{let z ← $ᵗ (Fin (2 ^ 256) × Fin (2 ^ 256))}[_root_.PQSB.RelaxedAccepts C D s y0 y1
        ((z.1 : ℕ) : ZMod qS) ((z.2 : ℕ) : ZMod qS)] ≤
      (_root_.PQSB.accNum D : ℝ≥0∞) / (qS : ℝ≥0∞) ^ 2 + 2 * modBias := by
  classical
  have hN0 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hNt : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hqN : (qS : ℝ≥0∞) ≤ 2 ^ 256 := by exact_mod_cast _root_.PQSB.secpQ_range.2.le
  have hsq : (qS : ℝ≥0∞) ^ 2 ≤ 2 ^ 256 * 2 ^ 256 := by rw [sq]; exact mul_le_mul' hqN hqN
  have hcnt := pair_card hq C (2 ^ 256) _root_.PQSB.secpQ_range.2.le D s y0 y1 _
    (_root_.PQSB.lemma1_secp C hr hc D s y0 y1)
  rw [SampleableType.prEvent_uniformSample, Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ ((_root_.PQSB.accNum D + 2 * (2 ^ 256 - qS) * 2 ^ 256 : ℕ) : ℝ≥0∞) /
          ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞) := ENNReal.div_le_div_right (Nat.cast_le.mpr hcnt) _
    _ = (_root_.PQSB.accNum D : ℝ≥0∞) / ((2 ^ 256 : ℝ≥0∞) * 2 ^ 256) + 2 * modBias := by
        unfold modBias
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ hN0 hNt, mul_div_assoc]
    _ ≤ _ := add_le_add (ENNReal.div_le_div_left hsq _) le_rfl

/-- One slot of PQSB-legacy at two uniform tables of 256-bit digests. -/
private theorem slot_bound {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (hq : Fact (Nat.Prime qS)) (C : _root_.PQSB.CurveData qS Pt)
    (hr : C.r.val = _root_.PQSB.secpR) (hc : C.c = _root_.PQSB.secpP - qS) (D : ℕ) (s : ZMod qS) :
    Pr{let z ← $ᵗ ((Fin 256 → Fin (2 ^ 256)) × (Fin 256 → Fin (2 ^ 256)))}[
      _root_.PQSB.RelaxedAccepts C D s (fun j => ((z.1 j : ℕ) : ZMod qS))
        (fun j => ((z.2 j : ℕ) : ZMod qS)) ((z.1 1 : ℕ) : ZMod qS) ((z.2 1 : ℕ) : ZMod qS)] ≤
      (_root_.PQSB.accNum D : ℝ≥0∞) / (qS : ℝ≥0∞) ^ 2 + 2 * modBias := by
  have h := SampleableType.prEvent_uniformSample_equiv (digestJoin (Fin (2 ^ 256)))
    (fun z : (Fin 256 → Fin (2 ^ 256)) × (Fin 256 → Fin (2 ^ 256)) =>
      _root_.PQSB.RelaxedAccepts C D s (fun j => ((z.1 j : ℕ) : ZMod qS))
        (fun j => ((z.2 j : ℕ) : ZMod qS)) ((z.1 1 : ℕ) : ZMod qS) ((z.2 1 : ℕ) : ZMod qS))
  refine h.symm.le.trans ?_
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_snd _ fun y => ?_
  refine le_trans (prEvent_mono _ _ (fun x : Fin (2 ^ 256) × Fin (2 ^ 256) =>
    _root_.PQSB.RelaxedAccepts C D s
      (fun j => if h : j = 1 then 0 else ((y.1 ⟨j, h⟩ : ℕ) : ZMod qS))
      (fun j => if h : j = 1 then 0 else ((y.2 ⟨j, h⟩ : ℕ) : ZMod qS))
      ((x.1 : ℕ) : ZMod qS) ((x.2 : ℕ) : ZMod qS)) fun x hx => ?_)
    (pair_bound hq C hr hc D s _ _)
  have e1 : (digestJoin (Fin (2 ^ 256)) (x, y)).1 1 = x.1 := by simp [digestJoin]
  have e2 : (digestJoin (Fin (2 ^ 256)) (x, y)).2 1 = x.2 := by simp [digestJoin]
  rw [e1, e2] at hx
  refine (relaxed_congr hq C D s ?_ ?_ _ _).mp hx
  · intro j hj
    simp [digestJoin, hj]
  · intro j hj
    simp [digestJoin, hj]

/-- The four slots of PQSB-legacy at eight distinct script codes. -/
theorem prob_fixed_le (hq : Fact (Nat.Prime qS)) {Pt : Type} [AddCommGroup Pt]
    [Module (ZMod qS) Pt] (C : _root_.PQSB.CurveData qS Pt) (hr : C.r.val = _root_.PQSB.secpR)
    (hc : C.c = _root_.PQSB.secpP - qS) {K : ℕ} (D : Fin 4 → ℕ) (s : Fin 4 → ZMod qS)
    (a0 a1 : Fin 4 → Fin 5 × Finset (Fin K)) (hinj : Function.Injective (Sum.elim a0 a1)) :
    Pr{let w ← $ᵗ (LegacyDigests K)}[∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s i)
        (legDig w (a0 i).1 (a0 i).2) (legDig w (a1 i).1 (a1 i).2)
        (legDig w (a0 i).1 (a0 i).2 1) (legDig w (a1 i).1 (a1 i).2 1)] ≤
      ∏ i, ((_root_.PQSB.accNum (D i) : ℝ≥0∞) / (qS : ℝ≥0∞) ^ 2 + 2 * modBias) := by
  have h := SampleableType.prEvent_uniformSample_equiv
    (Equiv.curry (Fin 5) (Finset (Fin K)) (Fin 256 → Fin (2 ^ 256)))
    (fun w : LegacyDigests K => ∀ i, _root_.PQSB.RelaxedAccepts C (D i) (s i)
        (legDig w (a0 i).1 (a0 i).2) (legDig w (a1 i).1 (a1 i).2)
        (legDig w (a0 i).1 (a0 i).2 1) (legDig w (a1 i).1 (a1 i).2 1))
  refine h.symm.le.trans ?_
  have hs := prEvent_slots_le (Addr := Fin 5 × Finset (Fin K)) (T := Fin 256 → Fin (2 ^ 256))
    a0 a1 hinj
    (fun i u v => _root_.PQSB.RelaxedAccepts C (D i) (s i) (fun j => ((u j : ℕ) : ZMod qS))
      (fun j => ((v j : ℕ) : ZMod qS)) ((u 1 : ℕ) : ZMod qS) ((v 1 : ℕ) : ZMod qS))
    (fun i => (_root_.PQSB.accNum (D i) : ℝ≥0∞) / (qS : ℝ≥0∞) ^ 2 + 2 * modBias)
    (fun i => slot_bound hq C hr hc (D i) (s i))
  exact hs

/-! ## The 124-bit target -/

/-- The root of the certificate: `(A / B)^4 ≤ 2^-123.999` from `(A^4)^1000 * 2^123999 <
    (B^4)^1000`. -/
private theorem alpha_pow_le (A B : ℕ) (h : (A ^ 4) ^ 1000 * 2 ^ 123999 < (B ^ 4) ^ 1000) :
    ((A : ℝ≥0∞) / (B : ℝ≥0∞)) ^ 4 ≤ (2 : ℝ≥0∞) ^ (-(123999 / 1000 : ℝ)) := by
  have h2t : (2 : ℝ≥0∞) ^ 123999 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have h2z : (2 : ℝ≥0∞) ^ 123999 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hE : ((A : ℝ≥0∞) ^ 4) ^ 1000 * 2 ^ 123999 ≤ ((B : ℝ≥0∞) ^ 4) ^ 1000 := by
    exact_mod_cast h.le
  refine (ENNReal.rpow_le_rpow_iff (z := (1000 : ℝ)) (by norm_num)).mp ?_
  rw [← ENNReal.rpow_mul, show (-(123999 / 1000 : ℝ)) * 1000 = -((123999 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_neg, ENNReal.rpow_natCast,
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  calc ((A : ℝ≥0∞) ^ 4) ^ 1000
      = ((A : ℝ≥0∞) ^ 4) ^ 1000 * 2 ^ 123999 * ((2 : ℝ≥0∞) ^ 123999)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel h2z h2t, mul_one]
    _ ≤ ((B : ℝ≥0∞) ^ 4) ^ 1000 * ((2 : ℝ≥0∞) ^ 123999)⁻¹ := mul_le_mul_left hE _
    _ = ((2 : ℝ≥0∞) ^ 123999)⁻¹ * ((B : ℝ≥0∞) ^ 4) ^ 1000 := mul_comm _ _

/-- One slot's bound over the common denominator `q^2 * 2^256`. -/
private theorem slot_eq (a : ℕ) :
    (a : ℝ≥0∞) / (qS : ℝ≥0∞) ^ 2 + 2 * modBias =
      ((a * 2 ^ 256 + 2 * (2 ^ 256 - qS) * qS ^ 2 : ℕ) : ℝ≥0∞) /
        ((qS ^ 2 * 2 ^ 256 : ℕ) : ℝ≥0∞) := by
  have hq0 : (qS : ℝ≥0∞) ^ 2 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast _root_.PQSB.secpQ_pos.ne')
  have hqt : (qS : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hN0 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hNt : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  unfold modBias
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ hN0 hNt,
    mul_comm ((qS : ℝ≥0∞) ^ 2) (2 ^ 256), ENNReal.mul_div_mul_right _ _ hq0 hqt, mul_div_assoc]

/-- The kernel certificate of the 124-bit layout, with the bias. -/
private theorem cert124 :
    ((_root_.PQSB.accNum 56 * 2 ^ 256 + 2 * (2 ^ 256 - qS) * qS ^ 2) ^ 4) ^ 1000 * 2 ^ 123999 <
      ((qS ^ 2 * 2 ^ 256) ^ 4) ^ 1000 := by
  decide +kernel

/-- The forgery target of the 124-bit layout, `α ≤ 2^-123.999`. -/
theorem legacy_alpha_124 (L : Script.Legacy) (hD : L.D = ![56, 56, 56, 56]) :
    legacyAlpha L ≤ (2 : ℝ≥0∞) ^ (-(123999 / 1000 : ℝ)) := by
  have hprod : legacyAlpha L =
      ((_root_.PQSB.accNum 56 : ℝ≥0∞) / (qS : ℝ≥0∞) ^ 2 + 2 * modBias) ^ 4 := by
    unfold legacyAlpha
    have : ∀ i, L.D i = 56 := fun i => by rw [hD]; fin_cases i <;> rfl
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, slot_eq]
  exact alpha_pow_le _ _ cert124

end Introspection.PQSB
