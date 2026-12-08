import Introspection.Compose.AlphaPool
import Introspection.Compose.Sim

/-! `Γ = 2^(h+1)` for a lock with a pool rule (`pool_simulatable`), the part that reads no lock:
    counting (`dominates_of_fibres`), the `u`-th element of an acceptance set (`nth`) and the
    lift of a residue to 256 bits (`liftN`, `wFrom`). Used by `PoolSimDraws.lean` and
    `PoolSimFibres.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace PoolSim

/-! ## Counting -/

/-- A simulator whose output `out r` over a uniform draw `r` covers the successful digests
    `A`, with at most `n` draws to a digest, dominates a round: the digests of a round that
    satisfy `F` are at most `n` times the success probability times the probability that the
    simulated digests satisfy `F`. -/
theorem dominates_of_fibres {Dr W : Type} [SampleableType Dr] [SampleableType W]
    (out : Dr → W) (A F : W → Prop) (hFA : ∀ w, F w → A w) (n : ℕ)
    (hout : ∀ r, A (out r)) (hsurj : ∀ w, A w → ∃ r, out r = w)
    (hfib : ∀ w, Nat.card {r // out r = w} ≤ n) :
    Pr{let w ← $ᵗ W}[F w] ≤
      (n : ℝ≥0∞) * Pr{let w ← $ᵗ W}[A w] * Pr{let r ← $ᵗ Dr}[F (out r)] := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let : Fintype Dr := Fintype.ofFinite Dr
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample]
  have h1 : (Finset.univ.filter F).card ≤ (Finset.univ.filter fun r => F (out r)).card :=
    Finset.card_le_card_of_surjOn out fun w hw => by
      have hw' : F w := by simpa using hw
      obtain ⟨r, hr⟩ := hsurj w (hFA w hw')
      exact ⟨r, by simpa [hr] using hw', hr⟩
  have h2 : Fintype.card Dr ≤ n * (Finset.univ.filter A).card := by
    have hc := Finset.card_le_mul_card_image (f := out) Finset.univ n fun w _ => by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      simpa [Finset.filter_congr_decidable] using hfib w
    refine hc.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun w hw => ?_))
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hw
    simpa using hout r
  have hD : (Fintype.card Dr : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD' : (Fintype.card Dr : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have key : ((Finset.univ.filter F).card : ℝ≥0∞) * Fintype.card Dr ≤
      n * (Finset.univ.filter A).card * (Finset.univ.filter fun r => F (out r)).card := by
    exact_mod_cast (Nat.mul_le_mul h1 h2).trans_eq (by ring)
  simp only [div_eq_mul_inv]
  calc ((Finset.univ.filter F).card : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹
      = ((Finset.univ.filter F).card * Fintype.card Dr) *
          ((Fintype.card Dr : ℝ≥0∞)⁻¹ * (Fintype.card W : ℝ≥0∞)⁻¹) := by
        rw [mul_assoc, ← mul_assoc (Fintype.card Dr : ℝ≥0∞), ENNReal.mul_inv_cancel hD hD',
          one_mul]
    _ ≤ (n * (Finset.univ.filter A).card * (Finset.univ.filter fun r => F (out r)).card) *
          ((Fintype.card Dr : ℝ≥0∞)⁻¹ * (Fintype.card W : ℝ≥0∞)⁻¹) := by gcongr
    _ = _ := by ring

/-- The `u`-th element of the finite set `S` in a fixed enumeration. -/
noncomputable def nth (S : Finset (ZMod qS)) (u : ℕ) : ZMod qS := S.toList.getD u 0

private theorem nth_eq {S : Finset (ZMod qS)} {u : ℕ} (hu : u < S.card) :
    nth S u = S.toList[u]'(by simpa using hu) := by
  rw [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hu),
    Option.getD_some]

theorem nth_mem {S : Finset (ZMod qS)} {u : ℕ} (hu : u < S.card) : nth S u ∈ S := by
  rw [nth_eq hu]
  exact Finset.mem_toList.mp (List.getElem_mem _)

theorem nth_inj {S : Finset (ZMod qS)} {u u' : ℕ} (hu : u < S.card) (hu' : u' < S.card)
    (h : nth S u = nth S u') : u = u' := by
  rw [nth_eq hu, nth_eq hu'] at h
  exact (S.nodup_toList.getElem_inj_iff).mp h

theorem exists_nth {S : Finset (ZMod qS)} {x : ZMod qS} (hx : x ∈ S) :
    ∃ u, u < S.card ∧ nth S u = x := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
  exact ⟨u, by simpa using hu, nth_eq (by simpa using hu)⟩

/-! ## The simulated digests -/

/-- The 256-bit value of the residue `x` that the simulator outputs: `x + q` when `b` is set and
    it fits in 256 bits, `x` otherwise. -/
def liftN (x : ZMod qS) (b : Bool) : ℕ :=
  x.val + if b = true ∧ x.val + qS < 2 ^ 256 then qS else 0

private theorem liftN_lt (x : ZMod qS) (b : Bool) : liftN x b < 2 ^ 256 := by
  have hx : x.val < qS := ZMod.val_lt x
  have hq := _root_.PQSB.secpQ_range.2
  unfold liftN
  split_ifs with h
  · exact h.2
  · omega

private theorem liftN_cast (x : ZMod qS) (b : Bool) : ((liftN x b : ℕ) : ZMod qS) = x := by
  unfold liftN
  split_ifs <;> simp

/-- Every 256-bit value is a lift of its residue, for the bit that says whether it is at least
    `q`. -/
theorem liftN_of_lt {y : ℕ} (hy : y < 2 ^ 256) :
    liftN (y : ZMod qS) (decide (qS ≤ y)) = y := by
  have h2 : 2 ^ 256 < 2 * qS := by
    have := _root_.PQSB.secpQ_gt
    omega
  have hv : (y : ZMod qS).val = y % qS := ZMod.val_natCast qS y
  unfold liftN
  rw [hv]
  by_cases hyq : qS ≤ y
  · have hm : y % qS = y - qS := by
      rw [Nat.mod_eq_sub_mod hyq, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    simp only [hyq, decide_true, true_and]
    split_ifs with hc
    · omega
    · omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [hyq]

/-- The map `(z_0, ..., z_h) ↦ (z_0, d_1, ..., d_h)` of `pqsb-lean` as an equivalence. -/
private noncomputable def diffsEquiv (h : ℕ) :
    (Fin (h + 1) → ZMod qS) ≃ ZMod qS × (Fin h → ZMod qS) :=
  @Equiv.ofBijective _ _ (@_root_.PQSB.diffs qS _ h)
    (@_root_.PQSB.diffs_bijective qS _ h _root_.PQSB.secpQ_ne_two)

/-- The residues `z_0, ..., z_h` with first residue `z0` and challenges `d`. -/
noncomputable def zRes {h : ℕ} (z0 : ZMod qS)
    (d : Fin h → ZMod qS) : Fin (h + 1) → ZMod qS :=
  (diffsEquiv h).symm (z0, d)

theorem zRes_spec {h : ℕ} (z0 : ZMod qS) (d : Fin h → ZMod qS) :
    zRes z0 d 0 = z0 ∧
      (fun ℓ : Fin h => 2 * (zRes z0 d ℓ.succ - zRes z0 d ℓ.castSucc)) = d :=
  Prod.ext_iff.mp ((diffsEquiv h).apply_symm_apply (z0, d))

theorem zRes_dAt {h : ℕ} (z : Fin (h + 1) → ZMod qS) :
    zRes (z 0) (fun ℓ : Fin h => 2 * (z ℓ.succ - z ℓ.castSucc)) = z :=
  (diffsEquiv h).symm_apply_apply z

/-- The challenges of a draw: the `u ℓ`-th element of the acceptance set of the scalar `sc ℓ`. -/
noncomputable def dOf {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (legA (D ℓ) - 1 + 1)) (sc : Fin h → ZMod qS) : Fin h → ZMod qS :=
  fun ℓ => nth (accExact (D ℓ) (sc ℓ)) (u ℓ)

/-- The digests that the simulator outputs: at the hash-type byte `1` the lifts (bits `b`) of the
    residues `zRes z0 (dOf D u sc)`, at the other bytes the digests `rest`. -/
noncomputable def wFrom {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (legA (D ℓ) - 1 + 1)) (z0 : ZMod qS) (b : Fin (h + 1) → Bool)
    (rest : Digests h) (sc : Fin h → ZMod qS) : Digests h :=
  fun j v => if v = 1 then ⟨liftN (zRes z0 (dOf D u sc) j) (b j), liftN_lt _ _⟩ else rest j v

theorem zOf_wFrom {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (legA (D ℓ) - 1 + 1)) (z0 : ZMod qS) (b : Fin (h + 1) → Bool)
    (rest : Digests h) (sc : Fin h → ZMod qS) :
    zOf (wFrom D u z0 b rest sc) = zRes z0 (dOf D u sc) := by
  funext j
  simp only [zOf, digAt, wFrom, ↓reduceIte]
  exact liftN_cast _ _

theorem chalAt_wFrom {h : ℕ} (D : Fin h → ℕ)
    (u : (ℓ : Fin h) → Fin (legA (D ℓ) - 1 + 1)) (z0 : ZMod qS) (b : Fin (h + 1) → Bool)
    (rest : Digests h) (sc : Fin h → ZMod qS) :
    chalAt (wFrom D u z0 b rest sc) = dOf D u sc := by
  funext ℓ
  have h1 : chalAt (wFrom D u z0 b rest sc) ℓ = (fun ℓ : Fin h =>
      2 * (zRes z0 (dOf D u sc) ℓ.succ - zRes z0 (dOf D u sc) ℓ.castSucc)) ℓ := by
    simp only [chalAt, zOf_wFrom]
  rw [h1, (zRes_spec z0 (dOf D u sc)).2]

end PoolSim
end Introspection.PQSB
