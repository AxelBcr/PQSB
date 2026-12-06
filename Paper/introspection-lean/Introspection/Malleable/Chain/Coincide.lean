import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains: coinciding chain values.

    The chain values of the ideal game are distinct except with probability
    `Pr[two secrets coincide]` plus a union bound over the pairs of a link and a position.
    The link `(e, j + 1)` carries the value `dec e j (ℓ e j)` of a uniform cell `ℓ e j`, and
    that cell is read by no other position.

    Proof. If two different positions carry the same chain value, either both are secrets,
    which are then not distinct, or one of them is a link `(e, j + 1)`. For fixed secrets, the
    chain value at the other position `(e', k)` does not read the cell `ℓ e j`. Redraw that
    cell as an independent uniform value `u` (`prEvent_cell_extract`, first the row `e`, then
    the column `j`): the coincidence becomes `dec e j u = c` for a `c` that does not depend on
    `u`, which has probability at most `w / |Y|` when the fibres of `dec e j` have at most `w`
    elements (`prEvent_link_eq_le`). An inner link is injective (`w = 1`), the last link of a
    chain has fibres of size at most `F`. `union_bound` sums these bounds over the pairs; the
    links of entry `e` weigh `len e - 1 + F * min (len e) 1` in total and there are
    `E + E'` positions, `E'` positions below the commitments for `DistinctLow`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

namespace Coincide

/-- Reading cell `t` of a uniform table is the same as drawing the cell value `u`
    separately: the continuation sees `u` and the table with `u` written into cell `t`. -/
private theorem prEvent_cell_extract {D R : Type} [Finite D] [DecidableEq D] [SampleableType R]
    [SampleableType (D → R)] (t : D) (f : (D → R) → R → ProbComp Prop) :
    prEvent ($ᵗ (D → R) >>= fun g => f g (g t)) =
      prEvent ($ᵗ R >>= fun u => $ᵗ (D → R) >>= fun g => f (Function.update g t u) u) := by
  let : MeasurableSpace R := ⊤
  rw [prEvent_def, prEvent_def]
  exact congrArg (fun μ : MeasureTheory.Measure Prop => μ {True})
    (evalDist_bind_cell_extract ($ᵗ R) ($ᵗ (D → R)) SampleableType.evalDist_uniformSample
      SampleableType.evalDist_uniformSample t f)

/-- A uniform value read through a map with fibres of size at most `w` hits a fixed value with
    probability at most `w / |Y|`. -/
private theorem prEvent_fibre_le [Fintype Y] [SampleableType Y] [DecidableEq B] (a : Y → B)
    (c : B) (w : ℕ) (ha : (Finset.univ.filter fun y => a y = c).card ≤ w) :
    Pr{let u ← $ᵗ Y}[a u = c] ≤ (w : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  refine (prEvent_mono _ _ (fun u => ∃ y ∈ Finset.univ.filter fun y => a y = c, u = y)
    fun u hu => ⟨u, by simpa using hu, rfl⟩).trans ?_
  refine (prEvent_exists_finset_le_card_mul _ ($ᵗ Y) (fun y u => u = y)
    (ε := (Fintype.card Y : ℝ≥0∞)⁻¹) fun y _ =>
      (SampleableType.prEvent_uniformSample_eq_singleton y).le).trans ?_
  exact mul_le_mul' (by exact_mod_cast ha) le_rfl

/-- A uniform link, read through `dec e j`, equals a value that does not read it with
    probability at most `w / |Y|`. -/
private theorem prEvent_link_eq_le [Fintype Y] [SampleableType Y] [DecidableEq B] (e : Fin E)
    (j : Fin L) (w : ℕ) (hw : ∀ c, (Finset.univ.filter fun y => dec e j y = c).card ≤ w)
    (v : (Fin E → Fin L → Y) → B)
    (hv : ∀ ℓ r u, v (Function.update ℓ e (Function.update r j u)) = v (Function.update ℓ e r)) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → Y)}[dec e j (ℓ e j) = v ℓ] ≤
      (w : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have h0 : prEvent ($ᵗ (Fin E → Fin L → Y) >>= fun ℓ => pure (dec e j (ℓ e j) = v ℓ)) =
      Pr{let ℓ ← $ᵗ (Fin E → Fin L → Y)}[dec e j (ℓ e j) = v ℓ] := by
    simp only [prEvent_norm]
  rw [← h0, prEvent_cell_extract e (fun ℓ r => pure (dec e j (r j) = v ℓ)),
    prEvent_cell_extract j (fun r u => $ᵗ (Fin E → Fin L → Y) >>= fun ℓ =>
      pure (dec e j u = v (Function.update ℓ e r)))]
  simp only [hv]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun r _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  simp only [bind_pure_comp]
  exact prEvent_fibre_le (dec e j) _ w (hw _)

/-- The link `(e, j + 1)` equals the chain value at another position `(e', k)` with
    probability at most `w / |Y|`: that chain value does not read the cell `ℓ e j`. -/
private theorem prEvent_chainVal_eq_le [Fintype Y] [SampleableType Y] [DecidableEq B]
    (x : Fin E → B) (e : Fin E) (j : Fin L) (e' : Fin E) (k : ℕ) (w : ℕ)
    (hw : ∀ c, (Finset.univ.filter fun y => dec e j y = c).card ≤ w)
    (hne : (e', k) ≠ (e, (j : ℕ) + 1)) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → Y)}[chainVal dec x ℓ e (j + 1) = chainVal dec x ℓ e' k] ≤
      (w : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have hc : ∀ ℓ : Fin E → Fin L → Y, chainVal dec x ℓ e (j + 1) = dec e j (ℓ e j) := fun ℓ => by
    simp [chainVal]
  simp only [hc]
  refine prEvent_link_eq_le dec e j w hw (fun ℓ => chainVal dec x ℓ e' k) fun ℓ r u => ?_
  cases k with
  | zero => rfl
  | succ k =>
    simp only [chainVal]
    split_ifs with h
    · by_cases he : e' = e
      · subst he
        have hk : (⟨k, h⟩ : Fin L) ≠ j := fun hk => hne (by subst hk; rfl)
        simp [Function.update_of_ne hk]
      · simp [Function.update_of_ne he]
    · rfl

/-- The union bound over a family `ι` of pairs of a link `lk i` and a position `ps i`: if the
    event `Bad` forces two equal secrets or a pair whose link equals the chain value of its
    position, and the fibres of the link `lk i` have at most `w i` elements, then `Bad` has
    probability at most `Pr[two secrets coincide] + ∑ i, w i / |Y|`. -/
private theorem union_bound [Fintype Y] [SampleableType Y] [DecidableEq B]
    (secrets : ProbComp (Fin E → B)) {ι : Type} [Fintype ι] (lk : ι → Fin E × Fin L)
    (ps : ι → Fin E × ℕ) (w : ι → ℕ)
    (hw : ∀ i c, (Finset.univ.filter fun y => dec (lk i).1 (lk i).2 y = c).card ≤ w i)
    (Bad : (Fin E → B) → (Fin E → Fin L → Y) → Prop)
    (hbad : ∀ x ℓ, Bad x ℓ → ¬ Function.Injective x ∨ ∃ i,
      ps i ≠ ((lk i).1, ((lk i).2 : ℕ) + 1) ∧
        chainVal dec x ℓ (lk i).1 (((lk i).2 : ℕ) + 1) = chainVal dec x ℓ (ps i).1 (ps i).2) :
    Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[Bad x ℓ] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] +
        ∑ i, (w i : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  let W : ProbComp ((Fin E → B) × (Fin E → Fin L → Y)) :=
    secrets >>= fun x => (fun ℓ => (x, ℓ)) <$> ($ᵗ (Fin E → Fin L → Y))
  let C : ι → (Fin E → B) × (Fin E → Fin L → Y) → Prop := fun i z =>
    ps i ≠ ((lk i).1, ((lk i).2 : ℕ) + 1) ∧
      chainVal dec z.1 z.2 (lk i).1 (((lk i).2 : ℕ) + 1) = chainVal dec z.1 z.2 (ps i).1 (ps i).2
  have hP : ∀ i, Pr{let z ← W}[C i z] ≤ (w i : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    intro i
    simp only [W, prEvent_norm]
    refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
    by_cases hne : ps i = ((lk i).1, ((lk i).2 : ℕ) + 1)
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ℓ h => h.1 hne) zero_le
    · exact (prEvent_mono _ _ _ fun ℓ h => h.2).trans
        (prEvent_chainVal_eq_le dec x (lk i).1 (lk i).2 (ps i).1 (ps i).2 (w i) (hw i) hne)
  have hB : Pr{let z ← W}[¬ Function.Injective z.1] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] := by
    simp only [W, prEvent_norm]
    have hr : (fun x : Fin E → B => ¬ Function.Injective x) <$> secrets =
        secrets >>= fun x => pure (¬ Function.Injective x) := (bind_pure_comp _ _).symm
    rw [hr]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
    by_cases hx : Function.Injective x
    · exact (prEvent_const_of_not _ (not_not.mpr hx)).le.trans zero_le
    · simp [hx]
  calc Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[Bad x ℓ]
      = Pr{let z ← W}[Bad z.1 z.2] := by simp only [W, prEvent_norm]
    _ ≤ Pr{let z ← W}[¬ Function.Injective z.1 ∨ ∃ i, C i z] :=
        prEvent_mono _ _ _ fun z hz => hbad z.1 z.2 hz
    _ ≤ Pr{let z ← W}[¬ Function.Injective z.1] + Pr{let z ← W}[∃ i, C i z] :=
        prEvent_or_le _ _ _
    _ ≤ _ := add_le_add hB ((prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => hP i))

/-- The weights of the links of one chain of length `n`: `n - 1` inner links of weight `1` and
    the last link of weight `F`. -/
private theorem sum_weight (F n : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) + 1 < n then 1 else F) = n - 1 + F * min n 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    simp

end Coincide

open Coincide in
/-- The chain values are pairwise distinct unless two secrets coincide, or some link value
    equals another chain value. A link read through an injective map hits a given
    value with probability at most `1/|Y|`, the last link of a chain with probability at
    most `F/|Y|`; there are `E + E'` positions. -/
theorem not_distinct_le [Fintype Y] [SampleableType Y] [DecidableEq B]
    (secrets : ProbComp (Fin E → B)) (hL : ∀ e, len e ≤ L) (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F) :
    Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[¬ Distinct len dec x ℓ] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) *
          ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  let w : (Σ e : Fin E, Fin (len e)) × (Σ e : Fin E, Fin (len e + 1)) → ℕ :=
    fun i => if (i.1.2 : ℕ) + 1 < len i.1.1 then 1 else F
  refine (union_bound dec secrets
    (fun i => (i.1.1, ⟨i.1.2, lt_of_lt_of_le i.1.2.2 (hL _)⟩)) (fun i => (i.2.1, i.2.2)) w
    ?_ _ ?_).trans (le_of_eq ?_)
  · rintro ⟨⟨e, j⟩, _⟩ c
    simp only [w]
    split_ifs with h
    · exact Finset.card_le_one.mpr fun a ha b hb =>
        hinj e j h (by simp only [Finset.mem_filter] at ha hb; rw [ha.2, hb.2])
    · exact hfib e j c j.2
  · intro x ℓ h
    simp only [Distinct, not_forall] at h
    obtain ⟨e, k, e', k', hk, hk', hv, hne⟩ := h
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rcases Nat.eq_zero_or_pos k' with rfl | hk0'
      · exact Or.inl fun hinj => hne ⟨hinj hv, rfl⟩
      · refine Or.inr ⟨(⟨e', ⟨k' - 1, by omega⟩⟩, ⟨e, ⟨0, by omega⟩⟩), ?_, ?_⟩
        · intro heq
          have := congrArg Prod.snd heq
          simp only at this
          omega
        · simp only
          rw [Nat.sub_add_cancel hk0']
          exact hv.symm
    · refine Or.inr ⟨(⟨e, ⟨k - 1, by omega⟩⟩, ⟨e', ⟨k', by omega⟩⟩), ?_, ?_⟩
      · intro heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only at h1 h2
        exact hne ⟨h1.symm, by omega⟩
      · simp only
        rw [Nat.sub_add_cancel hk0]
        exact hv
  · have hcard : Fintype.card (Σ e : Fin E, Fin (len e + 1)) = E + ∑ e, len e := by
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one, add_comm]
    have hw : ∑ i, w i = (∑ e, (len e - 1 + F * min (len e) 1)) * (E + ∑ e, len e) := by
      have h1 : ∀ a : Σ e : Fin E, Fin (len e), ∑ y : (Σ e : Fin E, Fin (len e + 1)), w (a, y) =
          (E + ∑ e, len e) * if (a.2 : ℕ) + 1 < len a.1 then 1 else F := fun a =>
        (Finset.sum_const_nat (m := if (a.2 : ℕ) + 1 < len a.1 then 1 else F)
          fun y _ => rfl).trans (by rw [Finset.card_univ, hcard])
      rw [Fintype.sum_prod_type]
      simp only [h1]
      rw [← Finset.mul_sum, mul_comm, Fintype.sum_sigma]
      exact congrArg (· * _) (Finset.sum_congr rfl fun e _ => sum_weight F (len e))
    rw [← Finset.sum_mul, ← Nat.cast_sum, hw, div_eq_mul_inv, Nat.cast_mul]

open Coincide in
/-- The chain values below the commitments are pairwise distinct unless two secrets
    coincide, or one of the `E''` inner links equals another of the `E'` values below
    the commitments. -/
theorem not_distinctLow_le [Fintype Y] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (hL : ∀ e, len e ≤ L)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k)) :
    Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[¬ DistinctLow len dec x ℓ] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  classical
  refine (union_bound dec secrets
    (ι := (Σ e : Fin E, Fin (len e - 1)) × (Σ e : Fin E, Fin (len e)))
    (fun i => (i.1.1, ⟨i.1.2, by have := i.1.2.2; have := hL i.1.1; omega⟩))
    (fun i => (i.2.1, i.2.2)) (fun _ => 1) ?_ _ ?_).trans (le_of_eq ?_)
  · rintro ⟨⟨e, j⟩, _⟩ c
    exact Finset.card_le_one.mpr fun a ha b hb =>
      hinj e j (by have := j.2; omega)
        (by simp only [Finset.mem_filter] at ha hb; rw [ha.2, hb.2])
  · intro x ℓ h
    simp only [DistinctLow, not_forall] at h
    obtain ⟨e, k, e', k', hk, hk', hv, hne⟩ := h
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rcases Nat.eq_zero_or_pos k' with rfl | hk0'
      · exact Or.inl fun hinj => hne ⟨hinj hv, rfl⟩
      · refine Or.inr ⟨(⟨e', ⟨k' - 1, by omega⟩⟩, ⟨e, ⟨0, by omega⟩⟩), ?_, ?_⟩
        · intro heq
          have := congrArg Prod.snd heq
          simp only at this
          omega
        · simp only
          rw [Nat.sub_add_cancel hk0']
          exact hv.symm
    · refine Or.inr ⟨(⟨e, ⟨k - 1, by omega⟩⟩, ⟨e', ⟨k', by omega⟩⟩), ?_, ?_⟩
      · intro heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only at h1 h2
        exact hne ⟨h1.symm, by omega⟩
      · simp only
        rw [Nat.sub_add_cancel hk0]
        exact hv
  · simp only [Nat.cast_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, div_eq_mul_inv, Nat.cast_mul]

end Introspection.Malleable.Chain
