import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains: the chain values of the ideal game are
    distinct except with probability `Pr[two secrets coincide] + E'(E + E')/|X|`,
    where `E' = ∑ e, len e` is the number of links. Each link `ℓ e k` is uniform
    and independent of every other chain value.

    Proof. If two different positions carry the same chain value, either both
    are secrets, which are then not distinct, or one of them is a link `ℓ e j`.
    For fixed secrets, the chain value at any other position `(e', k)` does not
    read the cell `ℓ e j`. Redraw that cell as an independent uniform value `u`
    (`prEvent_cell_extract`, first the row `e`, then the column `j`): the
    coincidence becomes `u = c` for a `c` that does not depend on `u`, which has
    probability `1/|X|` (`prEvent_link_eq_le`). A union bound over the `E'` links
    and the `E + E'` positions gives the second term. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {X : Type} {E L : ℕ} (len : Fin E → ℕ)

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

/-- A uniform link equals a value that does not read it with probability at most `1/|X|`. -/
private theorem prEvent_link_eq_le [Fintype X] [SampleableType X] (e : Fin E) (j : Fin L)
    (v : (Fin E → Fin L → X) → X)
    (hv : ∀ ℓ r u, v (Function.update ℓ e (Function.update r j u)) = v (Function.update ℓ e r)) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → X)}[ℓ e j = v ℓ] ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have h0 : prEvent ($ᵗ (Fin E → Fin L → X) >>= fun ℓ => pure (ℓ e j = v ℓ)) =
      Pr{let ℓ ← $ᵗ (Fin E → Fin L → X)}[ℓ e j = v ℓ] := by
    simp only [prEvent_norm]
  rw [← h0, prEvent_cell_extract e (fun ℓ r => pure (r j = v ℓ)),
    prEvent_cell_extract j (fun r u => $ᵗ (Fin E → Fin L → X) >>= fun ℓ =>
      pure (u = v (Function.update ℓ e r)))]
  simp only [hv]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun r _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  simp only [bind_pure_comp]
  exact (SampleableType.prEvent_uniformSample_eq_singleton _).le

/-- A link `ℓ e j` equals the chain value at another position `(e', k)` with
    probability at most `1/|X|`: that chain value does not read the cell `ℓ e j`. -/
private theorem prEvent_chainVal_eq_le [Fintype X] [SampleableType X] (x : Fin E → X)
    (e : Fin E) (j : Fin L) (e' : Fin E) (k : ℕ) (hne : (e', k) ≠ (e, (j : ℕ) + 1)) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → X)}[chainVal x ℓ e (j + 1) = chainVal x ℓ e' k] ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hc : ∀ ℓ : Fin E → Fin L → X, chainVal x ℓ e (j + 1) = ℓ e j := fun ℓ => by
    simp [chainVal]
  simp only [hc]
  refine prEvent_link_eq_le e j (fun ℓ => chainVal x ℓ e' k) fun ℓ r u => ?_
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

/-- The pairs of the union bound: a link `(e, j + 1)` and a position `(e', k)` with `k ≤ len e'`. -/
private abbrev Pairs := (Σ e : Fin E, Fin (len e)) × (Σ e : Fin E, Fin (len e + 1))

/-- The pair `((e, j), (e', k))` coincides: the link `(e, j + 1)` and the position
    `(e', k)` differ and carry the same chain value. -/
private def Coincide (x : Fin E → X) (ℓ : Fin E → Fin L → X) (i : Pairs len) : Prop :=
  (i.2.1, (i.2.2 : ℕ)) ≠ (i.1.1, (i.1.2 : ℕ) + 1) ∧
    chainVal x ℓ i.1.1 (i.1.2 + 1) = chainVal x ℓ i.2.1 i.2.2

/-- If the chain values are not distinct, two secrets coincide or some pair coincides. -/
private theorem coincide_of_not_distinct (x : Fin E → X) (ℓ : Fin E → Fin L → X)
    (h : ¬ Distinct len x ℓ) : ¬ Function.Injective x ∨ ∃ i, Coincide len x ℓ i := by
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

/-- The chain values are pairwise distinct unless two secrets coincide, or some link equals
    another chain value, which has probability at most `1/|X|` for each of the `E'(E + E')`
    pairs of a link and a position. -/
theorem not_distinct_le [Fintype X] [DecidableEq X] [SampleableType X]
    (secrets : ProbComp (Fin E → X)) (hL : ∀ e, len e ≤ L) :
    Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → X)}[¬ Distinct len x ℓ] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, len e : ℕ) : ℝ≥0∞) * ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X := by
  let W : ProbComp ((Fin E → X) × (Fin E → Fin L → X)) :=
    secrets >>= fun x => (fun ℓ => (x, ℓ)) <$> ($ᵗ (Fin E → Fin L → X))
  have hP : ∀ i : Pairs len,
      Pr{let z ← W}[Coincide len z.1 z.2 i] ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
    rintro ⟨⟨e, j⟩, ⟨e', k⟩⟩
    simp only [W, prEvent_norm]
    refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
    by_cases hne : (e', (k : ℕ)) = (e, (j : ℕ) + 1)
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ℓ h => h.1 hne) zero_le
    · exact (prEvent_mono _ _ _ fun ℓ h => h.2).trans
        (prEvent_chainVal_eq_le x e ⟨j, lt_of_lt_of_le j.2 (hL e)⟩ e' k hne)
  have hB : Pr{let z ← W}[¬ Function.Injective z.1] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] := by
    simp only [W, prEvent_norm]
    have hr : (fun x : Fin E → X => ¬ Function.Injective x) <$> secrets =
        secrets >>= fun x => pure (¬ Function.Injective x) := (bind_pure_comp _ _).symm
    rw [hr]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
    by_cases hx : Function.Injective x
    · exact (prEvent_const_of_not _ (not_not.mpr hx)).le.trans zero_le
    · simp [hx]
  calc Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → X)}[¬ Distinct len x ℓ]
      = Pr{let z ← W}[¬ Distinct len z.1 z.2] := by simp only [W, prEvent_norm]
    _ ≤ Pr{let z ← W}[¬ Function.Injective z.1 ∨ ∃ i, Coincide len z.1 z.2 i] :=
        prEvent_mono _ _ _ fun z hz => coincide_of_not_distinct len z.1 z.2 hz
    _ ≤ Pr{let z ← W}[¬ Function.Injective z.1] + Pr{let z ← W}[∃ i, Coincide len z.1 z.2 i] :=
        prEvent_or_le _ _ _
    _ ≤ Pr{let x ← secrets}[¬ Function.Injective x] +
          (Fintype.card (Pairs len) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ :=
        add_le_add hB (prEvent_exists_le_card_mul _ _ hP)
    _ = _ := by
        have hcard : Fintype.card (Pairs len) = (∑ e, len e) * (E + ∑ e, len e) := by
          simp only [Pairs, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            add_comm]
        rw [hcard, div_eq_mul_inv, Nat.cast_mul]

end Introspection.Malleable.Chain
