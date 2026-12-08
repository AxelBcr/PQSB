import Introspection.Malleable.Chain.GuessLock

/-! Proposition 1 for hash chains, step 3: guessing the coordinate that holds the chain
    value (`coord0_le`, `coordS_le`, `sum_range_ite_le`). Used by `Guess.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Guess

/-! ## Guessing the coordinate -/

section prob
variable {B D Y : Type} {E t L : ℕ}

/-- At most `|P|` elements `a` have their image `φ a` in the list `P`, as `φ` is injective. -/
theorem length_cands {A : Type} [Fintype A] [DecidableEq D] {φ : A → D}
    (hφ : Function.Injective φ) (P : List D) :
    (Finset.univ.filter fun a => φ a ∈ P).toList.length ≤ P.length := by
  rw [Finset.length_toList]
  calc _ ≤ P.toFinset.card :=
        Finset.card_le_card_of_injOn φ (fun a ha => by simpa using (Finset.mem_filter.mp ha).2)
          hφ.injOn
    _ ≤ P.length := List.toFinset_card_le P

/-- A guess among at most `m` candidates, drawn after the candidates. -/
theorem late_guess [Fintype Y] [SampleableType Y] {β : Type} (R : ProbComp β) (f : β → List Y)
    (m : ℕ) (hf : ∀ r ∈ support R, (f r).length ≤ m) :
    prEvent ($ᵗ Y >>= fun w => (fun r => w ∈ f r) <$> R) ≤ (m : ℝ≥0∞) / Fintype.card Y := by
  have h1 : ($ᵗ Y >>= fun w => (fun r => w ∈ f r) <$> R) =
      ($ᵗ Y >>= fun w => R >>= fun r => pure (w ∈ f r)) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [h1, prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun r hr => ?_
  have h2 : prEvent ($ᵗ Y >>= fun w => pure (w ∈ f r)) ≤
      ((f r).length : ℝ≥0∞) / Fintype.card Y := by
    have h := SampleableType.prEvent_uniformSample_exists_eq_le (α := Y)
      (fun i : Fin (f r).length => (f r).get i)
    refine le_trans (le_of_eq (congrArg prEvent (bind_pure_comp (fun w => w ∈ f r) ($ᵗ Y))))
      (le_trans (prEvent_mono ($ᵗ Y) (fun w => w ∈ f r) (fun w => ∃ i, (f r).get i = w) ?_) h)
    intro w hw
    exact List.mem_iff_get.mp hw
  refine h2.trans ?_
  gcongr
  exact hf r hr

/-- Redrawing one link of a uniform table of links leaves it uniform. -/
theorem prEvent_resample_cell [SampleableType Y] (e : Fin E) (j : Fin L)
    (F : (Fin E → Fin L → Y) → ProbComp Prop) :
    prEvent ($ᵗ (Fin E → Fin L → Y) >>= F) =
      prEvent ($ᵗ Y >>= fun w => $ᵗ (Fin E → Fin L → Y) >>= fun ℓ =>
        F (Function.update ℓ e (Function.update (ℓ e) j w))) := by
  have hrow : ∀ F' : (Fin E → Fin L → Y) → ProbComp Prop,
      prEvent ($ᵗ (Fin E → Fin L → Y) >>= F') = prEvent ($ᵗ (Fin L → Y) >>= fun r =>
        $ᵗ (Fin E → Fin L → Y) >>= fun ℓ => F' (Function.update ℓ e r)) := by
    intro F'
    rw [prEvent_uniformSample_bind_congr
      (instSampleableTypeFinFunc : SampleableType (Fin E → Fin L → Y)) instSampleableTypePiFintype,
      CommitReveal.prEvent_resample e F']
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
    exact prEvent_uniformSample_bind_congr instSampleableTypePiFintype
      instSampleableTypeFinFunc _
  rw [hrow F]
  rw [prEvent_uniformSample_bind_congr (instSampleableTypeFinFunc : SampleableType (Fin L → Y))
    instSampleableTypePiFintype, CommitReveal.prEvent_resample j]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun w => ?_
  have h := (hrow (fun ℓ => F (Function.update ℓ e (Function.update (ℓ e) j w)))).symm
  simp only [Function.update_idem, Function.update_self] at h
  exact (prEvent_uniformSample_bind_congr instSampleableTypePiFintype
    instSampleableTypeFinFunc _).trans h

/-- A guess at the link `ℓ e j`, named among at most `m` points that do not depend on it, as
    the image `φ (ℓ e j)` for an injective `φ`: probability at most `m / |Y|`. -/
theorem coord_succ_le [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (tops : (Fin E → B) → (Fin E → Fin L → Y) → Fin E → B) (e : Fin E) (j : Fin L) (φ : Y → D)
    (hφ : Function.Injective φ)
    (S : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → List D) (m : ℕ)
    (htops : ∀ x ℓ w, tops x (Function.update ℓ e (Function.update (ℓ e) j w)) = tops x ℓ)
    (hS : ∀ x ℓ g a w, S x (Function.update ℓ e (Function.update (ℓ e) j w)) g a = S x ℓ g a)
    (hlen : ∀ x ℓ g a, a ∈ support (adv (tops x ℓ)) → (S x ℓ g a).length ≤ m) :
    Pr{let x ← secrets
       let ℓ ← $ᵗ (Fin E → Fin L → Y)
       let g ← $ᵗ (D → Y)
       let a ← adv (tops x ℓ)}[φ (ℓ e j) ∈ S x ℓ g a] ≤ (m : ℝ≥0∞) / Fintype.card Y := by
  refine CommitReveal.prEvent_bind_le secrets _ fun x _ => ?_
  rw [prEvent_resample_cell e j]
  simp only [Function.update_self, htops, hS]
  have h := late_guess (Y := Y) (do
      let ℓ ← $ᵗ (Fin E → Fin L → Y)
      let g ← $ᵗ (D → Y)
      let a ← adv (tops x ℓ)
      return (ℓ, g, a))
    (fun r => (Finset.univ.filter fun w => φ w ∈ S x r.1 r.2.1 r.2.2).toList) m (by
    intro r hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨ℓ, _, hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨g, _, hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact (length_cands hφ _).trans (hlen x ℓ g a ha))
  simp only [prEvent_norm, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and] at h ⊢
  exact h

/-- A guess at the secret `x e`, named among at most `m` points that do not depend on it, as
    the image `φ (x e)` for an injective `φ`: probability at most `m · ε`. -/
theorem coord_zero_le [Fintype B] [Fintype D] [DecidableEq D] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (tops : (Fin E → B) → (Fin E → Fin L → Y) → Fin E → B) (e : Fin E) (φ : B → D)
    (hφ : Function.Injective φ)
    (S : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → List D) (m : ℕ)
    (htops : ∀ x ℓ w, tops (Function.update x e w) ℓ = tops x ℓ)
    (hS : ∀ x ℓ g a w, S (Function.update x e w) ℓ g a = S x ℓ g a)
    (hlen : ∀ x ℓ g a, a ∈ support (adv (tops x ℓ)) → (S x ℓ g a).length ≤ m) :
    Pr{let x ← secrets
       let ℓ ← $ᵗ (Fin E → Fin L → Y)
       let g ← $ᵗ (D → Y)
       let a ← adv (tops x ℓ)}[φ (x e) ∈ S x ℓ g a] ≤ (m : ℝ≥0∞) * ε := by
  let G : (Fin E → B) → ProbComp (List B) := fun x => do
    let ℓ ← $ᵗ (Fin E → Fin L → Y)
    let g ← $ᵗ (D → Y)
    let a ← adv (tops x ℓ)
    return (Finset.univ.filter fun b => φ b ∈ S x ℓ g a).toList
  have hinv : ∀ e', e' = e ∨ e' ∈ (∅ : Finset (Fin E)) →
      ∀ f w, G (Function.update f e' w) = G f := by
    intro e' he' f w
    have he'' : e' = e := by simpa using he'
    subst he''
    simp only [G, htops, hS]
  have hlen' : ∀ f, ∀ Ls ∈ support (G f), Ls.length ≤ m := by
    intro f Ls hLs
    simp only [G] at hLs
    rw [mem_support_bind_iff] at hLs
    obtain ⟨ℓ, _, hLs⟩ := hLs
    rw [mem_support_bind_iff] at hLs
    obtain ⟨g, _, hLs⟩ := hLs
    rw [mem_support_bind_iff] at hLs
    obtain ⟨a, ha, hLs⟩ := hLs
    simp only [support_pure, Set.mem_singleton_iff] at hLs
    rw [hLs]
    exact (length_cands hφ _).trans (hlen f ℓ g a ha)
  have h := CommitReveal.guess_class_le secrets ε hε e ∅ (Finset.notMem_empty e) G m hinv hlen'
  simp only [Finset.card_empty, zero_add, pow_one] at h
  refine le_trans (le_of_eq ?_) h
  simp only [G, prEvent_norm, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ]

theorem sum_range_ite_le (n : ℕ) (a b : ℝ≥0∞) :
    ∑ d ∈ Finset.range n, (if d = 0 then a else b) ≤ a + ((n - 1 : ℕ) : ℝ≥0∞) * b := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, ite_true, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.add_sub_cancel]
    rw [add_comm]

section game
variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)

omit [Fintype B] [Fintype Y] [DecidableEq B] in
/-- With distinct chain values the adversary is handed the chain values as commitments. -/
theorem ideal_le_tops (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hL : ∀ e, len e ≤ L) (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (P : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      P w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      Pr{let x ← secrets
         let ℓ ← $ᵗ (Fin E → Fin L → Y)
         let g ← $ᵗ (D → Y)
         let a ← adv (fun e => chainVal dec x ℓ e (len e))}[P x ℓ g a] := by
  simp only [idealGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun g _ => ?_
  by_cases hD : Distinct len dec x ℓ
  · have hp : pkOf len enc dec (table len enc dec x ℓ g) x =
        fun e => chainVal dec x ℓ e (len e) :=
      pkOf_table len dec henc (Distinct.low len dec hD) hL g
    rw [hp]
    exact prEvent_mono _ _ _ fun a ha => ha.2
  · exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

omit [Fintype Y] [DecidableEq B] in
/-- The simulator for `(e, 0)` lists the point of the secret `x e` with probability at most
    `(Q+1)·ε`. -/
theorem coord0_le (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hL : ∀ e, len e ≤ L) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e : Fin E) (he : 0 < len e) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      enc e 0 (chainVal dec w.1 w.2.1 e 0) ∈ simProbes len enc dec allowed
        (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e 0 w.2.2.2 Requests.empty] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε := by
  refine (ideal_le_tops len enc dec secrets henc hL adv (fun x ℓ g a =>
    enc e 0 (chainVal dec x ℓ e 0) ∈
      simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e 0 a Requests.empty)).trans ?_
  refine coord_zero_le secrets ε hε adv (fun x ℓ e' => chainVal dec x ℓ e' (len e')) e (enc e 0)
    (fun b b' h => henc e 0 b e 0 b' h)
    (fun x ℓ g a => simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e 0 a Requests.empty)
    (Q + 1) ?_ ?_ ?_
  · intro x ℓ w
    funext e'
    exact chainVal_update_x dec (hL e') fun h => by
      obtain ⟨rfl, h0⟩ := h
      omega
  · intro x ℓ g a w
    exact simProbes_congr len enc dec allowed g e 0 he
      (fun e' k hk hne => chainVal_update_x dec (hk.trans (hL e')) hne) (fun _ _ _ => rfl) a _
  · intro x ℓ g a ha
    exact simProbes_length len enc dec allowed _ _ g e 0 a _ Q (hQ _ a ha)

omit [Fintype B] [DecidableEq B] in
/-- The simulator for `(e, j + 1)` lists the point of the chain value `dec e j (ℓ e j)` with
    probability at most `(Q+1)/|Y|`. -/
theorem coordS_le (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hL : ∀ e, len e ≤ L) (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e : Fin E) {j : ℕ} (hj : j + 1 < len e) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      enc e (j + 1) (chainVal dec w.1 w.2.1 e (j + 1)) ∈ simProbes len enc dec allowed
        (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e (j + 1) w.2.2.2 Requests.empty] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  have hjL : j < L := by have := hL e; omega
  refine (ideal_le_tops len enc dec secrets henc hL adv (fun x ℓ g a =>
    enc e (j + 1) (chainVal dec x ℓ e (j + 1)) ∈
      simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e (j + 1) a Requests.empty)).trans ?_
  have h := coord_succ_le secrets adv (fun x ℓ e' => chainVal dec x ℓ e' (len e')) e ⟨j, hjL⟩
    (fun w => enc e (j + 1) (dec e j w))
    (fun w w' hw => hinj e j hj (henc _ _ _ _ _ _ hw))
    (fun x ℓ g a => simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e (j + 1) a
      Requests.empty) (Q + 1) ?_ ?_ ?_
  · simpa only [chainVal_succ dec _ _ e hjL] using h
  · intro x ℓ w
    funext e'
    exact chainVal_update_ℓ dec (hL e') fun h => by
      obtain ⟨rfl, h0⟩ := h
      have h0' : len e' = j + 1 := h0
      omega
  · intro x ℓ g a w
    refine simProbes_congr len enc dec allowed g e (j + 1) hj ?_ ?_ a _
    · exact fun e' k hk hne => chainVal_update_ℓ dec (hk.trans (hL e')) hne
    · exact fun e' k hne => update_ℓ_apply fun h => hne ⟨h.1, by rw [h.2]⟩
  · intro x ℓ g a ha
    exact simProbes_length len enc dec allowed _ _ g e (j + 1) a _ Q (hQ _ a ha)

end game

end prob

end Guess
end Introspection.Malleable.Chain
