import Introspection.Compose.GammaBasic

/-! Counting tables of independent uniform values (slice GC). Scheme-free.

    A table is a function `f : ι → β` on finite types, uniform over all `|β|^|ι|` tables.

    * `card_hit`: the tables with a value of `V` at some coordinate of `J` number
      `|β|^(|ι| - |J|) (|β|^|J| - (|β| - |V|)^|J|)`.
    * `card_hit_piv_ge`: the same when the accepted set `V (f p)` depends on the value at a
      pivot `p ∉ J` and has at least `a` elements: at least
      `|β|^(|ι| - |J|) (|β|^|J| - (|β| - a)^|J|)`.
    * `card_and_local_ge`: **the independence used for `Γ`**. Let `P` and `hist` not read the
      coordinates of a block `B`, and let every `Q x` read only `B`. If, for every table with
      `P`, the event `Q (hist f)` has probability at least `θ`, then `P ∧ Q (hist f)` has
      probability at least `θ Pr[P]`. (The block is uniform and independent of the rest, and
      the count of `Q x` is the same on every class of tables that agree off `B`.)
    * `card_res_ge`, `card_res_le`: a set `R` of residues modulo `q` has between `|R|` and
      `|R| + (M - q)` preimages below `M ≥ q`.
    * `prob_legTab`: a uniform `LegacyDigests K` is a uniform table on `LegIdx K`.

    Proof plan. `card_hit`: the complement is `Fintype.piFinset` of `Vᶜ` on `J` and `univ`
    off `J` (`Fintype.card_piFinset`, `Finset.prod_ite`), as `pqsb-lean`'s `card_exists_mem`.
    `card_hit_piv_ge`: count the tables with no hit by the value `b` at `p`
    (`Finset.card_eq_sum_card_fiberwise`); the fiber lies in a `piFinset` with `{b}` at `p`,
    `(V b)ᶜ` on `J` and `univ` elsewhere; bound `|V b| ≥ a` (`Nat.sub_le_sub_left`,
    `Nat.pow_le_pow_left`); `p ∉ J` gives `|J| + 1 ≤ |ι|`.
    `card_and_local_ge`: `ov f g` takes `g` on `B` and `f` off `B`, and
    `(f, g) ↦ (ov f g, ov g f)` is an involution of the pairs of tables (`Finset.card_equiv`).
    By `hP`, `hhist`, `hQ`, the pair satisfies `P f ∧ Q (hist f) g` iff `ov f g` satisfies
    `P ∧ Q (hist ·)`, so `∑_{f ∈ P} |{g | Q (hist f) g}| = |{P ∧ Q (hist ·)}| · |ι → β|`;
    sum `hθ` over `P` and cancel `|ι → β|`. `card_res_ge`: `r ↦ r.val` on the residues
    `r.val < q ≤ M` is an injection into the set. `card_res_le`: split at `q` (`v < q`: at most
    one per residue; `v ≥ q`: at most `M - q`). `prob_legTab`:
    `SampleableType.prEvent_uniformSample`, `Fintype.card_congr (legTab K)` and
    `Finset.card_equiv`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec
open scoped ENNReal

section tables
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

theorem card_hit (J : Finset ι) (V : Finset β) :
    (Finset.univ.filter fun f : ι → β => ∃ c ∈ J, f c ∈ V).card =
      Fintype.card β ^ (Fintype.card ι - J.card) *
        (Fintype.card β ^ J.card - (Fintype.card β - V.card) ^ J.card) := by
  have hset : (Finset.univ.filter fun f : ι → β => ∃ c ∈ J, f c ∈ V) =
      Finset.univ \ Fintype.piFinset (fun c => if c ∈ J then Vᶜ else Finset.univ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Fintype.mem_piFinset, not_forall]
    constructor
    · rintro ⟨c, hc, hv⟩
      exact ⟨c, by simp [hc, hv]⟩
    · rintro ⟨c, hc⟩
      by_cases hcJ : c ∈ J
      · exact ⟨c, hcJ, by simpa [hcJ] using hc⟩
      · simp [hcJ] at hc
  have hcard : ∀ c : ι, (if c ∈ J then Vᶜ else (Finset.univ : Finset β)).card =
      if c ∈ J then Fintype.card β - V.card else Fintype.card β := by
    intro c
    split_ifs <;> simp [Finset.card_compl]
  have hJ1 : (Finset.univ.filter fun c : ι => c ∈ J) = J := by ext; simp
  have hJ2 : (Finset.univ.filter fun c : ι => c ∉ J).card = Fintype.card ι - J.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun c => c ∈ J)
    rw [hJ1, Finset.card_univ] at h
    omega
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_piFinset, Fintype.card_fun]
  simp only [hcard]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hJ1, hJ2, Nat.mul_sub, ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_univ J),
    Nat.mul_comm (Fintype.card β ^ (Fintype.card ι - J.card))]

theorem card_hit_piv_ge (J : Finset ι) (p : ι) (hp : p ∉ J) (V : β → Finset β) (a : ℕ)
    (ha : ∀ b, a ≤ (V b).card) :
    Fintype.card β ^ (Fintype.card ι - J.card) *
        (Fintype.card β ^ J.card - (Fintype.card β - a) ^ J.card) ≤
      (Finset.univ.filter fun f : ι → β => ∃ c ∈ J, f c ∈ V (f p)).card := by
  have hJ : J.card + 1 ≤ Fintype.card ι := by
    have h := Finset.card_le_univ (insert p J)
    rwa [Finset.card_insert_of_notMem hp] at h
  -- the product of `1` at `p`, `x` on `J` and `y` elsewhere
  have hprod : ∀ x y : ℕ, ∏ c : ι, (if c = p then 1 else if c ∈ J then x else y) =
      x ^ J.card * y ^ (Fintype.card ι - J.card - 1) := by
    intro x y
    have h1 : ((Finset.univ : Finset ι).erase p).filter (fun c => c ∈ J) = J := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun e => hp (e ▸ h), h⟩⟩
    have h2 : (((Finset.univ : Finset ι).erase p).filter fun c => c ∉ J).card =
        Fintype.card ι - J.card - 1 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι).erase p)
        (fun c => c ∈ J)
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at h
      omega
    have hF : ∏ c ∈ (Finset.univ : Finset ι).erase p,
          (if c = p then 1 else if c ∈ J then x else y) =
        ∏ c ∈ (Finset.univ : Finset ι).erase p, (if c ∈ J then x else y) :=
      Finset.prod_congr rfl fun c hc => ite_eq_right (Finset.ne_of_mem_erase hc)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), hF, ite_eq_left rfl, one_mul,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h2]
  -- the tables without a hit and with the value `b` at `p`
  have hfib : ∀ b : β, ((Finset.univ.filter fun f : ι → β => ¬ ∃ c ∈ J, f c ∈ V (f p)).filter
      fun f => f p = b).card ≤
      (Fintype.card β - a) ^ J.card * Fintype.card β ^ (Fintype.card ι - J.card - 1) := by
    intro b
    refine le_trans (Finset.card_le_card (t := Fintype.piFinset
      (fun c => if c = p then {b} else if c ∈ J then (V b)ᶜ else Finset.univ)) ?_) ?_
    · intro f hf
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
      intro c
      obtain ⟨hm, hb⟩ := hf
      by_cases hcp : c = p
      · simp [hcp, hb]
      · by_cases hcJ : c ∈ J
        · simp only [hcp, hcJ, ite_true, ite_false, Finset.mem_compl]
          exact fun h => hm ⟨c, hcJ, hb ▸ h⟩
        · simp [hcp, hcJ]
    · rw [Fintype.card_piFinset]
      have hc : ∀ c : ι, (if c = p then ({b} : Finset β) else if c ∈ J then (V b)ᶜ
          else Finset.univ).card = if c = p then 1 else if c ∈ J then
            Fintype.card β - (V b).card else Fintype.card β := by
        intro c
        split_ifs <;> simp [Finset.card_compl]
      simp only [hc]
      rw [hprod]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le_sub_left (ha b) _) _) le_rfl
  have hM : (Finset.univ.filter fun f : ι → β => ¬ ∃ c ∈ J, f c ∈ V (f p)).card ≤
      Fintype.card β ^ (Fintype.card ι - J.card) * (Fintype.card β - a) ^ J.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f : ι → β => f p) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine le_trans (Finset.sum_le_sum fun b _ => hfib b) ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h1 : 1 ≤ Fintype.card ι - J.card := by omega
    have hexp : Fintype.card β ^ (Fintype.card ι - J.card) =
        Fintype.card β * Fintype.card β ^ (Fintype.card ι - J.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h1]
    rw [hexp]
    exact le_of_eq (by ring)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι → β)))
    (fun f => ∃ c ∈ J, f c ∈ V (f p))
  rw [Finset.card_univ, Fintype.card_fun] at hsplit
  rw [Nat.mul_sub, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ J)]
  omega

omit [DecidableEq β] in
theorem card_and_local_ge {Hs : Type} (B : Finset ι) (P : (ι → β) → Prop) [DecidablePred P]
    (hist : (ι → β) → Hs) (Q : Hs → (ι → β) → Prop) [∀ x, DecidablePred (Q x)] (θ : ℝ≥0∞)
    (hP : ∀ f g, (∀ c ∉ B, f c = g c) → (P f ↔ P g))
    (hhist : ∀ f g, (∀ c ∉ B, f c = g c) → hist f = hist g)
    (hQ : ∀ x f g, (∀ c ∈ B, f c = g c) → (Q x f ↔ Q x g))
    (hθ : ∀ f, P f →
      θ * (Fintype.card (ι → β) : ℝ≥0∞) ≤ ((Finset.univ.filter (Q (hist f))).card : ℝ≥0∞)) :
    θ * ((Finset.univ.filter P).card : ℝ≥0∞) ≤
      ((Finset.univ.filter fun f => P f ∧ Q (hist f) f).card : ℝ≥0∞) := by
  -- `ov f g`: the table `g` on `B` and `f` off `B`
  obtain ⟨ov, hov1, hov2⟩ : ∃ ov : (ι → β) → (ι → β) → ι → β,
      (∀ f g c, c ∈ B → ov f g c = g c) ∧ (∀ f g c, c ∉ B → ov f g c = f c) :=
    ⟨fun f g c => if c ∈ B then g c else f c, fun f g c hc => ite_eq_left hc,
      fun f g c hc => ite_eq_right hc⟩
  have hov : ∀ f g, ov (ov f g) (ov g f) = f := by
    intro f g
    funext c
    by_cases hc : c ∈ B
    · rw [hov1 _ _ c hc, hov1 _ _ c hc]
    · rw [hov2 _ _ c hc, hov2 _ _ c hc]
  let sw : (ι → β) × (ι → β) ≃ (ι → β) × (ι → β) :=
    ⟨fun x => (ov x.1 x.2, ov x.2 x.1), fun x => (ov x.1 x.2, ov x.2 x.1),
      fun x => Prod.ext (hov _ _) (hov _ _), fun x => Prod.ext (hov _ _) (hov _ _)⟩
  -- the pairs `(f, g)` with `P f ∧ Q (hist f) g`, counted two ways
  have e1 : ((Finset.univ : Finset ((ι → β) × (ι → β))).filter
      fun x => P x.1 ∧ Q (hist x.1) x.2).card =
        ∑ f ∈ Finset.univ.filter P, (Finset.univ.filter (Q (hist f))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : P f
    · simp [hf]
    · simp [hf]
  have e2 : ((Finset.univ : Finset ((ι → β) × (ι → β))).filter
      fun x => P x.1 ∧ Q (hist x.1) x.2).card =
        ((Finset.univ.filter fun f => P f ∧ Q (hist f) f) ×ˢ
          (Finset.univ : Finset (ι → β))).card := by
    refine Finset.card_equiv sw fun x => ?_
    have hf : ∀ c ∉ B, x.1 c = ov x.1 x.2 c := fun c hc => (hov2 _ _ c hc).symm
    have hg : ∀ c ∈ B, x.2 c = ov x.1 x.2 c := fun c hc => (hov1 _ _ c hc).symm
    show _ ↔ (ov x.1 x.2, ov x.2 x.1) ∈ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    rw [← hhist _ _ hf]
    exact and_congr (hP _ _ hf) (hQ _ _ _ hg)
  have key : ∑ f ∈ Finset.univ.filter P, (Finset.univ.filter (Q (hist f))).card =
      (Finset.univ.filter fun f => P f ∧ Q (hist f) f).card * Fintype.card (ι → β) := by
    rw [← e1, e2, Finset.card_product, Finset.card_univ]
  by_cases hA : Fintype.card (ι → β) = 0
  · have hE : IsEmpty (ι → β) := Fintype.card_eq_zero_iff.mp hA
    simp
  · have hA0 : (Fintype.card (ι → β) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA
    have hAt : (Fintype.card (ι → β) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (ENNReal.mul_le_mul_iff_left hA0 hAt).mp ?_
    calc θ * ((Finset.univ.filter P).card : ℝ≥0∞) * (Fintype.card (ι → β) : ℝ≥0∞)
        = ∑ f ∈ Finset.univ.filter P, θ * (Fintype.card (ι → β) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ f ∈ Finset.univ.filter P, ((Finset.univ.filter (Q (hist f))).card : ℝ≥0∞) :=
          Finset.sum_le_sum fun f hf => hθ f (Finset.mem_filter.mp hf).2
      _ = ((Finset.univ.filter fun f => P f ∧ Q (hist f) f).card : ℝ≥0∞) *
            (Fintype.card (ι → β) : ℝ≥0∞) := by
          rw [← Nat.cast_sum, key, Nat.cast_mul]

end tables

theorem card_res_ge {q M : ℕ} [NeZero q] (hqM : q ≤ M) (R : Finset (ZMod q)) :
    R.card ≤ (Finset.univ.filter fun v : Fin M => ((v : ℕ) : ZMod q) ∈ R).card := by
  refine Finset.card_le_card_of_injOn
    (fun r : ZMod q => (⟨r.val, lt_of_lt_of_le (ZMod.val_lt r) hqM⟩ : Fin M)) (fun r hr => ?_)
    (fun r _ r' _ h => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.natCast_zmod_val]
    exact hr
  · exact ZMod.val_injective q (Fin.mk.inj h)

theorem card_res_le {q M : ℕ} [NeZero q] (R : Finset (ZMod q)) :
    (Finset.univ.filter fun v : Fin M => ((v : ℕ) : ZMod q) ∈ R).card ≤ R.card + (M - q) := by
  have h1 : (Finset.univ.filter fun v : Fin M =>
      (v : ℕ) < q ∧ ((v : ℕ) : ZMod q) ∈ R).card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (fun v : Fin M => ((v : ℕ) : ZMod q)) (fun v hv => ?_)
      (fun v hv w hw h => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv.2
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
      have e := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
      rw [Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hw.1] at e
      exact Fin.ext e
  have h2 : (Finset.univ.filter fun v : Fin M => q ≤ (v : ℕ)).card ≤ M - q := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun v => (v : ℕ) < q)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h
    have e : (Finset.univ.filter fun v : Fin M => q ≤ (v : ℕ)) =
        Finset.univ.filter fun v : Fin M => ¬ (v : ℕ) < q := by
      ext v
      simp
    rw [e]
    omega
  have hsub : (Finset.univ.filter fun v : Fin M => ((v : ℕ) : ZMod q) ∈ R) ⊆
      (Finset.univ.filter fun v : Fin M => (v : ℕ) < q ∧ ((v : ℕ) : ZMod q) ∈ R) ∪
        Finset.univ.filter fun v : Fin M => q ≤ (v : ℕ) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
    by_cases h : (v : ℕ) < q
    · exact Or.inl ⟨h, hv⟩
    · exact Or.inr (not_lt.mp h)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ R.card + (M - q) := Nat.add_le_add h1 h2

theorem prob_legTab (K : ℕ) (P : (LegIdx K → Fin (2 ^ 256)) → Prop) [DecidablePred P] :
    Pr{let w ← $ᵗ (LegacyDigests K)}[P (legTab K w)] =
      ((Finset.univ.filter P).card : ℝ≥0∞) /
        (Fintype.card (LegIdx K → Fin (2 ^ 256)) : ℝ≥0∞) := by
  have hc : (Finset.univ.filter fun w : LegacyDigests K => P (legTab K w)).card =
      (Finset.univ.filter P).card :=
    Finset.card_equiv (legTab K) fun w => by simp
  rw [SampleableType.prEvent_uniformSample, hc, ← Fintype.card_congr (legTab K)]

end Introspection.PQSB
