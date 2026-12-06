import Introspection.Malleable.CommitRevealChain
import Introspection.Malleable.Retry

/-! Proposition 1 for hash chains when the key builder is run again.

    The PQSB-segwit builder refuses a key with two equal commitments, and the
    user runs it again under the same hash functions. `Scheme.withRetry` with
    `acc p = decide (Function.Injective p)` models this: at most `T + 1` runs,
    the last key kept even if it is refused. Write `M = |Y|`, `E' = ∑ e, len e`
    and `E'' = ∑ e, (len e - 1)`, as in `CommitRevealChain`.

    * `pk_not_injective_le`: one run gives two equal commitments with
      probability at most `Pr[two secrets coincide] + E''·E'/M + (E·(E-1)/2)·F/M`.
    * `advantage_rerun_le`: the advantage against the builder run again is at
      most `advantageDistinct` plus that probability (`advantage_withRetry_le`).
    * `advantage_rerun_le_paper`: with the hypotheses of
      `advantage_distinct_le_paper`,

        `advantage ≤ (Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M + E''·E'/M
                      + (E·(E-1)/2)·F/M`.

    Proof of `pk_not_injective_le`. `Program.key` replaces the oracle by uniform
    links programmed into a uniform background table. If the chain values below
    the commitments are distinct, the commitments are the last chain values
    (`pkOf_table`), `dec e (len e - 1) (ℓ e (len e - 1))`. Two entries read two
    different uniform links, so their commitments agree with probability at most
    `F/M`, and there are `E·(E-1)/2` pairs of entries. `not_distinctLow_le`
    bounds the rest. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

namespace Rerun

/-- The commitment of an entry with a link is its last link. -/
theorem chainVal_len (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (x : Fin E → B)
    (ℓ : Fin E → Fin L → Y) (e : Fin E) :
    chainVal dec x ℓ e (len e) =
      dec e (len e - 1) (ℓ e ⟨len e - 1, by have := hL e; have := hlen e; omega⟩) := by
  have h : len e - 1 < L := by have := hL e; have := hlen e; omega
  conv_lhs => rw [show len e = len e - 1 + 1 by have := hlen e; omega]
  simp only [chainVal, h, ↓reduceDIte]

/-- The last chain values of two entries agree with probability at most `F/M`
    over the links: they read two different uniform links. -/
private theorem prEvent_top_eq_le [Fintype Y] [SampleableType Y] [DecidableEq B]
    (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (x : Fin E → B) {a b : Fin E} (hab : a ≠ b) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → Y)}[chainVal dec x ℓ a (len a) = chainVal dec x ℓ b (len b)] ≤
      (F : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  simp only [chainVal_len len dec hL hlen]
  exact Coincide.prEvent_link_eq_le dec a ⟨len a - 1, by have := hL a; have := hlen a; omega⟩ F
    (fun c => hfib a (len a - 1) c (by have := hlen a; omega))
    (fun ℓ => dec b (len b - 1) (ℓ b ⟨len b - 1, by have := hL b; have := hlen b; omega⟩))
    fun ℓ r u => by simp [Function.update_of_ne hab.symm]

/-- Some two entries have the same last chain value with probability at most
    `(E·(E-1)/2)·F/M` over the links. -/
private theorem prEvent_top_not_injective_le [Fintype Y] [SampleableType Y] [DecidableEq B]
    (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (x : Fin E → B) :
    Pr{let ℓ ← $ᵗ (Fin E → Fin L → Y)}[¬ Function.Injective fun e => chainVal dec x ℓ e (len e)] ≤
      ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * F / Fintype.card Y := by
  classical
  have hcard : ((Finset.univ : Finset (Fin E)).powersetCard 2).card = E * (E - 1) / 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  refine (prEvent_mono _ _ (fun ℓ => ∃ s ∈ (Finset.univ : Finset (Fin E)).powersetCard 2,
      ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ chainVal dec x ℓ a (len a) = chainVal dec x ℓ b (len b))
      ?_).trans ?_
  · intro ℓ h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, hv, hab⟩ := h
    exact ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩,
      a, by simp, b, by simp, hab, hv⟩
  · refine (prEvent_exists_finset_le_card_mul _ _ _
      (ε := (F : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹) fun s hs => ?_).trans (le_of_eq ?_)
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      refine (prEvent_mono _ _
        (fun ℓ => chainVal dec x ℓ a (len a) = chainVal dec x ℓ b (len b)) fun ℓ h => ?_).trans
        (prEvent_top_eq_le len dec hL hlen F hfib x hab)
      obtain ⟨a', ha', b', hb', hne, hv⟩ := h
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd rfl hne
      · exact hv
      · exact hv.symm
      · exact absurd rfl hne
    · rw [hcard, div_eq_mul_inv, mul_assoc]

end Rerun

section bounds
variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

omit [Fintype B] in
open Rerun in
/-- One run of the key builder gives two equal commitments with probability at
    most `Pr[two secrets coincide] + E''·E'/M + (E·(E-1)/2)·F/M`. -/
theorem pk_not_injective_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F) :
    Pr{let H ← $ᵗ (D → Y); let x ← secrets}[¬ Function.Injective (pkOf len enc dec H x)] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * F / Fintype.card Y := by
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  let W : ProbComp ((Fin E → B) × (Fin E → Fin L → Y)) :=
    secrets >>= fun x => (fun ℓ => (x, ℓ)) <$> ($ᵗ (Fin E → Fin L → Y))
  calc Pr{let H ← $ᵗ (D → Y); let x ← secrets}[¬ Function.Injective (pkOf len enc dec H x)]
      = Pr{let x ← secrets; let H ← $ᵗ (D → Y)}[¬ Function.Injective (pkOf len enc dec H x)] :=
        prEvent_bind_map_swap _ _ _
    _ = prEvent (secrets >>= fun x => $ᵗ (Fin E → Fin L → Y) >>= fun ℓ => $ᵗ (D → Y) >>= fun g =>
          pure (¬ Function.Injective (pkOf len enc dec (table len enc dec x ℓ g) x))) := by
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
        rw [← bind_pure_comp]
        exact Program.key len enc dec hL x (List.finRange E) (List.nodup_finRange E)
          (fun H => pure (¬ Function.Injective (pkOf len enc dec H x)))
    _ ≤ prEvent (secrets >>= fun x => $ᵗ (Fin E → Fin L → Y) >>= fun ℓ =>
          pure (¬ DistinctLow len dec x ℓ ∨
            ¬ Function.Injective fun e => chainVal dec x ℓ e (len e))) := by
        refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
        refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
        refine CommitReveal.prEvent_bind_le _ _ fun g _ => prEvent_pure_mono fun h => ?_
        by_cases hlow : DistinctLow len dec x ℓ
        · rw [pkOf_table len dec henc hlow hL g] at h
          exact Or.inr h
        · exact Or.inl hlow
    _ = Pr{let z ← W}[¬ DistinctLow len dec z.1 z.2 ∨
          ¬ Function.Injective fun e => chainVal dec z.1 z.2 e (len e)] := by
        simp only [W, prEvent_norm]
    _ ≤ Pr{let z ← W}[¬ DistinctLow len dec z.1 z.2] +
          Pr{let z ← W}[¬ Function.Injective fun e => chainVal dec z.1 z.2 e (len e)] :=
        prEvent_or_le _ _ _
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine (le_of_eq ?_).trans (not_distinctLow_le len dec secrets hL hinj)
          simp only [W, prEvent_norm]
        · refine (le_of_eq ?_).trans (CommitReveal.prEvent_bind_le secrets _ fun x _ =>
            prEvent_top_not_injective_le len dec hL hlen F hfib x)
          simp only [W, prEvent_norm]

omit [Fintype B] in
/-- Proposition 1 for hash chains when the builder refuses a key with two equal
    commitments and is run again, at most `T + 1` times, under the same oracle:
    the advantage on keys with distinct commitments plus the probability that one
    run gives two equal commitments. -/
theorem advantage_rerun_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (T : ℕ) (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage ((scheme len enc dec secrets allowed adm ht).withRetry
        (fun p => decide (Function.Injective p)) T) adv ≤
      advantageDistinct (scheme len enc dec secrets allowed adm ht) adv +
        (Pr{let x ← secrets}[¬ Function.Injective x] +
          ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y +
          ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * F / Fintype.card Y) := by
  have hk : ∀ H : D → Y, (scheme len enc dec secrets allowed adm ht).keygen H =
      (do let x ← secrets; return (x, pkOf len enc dec H x)) := fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (scheme len enc dec secrets allowed adm ht).pk k = k.2 := fun _ => rfl
  refine (advantage_withRetry_le _ _ T adv).trans (add_le_add (le_of_eq ?_)
    ((le_of_eq ?_).trans (pk_not_injective_le len enc dec secrets hL hlen hcoh F hinj hfib)))
  · simp only [advantageDistinct, decide_eq_true_eq]
  · simp only [hk, hpk, prEvent_norm, decide_eq_false_iff_not]

/-- `advantage_rerun_le` with the bound of `advantage_distinct_le_paper`, for
    distinct secrets, chains with at least one link, `L ≤ E` and `L² ≤ E`:
    `(Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M + E''·E'/M + (E·(E-1)/2)·F/M`. -/
theorem advantage_rerun_le_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (hinjx : ∀ x ∈ support secrets, Function.Injective x) (T : ℕ)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage ((scheme len enc dec secrets allowed adm ht).withRetry
        (fun p => decide (Function.Injective p)) T) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + ε) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
          Fintype.card Y +
        ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * F / Fintype.card Y := by
  have hz : Pr{let x ← secrets}[¬ Function.Injective x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support secrets _ (fun x hx h => h (hinjx x hx))
  have h := advantage_rerun_le len enc dec secrets allowed adm ht hL hlen hcoh F hinj hfib T adv
  rw [hz, zero_add, ← add_assoc] at h
  exact h.trans (add_le_add (add_le_add (advantage_distinct_le_paper len enc dec secrets allowed
    adm ht hL hlen hLE hL2 hcoh F hinj hfib hdisj ε hε hinjx adv Q hQ) le_rfl) le_rfl)

end bounds

end Introspection.Malleable.Chain
