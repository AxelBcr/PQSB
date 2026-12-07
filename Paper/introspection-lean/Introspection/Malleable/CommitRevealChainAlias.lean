import Introspection.Malleable.Chain.AliasWins
import Introspection.Malleable.Chain.AliasFresh
import Introspection.Malleable.Chain.Wins
import Introspection.Malleable.Chain.Program
import Introspection.Malleable.Chain.Guess
import Introspection.Malleable.Chain.Coincide

/-! Proposition 1 for hash chains with alias openings.

    The scheme is `Chain.schemeA`: `Chain.scheme` whose verification and variants also
    accept the alias openings of `Chain/AliasBasic.lean`, a value `s` at the depth
    `len e` of an entry `e` with an alias whose alias point is read as the commitment of
    `e`. The PQSB-legacy script accepts such a pair for the list entries
    (`SHA1(Σ) = C_e`); `Chain.Valid` does not contain it.

    * `verHitA_le`: the verification of the decisive opening, regular or alias, hits a
      fresh cell that its chain reads as the next chain value with probability at most
      `(Q+L)·(L·F)/|Y|`, the bound of `verHit_le`. The alias read is one of the at most
      `L` reads of the verification program `finVA`, and a cell is bad through the link
      `len e - 1`, one of the `len e` links of the union of `badVA_le`.
    * `advantage_distinctA_le`, `advantage_distinctA_le_paper`: the bounds of
      `advantage_distinct_le` and `advantage_distinct_le_paper`, with the same right
      sides, for `schemeA`. A win is one of `AdvHit`, `VerHit`, `AliasVerHit`, `GuessHit`
      (`wins_impA`); `advHit_le`, `guessHit_le` and `not_distinctLow_le` are the plain
      theorems.

    So the alias openings cost nothing in Proposition 1: the plain advantage bounds, with
    the hypotheses `AliasOK` for the alias. At `Alias.none` these theorems are the plain
    `advantage_distinct_le` and `advantage_distinct_le_paper` (`CommitRevealChain.lean`),
    which are proved that way. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (al : Alias E B D Y)

section verhit
variable [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- A step of the verification of the decisive opening, regular or alias, at a point that
    the adversary did not query and that is not programmed, is read as the next value of
    the decisive chain with probability at most `(Q+L)·L·F/|Y|`. -/
theorem verHitA_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hal : AliasOK len enc dec al)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      (VerHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∨
        AliasVerHit len enc dec al secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)] ≤
      ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  unfold idealGame
  simp only [prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  by_cases hD : Distinct len dec x ℓ
  · simp only [pkOf_table len dec henc hD.low hL]
    rw [prEvent_bind_map_swap]
    refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
    have hbound := prEvent_tableQueryLog_bad_le (R := fun _ : D => Y)
      (Fresh.replay len enc dec x ℓ allowed (Fresh.finVA len enc dec al x ℓ) a Requests.empty)
      (Q + L)
      (Fresh.replay_budget len enc dec x ℓ allowed _ (Fresh.finVA_budget len enc dec al x ℓ hL hlen)
        a Requests.empty Q (hQ _ a ha))
      (Fresh.badVA len enc dec al x ℓ allowed secrets adm ht a)
      (((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y)
      (fun t' g => Fresh.badVA_le len enc dec al x ℓ allowed secrets adm ht henc hD hL F hfib
        a t' g)
    refine le_trans (prEvent_mono _ _ _ ?_) (hbound.trans (le_of_eq (mul_div_assoc _ _ _).symm))
    rintro g ⟨-, hV⟩
    exact Fresh.verHitA_mem_log len enc dec al x ℓ allowed secrets adm ht henc hD hL hlen hal g a
      hV
  · refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
    exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

end verhit

section bounds
variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Proposition 1 for hash chains with alias openings, on keys with pairwise distinct
    commitments, when a last link never gives the value of an inner link or of a secret:
    `advantage_distinct_le` for `schemeA`, with the same right side. -/
theorem advantage_distinctA_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (hal : AliasOK len enc dec al)
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageDistinct (schemeA len enc dec al secrets allowed adm ht) adv ≤
      (Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
      ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) +
      (Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
  classical
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have heq : advantageDistinct (schemeA len enc dec al secrets allowed adm ht) adv =
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
        wins (schemeA len enc dec al secrets allowed adm ht) (table len enc dec w.1 w.2.1 w.2.2.1)
          (w.1, pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2 ∧
        Function.Injective (pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1)] :=
    experiment_eq_ideal len enc dec secrets allowed adm ht hL adv
      fun H k a => wins (schemeA len enc dec al secrets allowed adm ht) H k a ∧
        Function.Injective k.2
  rw [heq]
  have hsplit : Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
      wins (schemeA len enc dec al secrets allowed adm ht) (table len enc dec w.1 w.2.1 w.2.2.1)
        (w.1, pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2 ∧
      Function.Injective (pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1)] ≤
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
        (¬ DistinctLow len dec w.1 w.2.1 ∨ (DistinctLow len dec w.1 w.2.1 ∧
          ¬ Distinct len dec w.1 w.2.1 ∧
          Function.Injective fun e => chainVal dec w.1 w.2.1 e (len e))) ∨
        ((Distinct len dec w.1 w.2.1 ∧
          AdvHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
        ((Distinct len dec w.1 w.2.1 ∧
          (VerHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∨
            AliasVerHit len enc dec al secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)) ∨
        (Distinct len dec w.1 w.2.1 ∧
          GuessHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)))] := by
    refine prEvent_mono _ _ _ fun w ⟨hw, hpk⟩ => ?_
    by_cases hD : Distinct len dec w.1 w.2.1
    · rcases wins_impA len enc dec al secrets allowed adm ht hL hlen hcoh hal hD hw with
        h | h | h | h
      · exact Or.inr (Or.inl ⟨hD, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hD, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hD, Or.inr h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hD, h⟩))
    · left
      by_cases hlow : DistinctLow len dec w.1 w.2.1
      · rw [pkOf_table len dec henc hlow hL] at hpk
        exact Or.inr ⟨hlow, hD, hpk⟩
      · exact Or.inl hlow
  have hlowP : Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
      ¬ DistinctLow len dec w.1 w.2.1 ∨ (DistinctLow len dec w.1 w.2.1 ∧
        ¬ Distinct len dec w.1 w.2.1 ∧
        Function.Injective fun e => chainVal dec w.1 w.2.1 e (len e))] ≤
      Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[¬ DistinctLow len dec x ℓ] := by
    refine (ideal_le_marginal len enc dec secrets adv fun x ℓ => ¬ DistinctLow len dec x ℓ ∨
      (DistinctLow len dec x ℓ ∧ ¬ Distinct len dec x ℓ ∧
        Function.Injective fun e => chainVal dec x ℓ e (len e))).trans ?_
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x hx => ?_
    refine prEvent_mono _ _ _ fun ℓ h => ?_
    rcases h with h | ⟨hlow, hD, htop⟩
    · exact h
    · exact absurd (distinct_of_low len dec hL hlen hdisj.1 (hdisj.2 x hx) hlow htop) hD
  calc _ ≤ _ := hsplit
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
        (add_le_add le_rfl (prEvent_or_le _ _ _))))
    _ ≤ (Pr{let x ← secrets}[¬ Function.Injective x] +
          ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) +
        ((Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
          (((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
          ((Q + 1 : ℕ) : ℝ≥0∞) *
            ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y))) :=
        add_le_add (hlowP.trans (not_distinctLow_le len dec secrets hL hinj))
          (add_le_add (advHit_le len enc dec secrets allowed adm ht hL henc F hinj hfib adv Q hQ)
            (add_le_add (verHitA_le len enc dec al secrets allowed adm ht hL hlen henc F hfib hal
              adv Q hQ)
              (guessHit_le len enc dec secrets allowed adm ht hL henc hinj ε hε adv Q hQ)))
    _ = _ := by ring

/-- `advantage_distinctA_le` in the form printed in the paper, for distinct secrets, chains
    with at least one link, `L ≤ E` and `L² ≤ E`:
    `(Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M`, the right side of
    `advantage_distinct_le_paper`. -/
theorem advantage_distinctA_le_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (hal : AliasOK len enc dec al)
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (hinjx : ∀ x ∈ support secrets, Function.Injective x)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageDistinct (schemeA len enc dec al secrets allowed adm ht) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + ε) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
          Fintype.card Y := by
  classical
  have h := advantage_distinctA_le len enc dec al secrets allowed adm ht hL hlen hcoh F hinj hfib
    hdisj hal ε hε adv Q hQ
  have hz : Pr{let x ← secrets}[¬ Function.Injective x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support secrets _ (fun x hx h => h (hinjx x hx))
  rw [hz, zero_add] at h
  refine h.trans ?_
  obtain ⟨E', hE'⟩ : ∃ E', E' = ∑ e, len e := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ e, (len e - 1) := ⟨_, rfl⟩
  have hW : (∑ e, (len e - 1 + F * min (len e) 1)) = A + F * E := by
    rw [hA, Finset.sum_congr rfl fun e _ => show len e - 1 + F * min (len e) 1 = len e - 1 + F by
      rw [Nat.min_eq_right (hlen e), Nat.mul_one], Finset.sum_add_distrib]
    simp [mul_comm]
  rw [hW, ← hE', ← hA]
  have hN : Q * (A + F * E) + (Q + L) * (L * F) + (Q + 1) * A + A * E' ≤
      2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) := by
    have hF1 : F * (Q * L) ≤ F * (Q * E) := Nat.mul_le_mul_left F (Nat.mul_le_mul_left Q hLE)
    have hF2 : F * (L * L) ≤ F * E := Nat.mul_le_mul_left F hL2
    nlinarith [hF1, hF2, Nat.zero_le (Q * A * E')]
  have hNc : ((Q * (A + F * E) + (Q + L) * (L * F) + (Q + 1) * A + A * E' : ℕ) : ℝ≥0∞) ≤
      ((2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr hN
  calc _ = ((Q * (A + F * E) + (Q + L) * (L * F) + (Q + 1) * A + A * E' : ℕ) : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * ε := by
        simp only [div_eq_mul_inv]; push_cast; ring
    _ ≤ ((2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) : ℕ) : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * ε := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; push_cast; ring

end bounds

end Introspection.Malleable.Chain
