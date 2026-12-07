import Introspection.Malleable.CommitRevealChainAlias
import Introspection.Malleable.Chain.AliasHidden
import Introspection.Malleable.Chain.AliasRestrict

/-! Proposition 1 for hash chains with secrets drawn again and alias openings.

    The builder `Redraw.deployedA` is `Redraw.deployed` with the verification and the
    variants of `schemeA`: it also accepts the alias openings of `Chain/AliasBasic.lean`.
    The proof of `advantage_redraw_le` (`CommitRevealChainRedraw.lean`) goes through
    with one more bad event.

    * A win in the ideal game of all candidates falls in one of five cases: two chain
      values of the candidates coincide (`not_dlb_le`); some entry is exhausted
      (`exhausted_le`); the run against `tableJ`, or the verification of its output, reads
      a chain point of a candidate that is not selected (`badT_le`); an alias point of
      the output is such a chain point (`AliasHidT`, `aliasHidT_le`); or none of these, and
      then the win is a win against the selected candidates (`winSelA_of_winFullA`), a
      key drawn once, whose advantage is `advantageDistinct` of `schemeA`
      (`advantage_distinctA_le_paper`).
    * `advantage_redrawA_le`, `advantage_redrawA_le_paper`,
      `advantage_redraw_capA_le_paper`: the bounds of `advantage_redraw_le`,
      `advantage_redraw_le_paper` and `advantage_redraw_cap_le_paper`, plus the term
      `E·(T+1)·t·c0` of the fifth case (`t` openings, `E·(T+1)` candidates, each secret
      equal to a given value with probability at most `c0`). The alias openings cost
      nothing else: the verification of an alias opening reads one point, which the
      bound `(Q+L)·L·F/M` of the plain verification already counts. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T N t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (al : Alias E B D Y) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Proposition 1 for hash chains against the PQSB-legacy builder, which draws a secret
    again while its commitment lies in `Dset` or repeats an earlier one, at most `T + 1`
    draws per secret, with alias openings allowed. -/
theorem advantage_redrawA_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hal : AliasOK len enc dec al)
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) adv ≤
      (∏ i : Fin E, (1 - rho Y Dset F i))⁻¹ *
          advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv +
        ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        ∑ i : Fin E, rho Y Dset F i ^ (T + 1) +
        ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
          (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) +
        ((E * (T + 1) * t : ℕ) : ℝ≥0∞) * c0 := by
  classical
  rw [advantage_deployedA_eq len enc dec al Dset aux f allowed adm ht hL adv]
  -- The five cases of a win in the ideal game of all candidates.
  have hsplit : Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
        WinFullA len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
          ¬ DLB len dec w.1 w.2.1] +
        (Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
            Exhausted Dset (topsB len dec w.1 w.2.1)] +
          (Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
              DLB len dec w.1 w.2.1 ∧
                BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] +
            (Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
                DLB len dec w.1 w.2.1 ∧
                  AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] +
              Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
                DLB len dec w.1 w.2.1 ∧ (¬ Exhausted Dset (topsB len dec w.1 w.2.1) ∧
                  ¬ BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
                  ¬ AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1
                    w.2.2.2 ∧
                  WinFullA len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1
                    w.2.2.2)]))) := by
    refine (prEvent_mono _ _ (fun w => ¬ DLB len dec w.1 w.2.1 ∨
      (Exhausted Dset (topsB len dec w.1 w.2.1) ∨
        ((DLB len dec w.1 w.2.1 ∧
            BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
          ((DLB len dec w.1 w.2.1 ∧
            AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
          (DLB len dec w.1 w.2.1 ∧ (¬ Exhausted Dset (topsB len dec w.1 w.2.1) ∧
            ¬ BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
            ¬ AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
            WinFullA len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2))))))
      fun w hw => ?_).trans
      ((prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
        (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
          (add_le_add le_rfl (prEvent_or_le _ _ _)))))))
    by_cases hD : DLB len dec w.1 w.2.1
    · by_cases hX : Exhausted Dset (topsB len dec w.1 w.2.1)
      · exact Or.inr (Or.inl hX)
      · by_cases hB : BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2
        · exact Or.inr (Or.inr (Or.inl ⟨hD, hB⟩))
        · by_cases hH : AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1
              w.2.2.2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hD, hH⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hD, hX, hB, hH, hw⟩)))
    · exact Or.inl hD
  -- A read of a chain point of a refused candidate.
  have hbad : Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
        DLB len dec w.1 w.2.1 ∧
          BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
        (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) :=
    calc _ = Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          DLB len dec w.1 w.2.1 ∧
            BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
          bigGame_congr aux f adv _ _ (fun x ℓ _ => DLB len dec x ℓ)
            (fun _ _ _ hD => inpDep_eq len enc dec Dset hL henc hD)
            (fun x ℓ g a => BadT len enc dec Dset aux f allowed adm ht x ℓ g a)
      _ ≤ Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
          prEvent_mono _ _ _ fun _ h => h.2
      _ ≤ _ := badT_le len enc dec Dset aux f allowed adm ht hL hlen henc hinj c0 hguess adv Q hQ
  -- An alias point of the output is a chain point of a refused candidate.
  have hbadA : Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
        DLB len dec w.1 w.2.1 ∧
          AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((E * (T + 1) * t : ℕ) : ℝ≥0∞) * c0 :=
    calc _ = Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          DLB len dec w.1 w.2.1 ∧
            AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
          bigGame_congr aux f adv _ _ (fun x ℓ _ => DLB len dec x ℓ)
            (fun _ _ _ hD => inpDep_eq len enc dec Dset hL henc hD)
            (fun x ℓ g a => AliasHidT len enc dec al Dset aux f allowed adm ht x ℓ g a)
      _ ≤ Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
          prEvent_mono _ _ _ fun _ h => h.2
      _ ≤ _ := aliasHidT_le len enc dec al Dset aux f allowed adm ht hL hlen henc hal c0 hguess
          adv
  -- A fixed selection: the refused candidates, then a key drawn once.
  have hAD : advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv =
      Pr{let w ← idealGame (L := L) len enc dec (oneShot aux f) adv}[
        WinOneA len enc dec al aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
    experiment_eq_ideal len enc dec (oneShot aux f) allowed adm ht hL adv
      fun H k a => wins (schemeA len enc dec al (oneShot aux f) allowed adm ht) H k a ∧
        Function.Injective k.2
  have hjv : ∀ jv : Fin E → Fin (T + 1),
      Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
        sel Dset (topsB len dec w.1 w.2.1) = jv ∧
          (RejAll Dset (topsB len dec w.1 w.2.1) jv ∧
            (WinSelA len enc dec al aux f allowed adm ht jv w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
              InjSel len enc dec jv w.1 w.2.1 w.2.2.1))] ≤
        (∏ i, rho Y Dset F i ^ (jv i : ℕ)) *
          advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv := by
    intro jv
    calc _ = Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpSel len enc dec jv)}[
          sel Dset (topsB len dec w.1 w.2.1) = jv ∧
            (RejAll Dset (topsB len dec w.1 w.2.1) jv ∧
              (WinSelA len enc dec al aux f allowed adm ht jv w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
                InjSel len enc dec jv w.1 w.2.1 w.2.2.1))] :=
          bigGame_congr aux f adv _ _ (fun x ℓ _ => sel Dset (topsB len dec x ℓ) = jv)
            (fun x ℓ g h => by simp only [inpJ, h])
            (fun x ℓ g a => RejAll Dset (topsB len dec x ℓ) jv ∧
              (WinSelA len enc dec al aux f allowed adm ht jv x ℓ g a ∧
                InjSel len enc dec jv x ℓ g))
      _ ≤ Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpSel len enc dec jv)}[
          RejAll Dset (topsB len dec w.1 w.2.1) jv ∧
            WinOneA len enc dec al aux f allowed adm ht (pick w.1 jv) (pick w.2.1 jv) w.2.2.1
              w.2.2.2] :=
          prEvent_mono _ _ _ fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      _ ≤ (∏ i, rho Y Dset F i ^ (jv i : ℕ)) *
          Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpSel len enc dec jv)}[
            WinOneA len enc dec al aux f allowed adm ht (pick w.1 jv) (pick w.2.1 jv) w.2.2.1
              w.2.2.2] :=
          rejAll_le len enc dec Dset aux f hL hlen F hfib adv jv
            (WinOneA len enc dec al aux f allowed adm ht)
      _ = _ := by
          rw [bigGame_pick_eq len enc dec aux f adv jv
            (WinOneA len enc dec al aux f allowed adm ht), hAD]
  have hgood : Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
        DLB len dec w.1 w.2.1 ∧ (¬ Exhausted Dset (topsB len dec w.1 w.2.1) ∧
          ¬ BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
          ¬ AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
          WinFullA len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)] ≤
      (∏ i : Fin E, (1 - rho Y Dset F i))⁻¹ *
        advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv :=
    calc _ = Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          DLB len dec w.1 w.2.1 ∧ (¬ Exhausted Dset (topsB len dec w.1 w.2.1) ∧
            ¬ BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
            ¬ AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
            WinFullA len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)] :=
          bigGame_congr aux f adv _ _ (fun x ℓ _ => DLB len dec x ℓ)
            (fun _ _ _ hD => inpDep_eq len enc dec Dset hL henc hD)
            (fun x ℓ g a => ¬ Exhausted Dset (topsB len dec x ℓ) ∧
              ¬ BadT len enc dec Dset aux f allowed adm ht x ℓ g a ∧
              ¬ AliasHidT len enc dec al Dset aux f allowed adm ht x ℓ g a ∧
              WinFullA len enc dec al Dset aux f allowed adm ht x ℓ g a)
      _ ≤ Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          ∃ jv, sel Dset (topsB len dec w.1 w.2.1) = jv ∧
            (RejAll Dset (topsB len dec w.1 w.2.1) jv ∧
              (WinSelA len enc dec al aux f allowed adm ht jv w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
                InjSel len enc dec jv w.1 w.2.1 w.2.2.1))] := by
          refine prEvent_mono _ _ _ fun w h => ?_
          obtain ⟨hD, hX, hB, hH, hw⟩ := h
          have hA := accepts_sel Dset _ hX
          exact ⟨_, rfl, hA.1,
            winSelA_of_winFullA len enc dec al Dset aux f allowed adm ht hL henc hD hB hH hw,
            injSel_of_accepts len enc dec Dset hL henc hD hA⟩
      _ ≤ ∑ jv : Fin E → Fin (T + 1),
          Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
            sel Dset (topsB len dec w.1 w.2.1) = jv ∧
              (RejAll Dset (topsB len dec w.1 w.2.1) jv ∧
                (WinSelA len enc dec al aux f allowed adm ht jv w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
                  InjSel len enc dec jv w.1 w.2.1 w.2.2.1))] := prEvent_exists_le _ _
      _ ≤ ∑ jv : Fin E → Fin (T + 1), (∏ i, rho Y Dset F i ^ (jv i : ℕ)) *
          advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv :=
          Finset.sum_le_sum fun jv _ => hjv jv
      _ = (∑ jv : Fin E → Fin (T + 1), ∏ i, rho Y Dset F i ^ (jv i : ℕ)) *
          advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_left (sum_prod_pow_le _) _
  calc _ ≤ _ := hsplit
    _ ≤ ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        (∑ i : Fin E, rho Y Dset F i ^ (T + 1) +
          (((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
              (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) +
            (((E * (T + 1) * t : ℕ) : ℝ≥0∞) * c0 +
              (∏ i : Fin E, (1 - rho Y Dset F i))⁻¹ *
                advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv))) :=
        add_le_add (not_dlb_le len dec aux f hL hinj c0 hguess adv _)
          (add_le_add (exhausted_le len dec Dset aux f hL hlen F hfib adv _)
            (add_le_add hbad (add_le_add hbadA hgood)))
    _ = _ := by ring

/-! ## The bound in the form of the paper -/

/-- `advantage_redrawA_le` with `Adv_1` bounded as in `advantage_distinctA_le_paper`, for
    chains with at least one link, `L ≤ E` and `L² ≤ E`; the secrets drawn once coincide
    with probability at most `E²·c0` (`oneShot_not_injective_le`). -/
theorem advantage_redrawA_le_paper [Fintype B] (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support (oneShot aux f), ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (hal : AliasOK len enc dec al)
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) adv ≤
      (∏ i : Fin E, (1 - rho Y Dset F i))⁻¹ *
          (((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + c0) +
            ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
              Fintype.card Y +
            ((E * E : ℕ) : ℝ≥0∞) * c0) +
        ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        ∑ i : Fin E, rho Y Dset F i ^ (T + 1) +
        ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
          (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) +
        ((E * (T + 1) * t : ℕ) : ℝ≥0∞) * c0 := by
  classical
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have hAD : advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + c0) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
          Fintype.card Y +
        ((E * E : ℕ) : ℝ≥0∞) * c0 := by
    have h := advantage_distinctA_le len enc dec al (oneShot aux f) allowed adm ht hL hlen hcoh F
      hinj hfib hdisj hal c0 (guessBound_oneShot aux f c0 hguess) adv Q hQ
    refine h.trans ((add_le_add le_rfl
      (add_le_add (oneShot_not_injective_le aux f c0 hguess) le_rfl)).trans ?_)
    obtain ⟨E', hE'⟩ : ∃ E', E' = ∑ e, len e := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = ∑ e, (len e - 1) := ⟨_, rfl⟩
    have hW : (∑ e, (len e - 1 + F * min (len e) 1)) = A + F * E := by
      rw [hA, Finset.sum_congr rfl fun e _ => show len e - 1 + F * min (len e) 1 =
        len e - 1 + F by rw [Nat.min_eq_right (hlen e), Nat.mul_one], Finset.sum_add_distrib]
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
            (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * c0 +
            ((E * E : ℕ) : ℝ≥0∞) * c0 := by
          simp only [div_eq_mul_inv]; push_cast; ring
      _ ≤ ((2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) : ℕ) : ℝ≥0∞) *
            (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * c0 +
            ((E * E : ℕ) : ℝ≥0∞) * c0 := by gcongr
      _ = _ := by simp only [div_eq_mul_inv]; push_cast; ring
  refine (advantage_redrawA_le len enc dec al Dset aux f allowed adm ht hL hlen henc F hinj hfib
    hal c0 hguess adv Q hQ).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl hAD) le_rfl) le_rfl)
    le_rfl) le_rfl

/-! ## Every cap on the draws -/

omit [Fintype Y] in
/-- The advantage against the deployed scheme with alias openings, with the event of
    `schemeA`. -/
theorem advantage_deployedA_form (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) adv =
      Pr{let H ← $ᵗ (D → Y)
         let x ← bigSecrets (T := T) aux f
         let a ← adv (deployedKey len enc dec Dset H x).2}[
        wins (schemeA len enc dec al (oneShot aux f) allowed adm ht) H
          (deployedKey len enc dec Dset H x) a] := by
  have hk : ∀ H : D → Y,
      (deployedA (T := T) len enc dec al Dset aux f allowed adm ht).keygen H =
      (do let x ← bigSecrets (T := T) aux f; return deployedKey len enc dec Dset H x) :=
    fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (deployedA (T := T) len enc dec al Dset aux f allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [advantage, experiment, hk, hpk, wins_deployedA, prEvent_norm]

omit [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] in
/-- A bound by a sum of two continuations survives a common draw. -/
private theorem prEvent_bind_le_addA {α : Type} (mx : ProbComp α) (g h k : α → ProbComp Prop)
    (hle : ∀ a, prEvent (g a) ≤ prEvent (h a) + prEvent (k a)) :
    prEvent (mx >>= g) ≤ prEvent (mx >>= h) + prEvent (mx >>= k) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono hle

omit [Fintype Y] in
/-- The advantage against the builder with alias openings and `N + 1` draws per secret is at
    most the advantage against the builder with `T + 1` draws, plus the probability that the
    first `T + 1` candidates of some entry are all refused under a uniform oracle. -/
theorem advantage_capA_le (hTN : T ≤ N) (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployedA (T := N) len enc dec al Dset aux f allowed adm ht) adv ≤
      advantage (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) adv +
        Pr{let H ← $ᵗ (D → Y); let x ← bigSecrets (T := T) aux f}[
          Exhausted Dset (comOf len enc dec H x)] := by
  rw [advantage_deployedA_form len enc dec al Dset aux f allowed adm ht (T := N),
    advantage_deployedA_form len enc dec al Dset aux f allowed adm ht (T := T)]
  refine prEvent_bind_le_addA _ _ _ _ fun H => ?_
  exact prEvent_key_cap_le len enc dec Dset aux f hTN H fun k =>
    (fun a => wins (schemeA len enc dec al (oneShot aux f) allowed adm ht) H k a) <$> adv k.2

/-- `advantage_redrawA_le_paper` for every cap `N ≥ T` on the draws of a secret: the bound
    with the numbers of the cap `T`, plus the probability of exhaustion of the first
    `T + 1` candidates (`exhausted_real_le`). -/
theorem advantage_redraw_capA_le_paper [Fintype B] (hTN : T ≤ N) (hL : ∀ e, len e ≤ L)
    (hlen : ∀ e, 1 ≤ len e) (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support (oneShot aux f), ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (hal : AliasOK len enc dec al)
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (deployedA (T := N) len enc dec al Dset aux f allowed adm ht) adv ≤
      (∏ i : Fin E, (1 - rho Y Dset F i))⁻¹ *
          (((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + c0) +
            ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
              Fintype.card Y +
            ((E * E : ℕ) : ℝ≥0∞) * c0) +
        ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        ∑ i : Fin E, rho Y Dset F i ^ (T + 1) +
        ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
          (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) +
        ((E * (T + 1) * t : ℕ) : ℝ≥0∞) * c0 +
        (∑ i : Fin E, rho Y Dset F i ^ (T + 1) + (((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) := by
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  exact (advantage_capA_le len enc dec al Dset aux f allowed adm ht hTN adv).trans
    (add_le_add (advantage_redrawA_le_paper (T := T) len enc dec al Dset aux f allowed adm ht hL
        hlen hLE hL2 hcoh F hinj hfib hdisj hal c0 hguess adv Q hQ)
      (exhausted_real_le len enc dec Dset aux f hL hlen henc F hinj hfib c0 hguess))

end Redraw

end Introspection.Malleable.Chain
